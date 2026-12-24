#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Codegen guard: compile tests/perf_codegen.test.cpp at -O2 and assert the arithmetic
# fast paths did not regress — see that file's header for the rationale.
#
# Usage: check_codegen.sh <cxx> <source> <include-dir> <std> [<flags>]
# <flags> is the build's CMAKE_CXX_FLAGS as one string (e.g. -D_GLIBCXX_ASSERTIONS);
# flags that change inlining or add instrumentation (coverage, profiling,
# sanitizers, -fno-inline, optimization and debug levels) are dropped.
# Exits non-zero (with the offending disassembly) if either invariant fails.
set -euo pipefail

CXX="${1:?compiler}"; SRC="${2:?source}"; INC="${3:?include dir}"; STD="${4:-26}"
read -r -a ALL <<< "${5:-}"
FLAGS=()
for f in "${ALL[@]}"; do
  case "$f" in
    --coverage|-fprofile*|-ftest-coverage|-fsanitize*|-fno-sanitize*|-fno-inline*|-fno-default-inline|-O*|-g*) ;;
    *) FLAGS+=("$f") ;;
  esac
done

OBJ="$(mktemp --suffix=.o)" OBJ3="$(mktemp --suffix=.o)"
trap 'rm -f "$OBJ" "$OBJ3"' EXIT

# Force -O2 regardless of the project's build type: this guards *optimized*
# codegen, which is what ships and what a refactor can pessimize.
compile() { "$CXX" ${FLAGS[@]+"${FLAGS[@]}"} -std="c++${STD}" -freflection "$1" -I "$INC" -c "$SRC" -o "$2"; }
compile -O3 "$OBJ3" & # the loops, below
compile -O2 "$OBJ"
wait $!

# -r prints each call's relocation (its target symbol) on the next line.
DIS="$(objdump -drC --no-show-raw-insn "$OBJ")"

fail() { echo "CODEGEN GUARD FAILED: $1"; echo "----- disassembly -----"; echo "$2"; exit 1; }

# The gate: the fast paths must be call-free. A `call` means the operation fell
# back to the checked / rational path instead of inlining to bare machine
# arithmetic — the regression this guard exists to catch (cf. the cross-grid
# addition-dispatch bug, where an operand silently dropped to the value path).
# Checked on both the scalar and the loop body, so the fallback is caught
# whether or not the loop happens to vectorize. The one call allowed is the
# range check's error report, detail::raise: checked policies (the default)
# need it on their failure branch, which GCC moves to .text.unlikely.
# Calls in a function body other than to q::detail::raise.
calls_besides_raise() {
  printf '%s\n' "$1" | awk '
    pending { if ($0 !~ /q::detail::raise\(/) print call; pending = 0 }
    /[[:space:]]call[a-z]*[[:space:]]/ { call = $0; pending = 1 }
    END { if (pending) print call }'
}
for fn in num_perf_add_fast num_perf_add_loop num_perf_mul_fast num_perf_sub_compound num_perf_to_double num_perf_store_q_format num_perf_range_sum num_perf_unit_in num_perf_unit_sum; do
  body="$(printf '%s\n' "$DIS" | sed -n "/<$fn>:/,/^\$/p")"
  [ -n "$body" ] || fail "could not find $fn in the disassembly" "$DIS"
  if [ -n "$(calls_besides_raise "$body")" ]; then
    fail "$fn contains a call — the integer fast path is no longer fully inlined" "$body"
  fi
done

# A unit conversion keeps the raw: num_perf_unit_in is a move and a return,
# with no arithmetic.
unit_in="$(printf '%s\n' "$DIS" | sed -n '/<num_perf_unit_in>:/,/^$/p')"
if printf '%s\n' "$unit_in" | grep -qE '\b(add|sub|imul|mul|lea|shl|sar|shr|div|idiv)[a-z]*\b'; then
  fail "num_perf_unit_in does arithmetic — a unit conversion no longer keeps the raw" "$unit_in"
fi

# The element-wise loops at -O3: call-free, and vectorized, since the same loops written by hand are.
# (Packed integer or double arithmetic; a clear or a move alone does not count.)
DIS3="$(objdump -drC --no-show-raw-insn "$OBJ3")"
packed='\bv?(p(add|sub|mull|mulh|mulu|madd|min|max|sra|srl|sll|cmp)[a-z]*|(add|sub|mul|div)pd|cvt[a-z0-9]*pd[a-z0-9]*)\b'
for fn in floor near decimal saturate quotient remainder check check16; do
  body="$(printf '%s\n' "$DIS3" | sed -n "/<num_loop_$fn>:/,/^\$/p")"
  [ -n "$body" ] || fail "could not find num_loop_$fn in the disassembly" "$DIS3"
  [ -z "$(calls_besides_raise "$body")" ] || fail "num_loop_$fn contains a call at -O3" "$body"
  printf '%s\n' "$body" | grep -qE "$packed" || fail "num_loop_$fn does not vectorize at -O3" "$body"
done

# Vectorization at -O2 is reported but NOT gated: whether the loop autovectorizes at -O2
# varies between GCC versions on the same loop, so it is too
# brittle to fail on. A packed-integer add (SSE2 paddd/paddq, AVX vpaddd/vpaddq)
# means it still vectorizes; its absence is a soft heads-up, not a failure.
loop="$(printf '%s\n' "$DIS" | sed -n '/<num_perf_add_loop>:/,/^$/p')"
if printf '%s\n' "$loop" | grep -qE '\b(paddd|paddq|vpaddd|vpaddq)\b'; then
  echo "codegen guard OK: fast paths are call-free (bar error reports); loop vectorizes (packed add)"
else
  echo "codegen guard OK: fast paths are call-free (bar error reports); NOTE: loop did not vectorize at -O2 (informational)"
fi
