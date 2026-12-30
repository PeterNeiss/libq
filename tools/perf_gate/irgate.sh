#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Ir gate: the cachegrind instruction count (Ir) of each of perf_workload's 26
# keys, built from the working tree against two include dirs (a, then b),
# and the change per key. Both builds use the same binary path: the length
# of argv[0] shifts Ir by up to ±14. Ir does not depend on the machine's
# load; ±14..47 on the non-math keys is code-layout noise.
#
# Usage: irgate.sh <include-a> <include-b> [<threshold %>]      (needs valgrind)
# With a threshold, it exits 1 when a key's Ir grows by more than that.
# The compiler is $CXX (default g++-16).
# A baseline include dir: git archive HEAD include | tar -x -C <dir>
R=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
G=$R/build/perf-gate
CXX=${CXX:-g++-16}
mkdir -p "$G/bin" "$G/out"
keys="integer_qformat integer_mul qformat_div cross_grid_assign checked_add rational_store rational_compare loop_product loop_decimal loop_quotient loop_saturate loop_errors wide_product double_store double_fine math_table math_double math_double_fine math_dd math_integer math_decimal math_logs math_inverse math_powers math_rotor versors"
for side in a b; do
  inc=$1; [ $side = b ] && inc=$2
  "$CXX" -I"$inc" -O3 -DNDEBUG -std=c++26 -freflection -mfma "$R/tests/perf_workload.test.cpp" -o "$G/bin/pw" || exit 1
  for k in $keys; do
    valgrind --tool=cachegrind --cache-sim=no --cachegrind-out-file=/dev/null "$G/bin/pw" $k 2>&1 >/dev/null | awk -v k=$k -v s=$side '/I *refs/{gsub(",","",$NF); print s, k, $NF}'
  done
done > "$G/out/ir.txt"
python3 -I - "$G/out/ir.txt" "${3:-}" <<'PY'
import sys
v = {}
for line in open(sys.argv[1]):
    s, k, n = line.split(); v.setdefault(k, {})[s] = int(n)
limit = float(sys.argv[2]) if sys.argv[2] else None
worse = False
for k in sorted(v):
    a, b = v[k]['a'], v[k]['b']
    d = 100 * (b - a) / a
    bad = limit is not None and d > limit
    worse = worse or bad
    print(f"{k:18s} {a:12d} {b:12d} {d:+8.2f}%" + ("  REGRESSION" if bad else ""))
sys.exit(1 if worse else 0)
PY
