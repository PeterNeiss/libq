#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# The weekly regression gate: the working tree's sources built against a
# baseline's headers (a) and the head's (b), with the same compiler:
#   run time      irgate.sh, the cachegrind Ir of perf_workload's 20 keys:
#                 at most +1 % each;
#   compile time  units_compile_time.sh's units.hpp TUs, the headers a
#                 program with units and printing includes, and five heavy
#                 examples (math, geometric algebra, big numbers), the CPU
#                 seconds and peak memory of the best of three compiles (the
#                 sides alternating): at most +10 % each.
# It exits 1 on a regression, and when a source no longer compiles against
# the baseline's headers (then bump tools/perf_gate/baseline). The table is
# markdown, also appended to $GITHUB_STEP_SUMMARY when that is set.
#
# Usage: weekly_gate.sh <baseline-include> <head-include>
#        (needs valgrind and GNU time; the compiler is $CXX, default g++-16)
# A baseline include dir:
#   git archive "$(cat tools/perf_gate/baseline)" include | tar -x -C <dir>
set -uo pipefail
export LC_ALL=C
R=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
A=${1:?baseline include dir}; B=${2:?head include dir}
export CXX=${CXX:-g++-16}
ir_limit=1; compile_limit=10
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
status=0

# Run time.
"$R/tools/perf_gate/irgate.sh" "$A" "$B" "$ir_limit" > "$W/ir.txt" || status=1

# Compile time.
bash "$R/tools/units_compile_time.sh" --sources "$W/tu" 200
printf '#include <q/id.hpp>\n#include <q/id/io.hpp>\n#include <q/units.hpp>\n#include <q/units/io.hpp>\nint main() {}\n' \
  > "$W/tu/headers.cpp"
: > "$W/compile.txt"
for tu in "$W/tu/include.cpp" "$W/tu/headers.cpp" "$W/tu/plain.cpp" "$W/tu/exprs.cpp" \
          "$R/examples/quaternions.cpp" "$R/examples/rsa.cpp" "$R/examples/moon_rocket.cpp" \
          "$R/examples/audio_math.cpp" "$R/examples/planck_to_cosmos.cpp"; do
  for _ in 1 2 3; do
    for side in a b; do
      inc=$A; [ $side = b ] && inc=$B
      if /usr/bin/time -o "$W/time" -f "%U %S %M" \
           "$CXX" -std=c++26 -freflection -O2 -I "$inc" -c "$tu" -o /dev/null 2> "$W/err"; then
        echo "$side $(basename "$tu") $(cat "$W/time")" >> "$W/compile.txt"
      else
        echo "$side $(basename "$tu") failed" >> "$W/compile.txt"
        head -5 "$W/err" >&2
      fi
    done
  done
done

python3 -I - "$W" "$compile_limit" > "$W/table.md" <<'PY' || status=1
import sys
w, limit = sys.argv[1], float(sys.argv[2])
print("| Gate | Row | Baseline | Head | Change | |")
print("|---|---|---|---|---|---|")
bad = False
ir = [l.split() for l in open(f"{w}/ir.txt") if l.strip()]
for p in ir:
    print(f"| Ir | {p[0]} | {p[1]} | {p[2]} | {p[3]} | {'REGRESSION' if 'REGRESSION' in p else 'ok'} |")
if not ir:
    print("| Ir | perf_workload | | | | did not build against one side |")
    bad = True
compiles = [l.split() for l in open(f"{w}/compile.txt")]
best, failed = {}, set()
for p in compiles:
    side, tu = p[0], p[1]
    if p[2] == "failed":
        failed.add((tu, side))
        continue
    cpu, mb = float(p[2]) + float(p[3]), int(p[4]) / 1024
    b = best.setdefault((tu, side), [cpu, mb])
    b[0], b[1] = min(b[0], cpu), min(b[1], mb)
for tu in dict.fromkeys(p[1] for p in compiles):
    if (tu, "a") in failed or (tu, "b") in failed:
        side = "baseline's (bump tools/perf_gate/baseline)" if (tu, "a") in failed else "head's"
        print(f"| compile | {tu} | | | | does not compile against the {side} headers |")
        bad = True
        continue
    for i, (what, fmt) in enumerate([("CPU s", "{:.2f}"), ("peak MB", "{:.0f}")]):
        a, b = best[(tu, "a")][i], best[(tu, "b")][i]
        d = 100 * (b - a) / a
        worse = d > limit
        bad = bad or worse
        print(f"| {what} | {tu} | {fmt.format(a)} | {fmt.format(b)} | {d:+.1f}% | {'REGRESSION' if worse else 'ok'} |")
sys.exit(1 if bad else 0)
PY
cat "$W/table.md"
if [ -n "${GITHUB_STEP_SUMMARY:-}" ]; then
  cat "$W/table.md" >> "$GITHUB_STEP_SUMMARY"
fi
exit $status
