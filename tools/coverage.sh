#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Which lines of include/q no test runs. Compiles each test with gcov's counters, runs it, and adds up the counts of a
# line over all tests and instantiations. A function that runs only at compile time has no lines here.
#
# Usage: coverage.sh <cxx> <gcov> <build-dir> [jobs]
# Writes <build-dir>/uncovered.txt (file:line: source) and prints a table by file.
set -euo pipefail
if (($# < 3)); then
  sed -n '3,8s/^# \{0,1\}//p' "$0" >&2
  exit 2
fi
root=$(cd "$(dirname "$0")/.." && pwd)
export root CXX=$1 GCOV=$2
mkdir -p "$3"
out=$(cd "$3" && pwd)
export out

one()
{
  set -e
  local name=$1 dir=$out/$1 more=()
  mkdir -p "$dir" && cd "$dir"
  rm -f ./*.gcda
  [[ $name != units_text ]] || more=("$root/tests/units_text_other.cpp") # (as in tests/CMakeLists.txt)
  "$CXX" -std=c++26 -freflection -O0 --coverage -I "$root/include" -I "$root/tests" \
    -DLIBQ_REFERENCE_MD="\"$root/docs/reference.md\"" -c "$root/tests/$name.test.cpp" -o t.o
  "$CXX" -std=c++26 -freflection -I "$root/include" -I "$root/tests" --coverage t.o "${more[@]}" -o t \
    -lgtest_main -lgtest
  ./t > log.txt || { echo "$name: a test fails" >&2; return 1; }
  "$GCOV" --json-format --stdout t.gcda > lines.json
  rm -f t t.o
}
export -f one

# (The programs without GTest's main, and the ones that only have to compile, are left out.)
find "$root/tests" -maxdepth 1 -name '*.test.cpp' -printf '%f\n' | sed 's/\.test\.cpp$//' \
  | grep -vxE 'accuracy|bench|certify|fuzz|mpfr|perf_codegen|perf_workload|freestanding_smoke|nofp_smoke|fwd_only' \
  | sort | xargs -P "${4:-2}" -I{} bash -c 'one "$1"' _ {}

python3 -I - "$root" "$out" <<'EOF'
import collections, glob, json, sys
root, out = sys.argv[1:]
lines = collections.defaultdict(collections.Counter)
for path in glob.glob(out + '/*/lines.json'):
    for text in open(path):
        for f in json.loads(text)['files']:
            if f['file'].startswith(root + '/include/q/'):
                for l in f['lines']:
                    lines[f['file']][l['line_number']] += l['count']
total = missed = 0
with open(out + '/uncovered.txt', 'w') as listing:
    for path in sorted(lines):
        name, source = path[len(root) + 9:], open(path).read().splitlines()
        bad = sorted(n for n, c in lines[path].items() if c == 0)
        total += len(lines[path])
        missed += len(bad)
        for n in bad:
            listing.write(f'{name}:{n}: {source[n - 1].strip()}\n')
        print(f'{name:44} {len(lines[path]):6} lines {len(bad):5} not run')
print(f'{"all":44} {total:6} lines {missed:5} not run, {100 * (total - missed) / total:.1f} % run')
EOF
