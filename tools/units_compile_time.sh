#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Compile time of units.hpp: the best of three wall times for four TUs,
#   base     id.hpp (what units.hpp builds on; its text is units/io.hpp)
#   include  units.hpp, nothing used
#   plain    the same N expressions' num arithmetic without units (the
#            grids each one instantiates): the part units.hpp does not add
#   exprs    units.hpp and N distinct quantity expressions (mixed-unit sums,
#            products, conversions, kinds), each its own instantiations
# Not a ctest gate (wall time is noisy); docs/advanced/units-model.md records a run.
#
# Usage: units_compile_time.sh <cxx> <include-dir> [<std> [<N> [<flags>]]]
#        units_compile_time.sh --sources <dir> [<N>]   (only writes the four TUs
#        to <dir>, for tools/perf_gate/weekly_gate.sh)
set -euo pipefail
export LC_ALL=C

if [ "${1:-}" = --sources ]; then
  DIR="${2:?directory}"; N="${3:-200}"
  mkdir -p "$DIR"
else
  CXX="${1:?compiler}"; INC="${2:?include dir}"; STD="${3:-26}"; N="${4:-200}"
  read -r -a FLAGS <<< "${5:-}"
  DIR="$(mktemp -d)"
  trap 'rm -rf "$DIR"' EXIT
fi

printf '#include <q/id.hpp>\nint main() {}\n' > "$DIR/base.cpp"
printf '#include <q/units.hpp>\nint main() {}\n' > "$DIR/include.cpp"
{
  echo '#include <q/units.hpp>'
  echo 'using namespace q;'
  echo '// The expressions keep the old spellings, as local aliases of the ids they mean.'
  echo 'template <q::grid G, q::policy_flag P = q::checked>'
  echo 'using num = q::id<q::key{G, P}>;'
  echo 'template <q::reference R, class Rep>'
  echo 'using quantity = q::id<q::quantity_key<R, Rep>>;'
  echo 'template <q::reference R, q::origin_ref O, class Rep>'
  echo 'using quantity_point = q::id<q::point_key<R, O, Rep>>;'
  echo 'int sink(const auto& q) { return static_cast<int>(sizeof(q)); }'
  echo 'int main() {'
  echo '    int s = 0;'
  for ((i = 1; i <= N; ++i)); do
    case $((i % 5)) in
      0) echo "    s += sink(quantity<si::kilo(si::metre), num<{0, $i}>>{1, si::kilo(si::metre)} + std::cw<$i> * si::metre);" ;;
      1) echo "    s += sink((std::cw<$i> * si::newton) * (quantity<si::metre, num<{0, $i}>>{1, si::metre}));" ;;
      2) echo "    s += sink(quantity<si::metre / si::second, num<{0, $i}>>{1, si::metre / si::second}.in(si::kilo(si::metre) / si::hour));" ;;
      3) echo "    s += sink(quantity<isq::height[si::metre], num<{0, $i}>>{1, isq::height[si::metre]} + quantity<isq::width[si::metre], num<{0, $i}>>{1, isq::width[si::metre]});" ;;
      4) echo "    s += sink(point<si::degree_Celsius>(num<{-$i, $i}>{0}).point_for(si::absolute_zero));" ;;
    esac
  done
  echo '    return s == 0;'
  echo '}'
} > "$DIR/exprs.cpp"

{
  echo '#include <q/id.hpp>'
  echo 'using namespace q;'
  echo '// The kernels keep the old spelling: the name of the id it means.'
  echo 'template <q::grid G, q::policy_flag P = q::checked>'
  echo 'using num = q::id<q::key{G, P}>;'
  echo 'int sink(const auto& q) { return static_cast<int>(sizeof(q)); }'
  echo 'int main() {'
  echo '    int s = 0;'
  for ((i = 1; i <= N; ++i)); do
    case $((i % 5)) in
      0) echo "    s += sink(num<{0, $i}>{1} * 1000_q + std::cw<$i>);" ;;
      1) echo "    s += sink(std::cw<$i> * num<{0, $i}>{1});" ;;
      2) echo "    s += sink(num<{0, $i}>{1} * 3.6_q);" ;;
      3) echo "    s += sink(num<{0, $i}>{1} + num<{0, $i}>{1});" ;;
      4) echo "    s += sink(num<{-$i, $i}>{0} + 273.15_q);" ;;
    esac
  done
  echo '    return s == 0;'
  echo '}'
} > "$DIR/plain.cpp"

if [ "${1:-}" = --sources ]; then
  exit 0
fi

best() {
  local b=""
  for _ in 1 2 3; do
    local t0 t1
    t0=$(date +%s.%N)
    "$CXX" ${FLAGS[@]+"${FLAGS[@]}"} -std="c++${STD}" -freflection -I "$INC" -c "$1" -o /dev/null
    t1=$(date +%s.%N)
    b=$(awk -v t0="$t0" -v t1="$t1" -v b="$b" 'BEGIN { d = t1 - t0; print (b == "" || d < b) ? d : b }')
  done
  awk -v b="$b" 'BEGIN { printf "%.2f", b }'
}

base=$(best "$DIR/base.cpp")
incl=$(best "$DIR/include.cpp")
plain=$(best "$DIR/plain.cpp")
expr=$(best "$DIR/exprs.cpp")
echo "$CXX -std=c++$STD: base ${base}s, units.hpp ${incl}s, $N num expressions ${plain}s, as quantities ${expr}s"
