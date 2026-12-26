#!/usr/bin/env bash
# The generated headers of this branch.
#   generate.sh libq <libq clone> <tag>                                    libq-<version>.hpp
#   generate.sh mp-units <libq clone> <tag> <mp-units fork> <commit>       mp-units-libq-<commit>.hpp
# A published file is never changed, as links on Compiler Explorer include it: add a new one.
set -euo pipefail
cd "$(dirname "$0")"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
git -C "$2" archive "$3" include | tar -x -C "$T"
if [ "$1" = libq ]; then
  out=libq-${3#v}.hpp
  python3 -I amalgamate.py "$out" --root "$T/include" --notice notice-libq.txt --note "libq $3" \
    q/id.hpp q/id/io.hpp q/math.hpp q/units.hpp q/units/io.hpp
else
  out=mp-units-libq-$5.hpp
  git -C "$4" archive "$5" src | tar -x -C "$T"
  python3 -I amalgamate.py "$out" --root "$T/include" --root "$T/src/core/include" --root "$T/src/systems/include" \
    --root "$T/src/integrations/include" --notice notice-mp-units.txt --notice notice-libq.txt \
    --note "mp-units fork $5 with libq $3" \
    --define MP_UNITS_HOSTED=1 --define MP_UNITS_API_STD_FORMAT=1 --define MP_UNITS_API_CONTRACTS=0 \
    --define MP_UNITS_API_NO_CRTP=1 --define MP_UNITS_API_NATURAL_UNITS=1 --define MP_UNITS_API_THROWING_CONSTRAINTS=0 \
    q/id.hpp q/id/io.hpp mp-units/core.h mp-units/integrations/libq.h mp-units/systems/si.h
fi
