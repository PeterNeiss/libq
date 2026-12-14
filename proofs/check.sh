#!/bin/sh
# Checks every proof, and that the Lean definitions compute what the C++ does: ./proofs/check.sh.
# Needs elan (https://github.com/leanprover/elan), and GCC 16 (g++-16, or CXX) for the second part.
# The first run downloads the Lean version of lean-toolchain, and from Mathlib only the modules that the proofs import,
# into proofs/.lake (about 2.5 GB, not in git).
set -e
cd "$(dirname "$0")"
PATH="$HOME/.elan/bin:$PATH"
command -v lake > /dev/null || { echo "check.sh: no lake; install elan first" >&2; exit 1; }
export MATHLIB_NO_CACHE_ON_UPDATE=1 # not all of Mathlib
# shellcheck disable=SC2046 # one argument per module
lake exe cache get $(grep -rhoE '^public import Mathlib[A-Za-z0-9_.]*' Libq | sed 's/public import //' | sort -u)
lake build --wfail # any warning fails, so a `sorry` does

CXX=${CXX:-g++-16}
if command -v "$CXX" > /dev/null; then
  "$CXX" -std=c++26 -freflection -O1 -ffp-contract=off -I ../include cases.cpp -o .lake/cases
  .lake/cases > .lake/cases.txt
  lake env lean --run Check.lean .lake/cases.txt
else
  echo "check.sh: no $CXX: the Lean definitions are not compared with the C++"
fi
