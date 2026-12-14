#!/bin/sh
# Checks every proof: ./proofs/check.sh. Needs elan (https://github.com/leanprover/elan).
# The first run downloads the Lean version of lean-toolchain, and from Mathlib only the modules that the proofs import,
# into proofs/.lake (about 1.4 GB, not in git).
set -e
cd "$(dirname "$0")"
PATH="$HOME/.elan/bin:$PATH"
command -v lake > /dev/null || { echo "check.sh: no lake; install elan first" >&2; exit 1; }
export MATHLIB_NO_CACHE_ON_UPDATE=1 # not all of Mathlib
# shellcheck disable=SC2046 # one argument per module
lake exe cache get $(grep -rhoE '^public import Mathlib[A-Za-z0-9_.]*' Libq | sed 's/public import //' | sort -u)
lake build --wfail # any warning fails, so a `sorry` does
