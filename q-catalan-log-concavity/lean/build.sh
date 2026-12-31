#!/bin/bash
# Checks the whole proof. Usage: ./build.sh /path/to/mathlib
# (or ./build.sh /path/to/mathlib Tilt, to check one file and what it needs)
# Needs Lean 4.37.1 and a built Mathlib v4.37.1. Runs one file at a time, because some
# of the files with exact arithmetic need about 9 GB of memory. Allow an hour or more.
set -e -o pipefail
M=$(cd "${1:?give the path of a Mathlib checkout}" && pwd)
cd "$(dirname "$0")"
export LEAN_PATH=$(cd "$M" && lake env printenv LEAN_PATH):$PWD/.lake/out
declare -A seen
check() {  # check a file after the files it imports
  local f=$1 d
  [ -n "${seen[$f]}" ] && return 0
  seen[$f]=1
  for d in $(sed -n 's/^import QC\.//p' "QC/$f.lean" | tr . /); do check "$d"; done
  mkdir -p "$(dirname ".lake/out/QC/$f")"
  echo "checking QC/$f.lean"
  lean -R . -o ".lake/out/QC/$f.olean" "QC/$f.lean"
}
check "${2:-Main}"
