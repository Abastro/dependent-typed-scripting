#!/bin/sh
# Build the library, then make sure each planted fault under must-fail/ is
# refused, and refused for the reason it was planted for.
#
# Run from this directory: ./check.sh
# Needs `lake` on the PATH. A missing tool fails the run.
set -eu
cd "$(dirname "$0")"

lake build ScriptsInLean dump-stage

# must_fail <file> <text the error must contain>...
must_fail() {
  file=$1
  shift
  if output=$(lake env lean "$file" 2>&1); then
    echo "FAIL: $file built, and it must not" >&2
    exit 1
  fi
  for expected in "$@"; do
    if ! printf '%s\n' "$output" | grep -qF -- "$expected"; then
      echo "FAIL: $file was refused, but the error does not mention: $expected" >&2
      printf '%s\n' "$output" >&2
      exit 1
    fi
  done
  echo "refused as planted: $file"
}

must_fail must-fail/ProofReplacedBySorry.lean \
  hollow_keeps_published_dumps_whole sorryAx
must_fail must-fail/AssumptionAddedAsAxiom.lean \
  first_dump_always_succeeds dump_never_fails
must_fail must-fail/NothingToCheck.lean \
  "nothing was checked"

# Every file under must-fail/ has to be named above.
listed=3
present=$(find must-fail -name '*.lean' | wc -l)
if [ "$present" -ne "$listed" ]; then
  echo "FAIL: must-fail/ holds $present files and this script runs $listed" >&2
  exit 1
fi
# The handler that starts real processes is not covered by any theorem.
./test-dump-stage.sh

echo "all checks passed"
