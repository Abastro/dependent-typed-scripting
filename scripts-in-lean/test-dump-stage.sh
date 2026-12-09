#!/bin/sh
# Run the compiled dump stage against stand-in programs in a scratch
# directory. This tests the handler, which no theorem covers: that what it
# starts and what it reports match what the proved script asked for.
#
# Run through ./check.sh, or directly after `lake build dump-stage`.
set -eu
cd "$(dirname "$0")"
program=$PWD/.lake/build/bin/dump-stage
[ -x "$program" ] || { echo "FAIL: $program is not built" >&2; exit 1; }

scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT

stand_in() {  # stand_in <name> <body>: an executable stand-in program
  printf '#!/bin/sh\n%s\n' "$2" > "$scratch/$1"
  chmod +x "$scratch/$1"
}
stand_in dump-whole    'echo "whole dump of $1"'
stand_in dump-partial  'echo "partial dump of $1"; exit 3'
stand_in succeed       'exit 0'
stand_in fail          'exit 1'
stand_in report        "echo \"\$1\" >> '$scratch/reports'"

failures=0
# expect <label> <wanted status> <wanted published content> <wanted report> -- <arguments...>
expect() {
  label=$1 wanted_status=$2 wanted_published=$3 wanted_report=$4
  shift 5
  echo "old dump" > "$scratch/dump.sql"
  rm -f "$scratch/reports"
  status=0
  "$program" "$@" > "$scratch/output" 2>&1 || status=$?
  published=$(cat "$scratch/dump.sql")
  report=$(cat "$scratch/reports" 2>/dev/null || true)
  if [ "$status" = "$wanted_status" ] && [ "$published" = "$wanted_published" ] &&
     [ "$report" = "$wanted_report" ]; then
    echo "as expected: $label"
  else
    echo "FAIL: $label" >&2
    echo "  status $status, wanted $wanted_status" >&2
    echo "  published '$published', wanted '$wanted_published'" >&2
    echo "  report '$report', wanted '$wanted_report'" >&2
    sed 's/^/  output: /' "$scratch/output" >&2
    failures=1
  fi
}

database="main:$scratch/dump.sql.tmp:$scratch/dump.sql"

expect "everything succeeds" 0 "whole dump of main" "" -- \
  "$scratch/dump-whole" "$scratch/succeed" "$scratch/report" "$database"
expect "a failed dump leaves the published dump alone and is reported" \
  1 "old dump" "dump failed: main" -- \
  "$scratch/dump-partial" "$scratch/succeed" "$scratch/report" "$database"
expect "a dump program that is missing is a failed dump" \
  1 "old dump" "dump failed: main" -- \
  "$scratch/no-such-program" "$scratch/succeed" "$scratch/report" "$database"
expect "a failed snapshot is reported" \
  1 "whole dump of main" "snapshot failed" -- \
  "$scratch/dump-whole" "$scratch/fail" "$scratch/report" "$database"
expect "a report that does not arrive has its own exit status" \
  2 "old dump" "" -- \
  "$scratch/dump-partial" "$scratch/succeed" "$scratch/fail" "$database"
expect "a staging file that is also a published file is refused" \
  64 "old dump" "" -- \
  "$scratch/dump-whole" "$scratch/succeed" "$scratch/report" \
  "main:$scratch/dump.sql:$scratch/dump.sql"

exit "$failures"
