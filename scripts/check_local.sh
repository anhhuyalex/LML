#!/bin/bash
# Local verification before a push, sized for a 16 GB machine.
#
#   bash scripts/check_local.sh        lint only the modules changed since the base
#   bash scripts/check_local.sh full   lint the whole library instead
#
# BASE=<ref> overrides the base (default: the merge base with origin/main). Use BASE=origin/main
# while a merge of origin/main is uncommitted. LEAN_NUM_THREADS (default 3) limits parallel Lean
# processes; lower it if the machine swaps. LOG=<dir> chooses where the logs go.
#
# After a Tau Ceti update, first download its compiled files:
#   lake exe cache get && lake cache get --package=TauCeti
cd "$(dirname "$0")/.." || exit 2
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
LOG="${LOG:-$(mktemp -d)}"; mkdir -p "$LOG"; echo "logs: $LOG"; bad=0
run() { local n=$1; shift; local t=$SECONDS
  if "$@" > "$LOG/$n.log" 2>&1; then echo "ok    $n ($((SECONDS-t))s)"
  else echo "FAIL  $n ($((SECONDS-t))s)"; tail -25 "$LOG/$n.log"; bad=1; return 1; fi; }

base="${BASE:-$(git merge-base HEAD origin/main)}" || exit 2
mods=$( { git diff --name-only --diff-filter=d "$base" -- 'LeanMachineLearning/*.lean'
          git ls-files -o --exclude-standard -- 'LeanMachineLearning/*.lean'; } |
        sort -u | sed 's/\.lean$//; s#/#.#g')

run uses   python3 scripts/check_blueprint_uses.py
run mk_all lake exe mk_all --check
[ $bad = 0 ] || exit 1
run build  lake build LeanMachineLearning || exit 1
run checkdecls lake exe checkdecls blueprint/lean_decls
if [ "$1" = full ]; then run lint lake lint
elif [ -n "$mods" ]; then
  echo "$mods" | xargs -n 8 > "$LOG/batches"; i=0
  while read -r batch; do i=$((i+1)); run "lint$i" lake lint -- $batch </dev/null; done < "$LOG/batches"
fi
run decls  python3 scripts/check_blueprint_decls.py
echo "exit=$bad"
exit $bad
