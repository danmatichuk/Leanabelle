#!/bin/bash
# Checks a long list of modules as a sequence of runs, each under the time cap, each starting from
# the saved state of the one before (the environment checked so far) and saving its own.
#   chain_runs.sh <list> <work directory> [budget seconds, default 400] [lines done] [state]
# The last two resume: the list lines already done, and the saved state that holds them.
# Results: <work>/run<k>.tsv and <work>/run<k>.log; states <work>/state<k> (the older ones are
# removed). Stops when the list is done, or when a run saves no state.
here="$(cd "$(dirname "$0")" && pwd)"
list="$1"; work="$2"; budget="${3:-400}"
mkdir -p "$work"
# one chain at a time: a lock beside the work directory (which a restart may delete) with the PID
lock="${work%/}.lock"
if [ -f "$lock" ] && kill -0 "$(cat "$lock")" 2>/dev/null; then
  echo "another chain is running (PID $(cat "$lock")); not starting"; exit 1
fi
echo $$ > "$lock"
trap 'rm -f "$lock"' EXIT
done_lines="${4:-0}"; prev="${5:-}"
k=$(ls "$work"/run*.log 2>/dev/null | wc -l); retried=""
total=$(grep -c . "$list")
while [ "$done_lines" -lt "$total" ]; do
  k=$((k + 1))
  tail -n +$((done_lines + 1)) "$list" > "$work/list$k.txt"
  rm -f "$work/progress$k"
  MLCHECK_LOAD="$prev" MLCHECK_SAVE="$(cygpath -m "$work/state$k")" MLCHECK_BUDGET="$budget" \
  MLCHECK_PROGRESS="$(cygpath -m "$work/progress$k")" MLCHECK_OUT="$(cygpath -m "$work/run$k.tsv")" \
  MLCHECK_GC_DECLS="${MLCHECK_GC_DECLS:-0}" MLCHECK_DECL_SECONDS="${MLCHECK_DECL_SECONDS:-20}" MLCHECK_TEMP_LIMIT="${MLCHECK_TEMP_LIMIT:-500000}" \
  MLCHECK_ENV_CACHE_LIMIT="${MLCHECK_ENV_CACHE_LIMIT:-1000000}" MINHEAP="${MINHEAP:-3G}" "$here/run.sh" "$work/list$k.txt" "${HEAP:-4G}" 595 > "$work/run$k.log" 2>&1
  if [ ! -s "$work/progress$k" ] || [ ! -s "$work/state$k" ]; then
    # once more from the same state (a run can fail when the machine is short of memory); the
    # failed run's files are kept aside and not counted
    if [ -z "$retried" ]; then
      echo "run $k: no state saved; again (see $work/failed_run$k.log)"
      mv "$work/run$k.log" "$work/failed_run$k.log"; mv "$work/run$k.tsv" "$work/failed_run$k.tsv" 2>/dev/null
      rm -f "$work/state$k" "$work/progress$k"
      retried=1; k=$((k - 1)); continue
    fi
    echo "run $k: no state saved (see $work/run$k.log)"; exit 1
  fi
  retried=""
  n=$(cat "$work/progress$k" | tr -d '\r\n ')
  done_lines=$((done_lines + n))
  echo "run $k: $n modules, $done_lines of $total; $(grep '^TOTAL' "$work/run$k.log" | cut -c1-160)"
  [ -n "$prev" ] && [ -z "$KEEP_STATES" ] && rm -f "$(cygpath -u "$prev")"
  prev="$(cygpath -m "$work/state$k")"
  [ "$n" -eq 0 ] && { echo "no progress"; exit 1; }
done
echo "all $total done"
