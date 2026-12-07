#!/bin/bash
# Checks module files in order, in one environment, with plain Poly/ML (no Isabelle).
#   run.sh <list file> [heap, e.g. 4G] [time limit of the run in seconds]
# The list file names one module file per line (absolute paths), dependencies first.
# One GC thread: with parallel GC threads the run failed at random with "Run out of store".
# Environment: MLCHECK_DECL_SECONDS (per declaration, default 30), MLCHECK_TEMP_LIMIT (temporary
# nodes before they are dropped, default 3000000), MLCHECK_VERBOSE=1, MLCHECK_OUT (results file).
here="$(cd "$(dirname "$0")" && pwd)"
POLY="${POLY:-/c/Users/user/.isabelle/contrib/polyml-5.9.2-6/x86_64-windows/poly.exe}"
export MLCHECK_LIST="$1"
heap="${2:-4G}"
limit="${3:-600}"
export MLCHECK_OUT="${MLCHECK_OUT:-$here/results.tsv}"
cd "$here"
# MLCHECK_SAVE=<file>: save the checked environment at the end (Poly/ML saved state);
# MLCHECK_LOAD=<file>: start from such a state instead of an empty environment.
if [ -n "$MLCHECK_LOAD" ]; then
  timeout "$limit" "$POLY" -q --minheap "${MINHEAP:-2G}" --maxheap "$heap" --gcthreads 1 \
    --eval "PolyML.SaveState.loadState \"$MLCHECK_LOAD\";" --eval 'Main.main ();' </dev/null
else
  timeout "$limit" "$POLY" -q --minheap "${MINHEAP:-2G}" --maxheap "$heap" --gcthreads 1 --eval 'use "load.sml"; Main.main ();' </dev/null
fi
echo "exit $?"
