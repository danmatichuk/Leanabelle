#!/bin/bash
# Writes the module lists that run.sh takes (Windows paths, as poly.exe reads them):
#   lists/core.txt             the core (export/mod, order of Modules/Lean_*.thy: core_order.txt)
#   lists/core_statements.txt  the same, theorems taken by their statements (a base for mod8)
#   lists/chain.txt            core_statements.txt, then export/mod8 in the order of its modules.txt
#   lists/all.txt              core.txt, then export/mod8 (all with proofs; for chain_runs.sh)
here="$(cd "$(dirname "$0")" && pwd)"
CORE="${CORE:-C:/Users/user/Documents/Code/CIC/export/mod}"
MOD8="${MOD8:-D:/Code/grh-lean/export/mod8}"
mkdir -p "$here/lists"
sed "s|^|$CORE/|;s|\$|.sexp|" "$here/core_order.txt" > "$here/lists/core.txt"
sed 's/^/statements /' "$here/lists/core.txt" > "$here/lists/core_statements.txt"
{ cat "$here/lists/core_statements.txt"
  tr -d '\r' < "$(cygpath -u "$MOD8")/modules.txt" | sed "s|^|$MOD8/|;s|\$|.sexp|"; } > "$here/lists/chain.txt"
# all.txt: the core and mod8, all with proofs (for chain_runs.sh)
{ cat "$here/lists/core.txt"; tail -n +656 "$here/lists/chain.txt"; } > "$here/lists/all.txt"
wc -l "$here"/lists/*.txt
