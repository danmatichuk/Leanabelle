#!/bin/bash
# Totals over the runs of chain_runs.sh: summarize.sh <work directory>
# The core modules are those of core_order.txt; everything else in the results is mod8. Runs that
# were retried (failed_run*) are not counted.
here="$(cd "$(dirname "$0")" && pwd)"
work="$1"
cat "$work"/run*.tsv | awk -F'\t' -v core="$here/core_order.txt" '
  BEGIN { while ((getline l < core) > 0) { sub(/\r$/, "", l); c[l] = 1 } }
  $1 == "M" { k = ($2 in c) ? "core" : "mod8"; n[k]++; d[k] += $3; ok[k] += $4; f[k] += $5; t[k] += $6; tr[k] += $7; s[k] += $9 }
  $1 == "F" { k = ($2 in c) ? "core" : "mod8"; if ($5 ~ /^unknown constant/) u[k]++ }
  END { for (k in n) printf "%s: %d modules, %d declarations: %d ok, %d trusted, %d failed (%d of them unknown constants), %d timed out; %.0f s\n", k, n[k], d[k], ok[k], tr[k], f[k], u[k], t[k], s[k] }'
echo "failures and timeouts:"
cat "$work"/run*.tsv | awk -F'\t' '$1 == "F" || $1 == "T"' | cut -c1-200 | head -40
