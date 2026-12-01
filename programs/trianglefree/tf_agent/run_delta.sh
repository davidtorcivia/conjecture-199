#!/bin/zsh
# delta-based scan (tree <= delta+2, any kappa), non-bipartite
cd <scratch>/tf_agent
for spec in "13 3" "13 4" "13 5" "13 6" "14 3" "14 4" "14 5" "14 6" "15 4" "15 5" "15 6" "15 7" "16 5" "16 6" "16 7"; do
  n=${spec% *}; d=${spec#* }
  echo "== n=$n delta=$d" >> delta_scan.log
  /opt/homebrew/bin/geng -t -c -d$d -D$((d+1)) $n 2>/dev/null | ./scan $d 0 >> delta_scan.log 2>&1
done
echo DONE >> delta_scan.log
