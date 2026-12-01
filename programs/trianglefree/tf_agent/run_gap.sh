#!/bin/zsh
cd <scratch>/tf_agent
for spec in "15 4" "16 5" "17 6" "18 7"; do
  n=${spec% *}; d=${spec#* }
  echo "== n=$n delta>=$d" >> gap_scan.log
  /opt/homebrew/bin/geng -t -c -d$d $n 2>/dev/null | ./gap2 0 >> gap_scan.log 2>&1
done
echo DONE >> gap_scan.log
