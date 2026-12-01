#!/bin/zsh
cd <scratch>/tf_agent
for spec in "4 12" "4 13" "4 14" "5 14" "5 15" "5 16" "5 17" "6 17" "5 18" "6 18" "6 19" "5 19" "7 20" "6 20" "5 20" "7 21" "6 21" "7 22" "6 22"; do
  k=${spec% *}; n=${spec#* }
  ../satenv/bin/python satsearch.py $k $n 2>&1 | grep -v "^it " >> sat.log
done
echo DONE >> sat.log
