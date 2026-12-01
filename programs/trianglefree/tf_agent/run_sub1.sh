#!/bin/zsh
cd <scratch>/tf_agent
for spec in "A2x5 7" "A2x4 5" "A3x3 6"; do
  b=${spec% *}; k=${spec#* }
  echo "== start $b k=$k" >> sub2_1.log
  timeout 900 ../satenv/bin/python satsub.py $b $k 2>&1 | grep -v "^it" | cut -c1-700 >> sub2_1.log
  echo "-- end $b k=$k (finished or 900 s timeout)" >> sub2_1.log
done
echo DONE >> sub2_1.log
