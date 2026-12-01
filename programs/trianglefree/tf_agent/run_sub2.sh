#!/bin/zsh
cd <scratch>/tf_agent
for spec in "A9x1 7" "A4x2 5" "A2x5 6"; do
  b=${spec% *}; k=${spec#* }
  echo "== start $b k=$k" >> sub2_2.log
  timeout 900 ../satenv/bin/python satsub.py $b $k 2>&1 | grep -v "^it" | cut -c1-700 >> sub2_2.log
  echo "-- end $b k=$k (finished or 900 s timeout)" >> sub2_2.log
done
echo DONE >> sub2_2.log
