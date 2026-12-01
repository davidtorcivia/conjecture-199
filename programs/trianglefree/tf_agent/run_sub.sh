#!/bin/zsh
cd <scratch>/tf_agent
for spec in "A7x1 5" "A3x3 7" "A4x2 6" "A8x1 6" "A2x4 5" "A9x1 7" "A2x5 7" "A4x2 5" "A3x3 6" "A2x5 6" "A3x3 5" "A5x2 8" "A10x1 8" "A3x2 4" "A6x1 4"; do
  b=${spec% *}; k=${spec#* }
  timeout 1200 ../satenv/bin/python satsub.py $b $k 2>&1 | grep -v "^it" | cut -c1-600 >> sub.log
  echo "-- finished $b $k (exit/timeout)" >> sub.log
done
echo DONE >> sub.log
