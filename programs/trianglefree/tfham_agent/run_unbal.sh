#!/bin/sh
# each run is killed after 300 s wall time if not finished (reported as TIMEOUT = undecided)
for k in 8 9; do
for w in 6,6,5,5,5 6,5,6,5,5 6,5,5,4,5 6,4,5,5,5 4,4,5,5,5 4,5,4,5,5 6,6,6,5,5 6,6,5,6,5 6,6,6,6,5 5,5,5,5,7 6,5,5,5,6 4,6,5,5,6; do
  nice timeout 300 <scratch>/satenv/bin/python satsub2.py A2w$w $k --enum 3 --out sat_unbal_members.txt > tmp_unbal.out 2>&1 ; rc=$?
  grep -E "RESULT|SOLUTION|UNSAT" tmp_unbal.out
  if [ $rc -eq 124 ]; then echo "RESULT base=A2w$w k=$k: TIMEOUT(300s) undecided"; fi
done; done
