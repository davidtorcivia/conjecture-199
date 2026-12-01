#!/bin/sh
# S5: kappa = 5,6,7 inside small Andrasfai blow-ups. Each run killed after 600 s (TIMEOUT = undecided).
for spec in "A6x1 5" "A2x4 7" "A3x3 6" "A5x2 7" "A10x1 7" "A10x1 8" "A6x2 7" "A2x5 7" "A3x3 5" "A5x2 6" "A2x4 5" "A4x2 5" "A5x2 5" "A11x1 7" "A12x1 7" "A4x3 7" "A2x6 7"; do
  set -- $spec
  nice timeout 600 <scratch>/satenv/bin/python satsub2.py $1 $2 --enum 5 --out sat_s5_members.txt > tmp_s5.out 2>&1 ; rc=$?
  grep -E "RESULT|SOLUTION|UNSAT" tmp_s5.out
  if [ $rc -eq 124 ]; then echo "RESULT base=$1 k=$2: TIMEOUT(600s) undecided; last progress: $(grep '^it' tmp_s5.out | tail -1)"; fi
done
