#!/bin/sh
# second S5 batch, 300 s limit per run (TIMEOUT = undecided)
run1() {
  nice timeout 300 <scratch>/satenv/bin/python satsub2.py $1 $2 --enum 5 --out sat_s5_members.txt > tmp_s5.out 2>&1 ; rc=$?
  grep -E "RESULT|SOLUTION|UNSAT" tmp_s5.out
  if [ $rc -eq 124 ]; then echo "RESULT base=$1 k=$2: TIMEOUT(300s) undecided; last progress: $(grep '^it' tmp_s5.out | tail -1)"; fi
}
run1 A5x2 7; run1 A10x1 7; run1 A10x1 8; run1 A6x2 7; run1 A2x5 7; run1 A3x3 5; run1 A5x2 6; run1 A2x4 5; run1 A4x2 5; run1 A11x1 7; run1 A5x2 5
