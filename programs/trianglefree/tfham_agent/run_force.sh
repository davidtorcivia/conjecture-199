#!/bin/sh
# S3 test: forced degree K+1 at vertex 0 in balanced blow-ups (vertex-transitive bases, so vertex 0 is WLOG)
for spec in "A2x6 10" "A2x7 12" "A3x4 10" "A4x3 10" "A2x8 14" "A2x8 12" "A3x5 13" "A4x4 14"; do
  set -- $spec
  nice <scratch>/satenv/bin/python satsub2.py $1 $2 --force 0 --enum 3 --tlimit 2400 --out sat_force_members.txt
done
