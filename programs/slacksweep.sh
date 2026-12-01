#!/bin/zsh
# usage: slacksweep.sh kappa SL kmax
cd <scratch>
kap=$1; sl=$2; kmax=$3
for k in $(seq $((kap+1)) $kmax); do for m in $(seq $((k+1)) -1 2); do
  SL=$sl timeout 1800 ./satenv/bin/python splitslack.py $kap $k $m | head -$((m+1)) || echo "kap=$kap k=$k m=$m SL=$sl: TIMEOUT"
done; done
