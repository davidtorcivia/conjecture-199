#!/bin/zsh
# usage: runblk2.sh n parallel timeout_seconds -- all blocks, largest k first, skipping finished ones, with a per-block time limit
n=$1; par=$2; tmo=$3; out=blk$n
cd <scratch>
mkdir -p $out
python3 -c "
import os
n=$n
for k in range(n-4,0,-1):
    for L in range(0,n-k-2):
        f='$out/b_%d_%d.log'%(k,L)
        if os.path.exists(f) and 'UNSAT' in open(f).read(): continue
        print('%d_%d'%(k,L))" | xargs -P $par -I{} sh -c 'kl={}; k=${kl%_*}; L=${kl#*_}; BLK="$k;*;$L" DLO=4 WH=1 ALPHAEQ=6 WN=1 W3=1 C4=1 ISZ=0 LAZY=1 KAP=3 timeout '$tmo' ./satenv/bin/python -u pbc26.py '$n' noprime > '$out'/b_{}.log 2>&1 || echo TIMEOUT >> '$out'/b_{}.log'
echo ALLDONE > $out/done.txt
