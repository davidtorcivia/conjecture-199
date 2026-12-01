#!/bin/zsh
# usage: runblk.sh n parallel  -- all blocks (k = number of degree-3 vertices, L = size of the low part), alpha <= 6
n=$1; par=$2; out=blk$n
cd <scratch>
mkdir -p $out
python3 -c "
n=$n
for k in range(1,n-3):
    for L in range(0,n-k-2):
        print('%d_%d'%(k,L))" | xargs -P $par -I{} sh -c 'kl={}; k=${kl%_*}; L=${kl#*_}; BLK="$k;*;$L" DLO=4 WH=1 ALPHAEQ=6 WN=1 W3=1 C4=1 ISZ=0 LAZY=1 KAP=3 ./satenv/bin/python -u pbc26.py '$n' noprime > '$out'/b_{}.log 2>&1'
echo ALLDONE > $out/done.txt
