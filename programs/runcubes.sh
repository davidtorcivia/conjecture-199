#!/bin/zsh
# usage: runcubes.sh n outdir parallel
n=$1; out=$2; par=$3; last=$((n-1))
cd <scratch>
for b in $(python3 -c "print(' '.join(format(i,'05b') for i in range(32)))"); do echo $b; done | xargs -P $par -I{} sh -c "CUBE='$last:{}' WH=1 WN=1 ALPHAEQ=5 W3=1 C4=1 ISZ=5 LAZY=1 KAP=3 ./satenv/bin/python -u pbc22.py $n noprime > $out/c_{}.log 2>&1"
echo ALLDONE > $out/done.txt
