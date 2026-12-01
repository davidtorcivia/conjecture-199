#!/bin/zsh
# usage: runcubes2.sh n outdir parallel isz [alphaeq]
n=$1; out=$2; par=$3; isz=$4; aeq=$5; last=$((n-1))
cd <scratch>
mkdir -p $out
if [ -n "$aeq" ]; then extra="ALPHAEQ=$aeq WH=1"; else extra=""; fi; extra="$extra DLO=4"
for b in $(python3 -c "print(' '.join(format(i,'0${isz}b') for i in range(2**$isz)))"); do echo $b; done | xargs -P $par -I{} sh -c "CUBE='$last:{}' $extra WN=1 W3=1 C4=1 ISZ=$isz LAZY=1 KAP=3 ./satenv/bin/python -u pbc23.py $n noprime > $out/c_{}.log 2>&1"
echo ALLDONE > $out/done.txt
