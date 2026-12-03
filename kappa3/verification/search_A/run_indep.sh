#!/bin/bash
# usage: run_indep.sh TAG "extra args" n:K:mode ...
P=python3  # needs the python-sat package
cd "$(dirname "$0")"
TAG=$1; EXTRA=$2; shift 2
for s in "$@"; do
  IFS=: read n K m <<< "$s"
  $P indep_sat.py $n $K $m $EXTRA > indep_logs/${TAG}_${n}_${K}_${m}.log 2>&1
done
echo fin
