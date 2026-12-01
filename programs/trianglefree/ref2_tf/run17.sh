#!/bin/bash
# usage: run17.sh start step
cd "$(dirname "$0")"
for ((i=$1;i<64;i+=$2)); do
  /opt/homebrew/bin/geng -tcq -d5 -D6 17 $i/64 2>/dev/null | ./scan 5 > n17/out_$i.txt 2> n17/err_$i.txt
done
