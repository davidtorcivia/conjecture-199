#!/bin/sh
# explicit check of each blow-up with a 600 s limit per graph
while IFS= read -r line; do
  lab=$(echo "$line" | cut -d' ' -f1)
  echo "$line" | nice timeout 600 ./chk -vt -all > tmp_xval.out 2>/dev/null; rc=$?
  if [ $rc -eq 124 ]; then echo "$lab TIMEOUT(600s)"; else cat tmp_xval.out; fi
done < xval_sorted.txt
