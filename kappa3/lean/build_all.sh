#!/bin/sh
# Offline, sequential clean build against the pinned library; never rebuilds it.
set -eu
cd "$(dirname "$0")"
rm -rf build
mkdir -p build
while IFS= read -r file; do
  [ -n "$file" ] || continue
  log="build/${file%.lean}.log"
  mkdir -p "$(dirname "$log")"
  printf 'Compiling %s\n' "$file"
  if ./compile.sh "$file" > "$log" 2>&1; then
    printf 'PASS %s\n' "$file" >> build/RESULTS.txt
  else
    cat "$log"
    printf 'FAIL %s\n' "$file" >> build/RESULTS.txt
    exit 1
  fi
done < BUILD_ORDER.txt
cp build/K3/Audit.log AUDIT.txt
printf 'Clean build complete.\n'
