#!/bin/sh
# exhaustive: connected triangle-free graphs on 17 vertices with 5 <= degree <= 6, part $1 of 2
nice /opt/homebrew/bin/geng -t -c -d5 -D6 17 $1/2 2> geng17_$1.err | nice ./g6scan > scan17_$1.txt 2> scan17_$1.err
echo "exit status geng|scan pipeline finished" >> scan17_$1.err
