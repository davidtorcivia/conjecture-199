#!/bin/sh
# exhaustive: connected triangle-free graphs on 18 vertices with 6 <= degree <= 7, part $1 of 3
nice /opt/homebrew/bin/geng -t -c -d6 -D7 18 $1/3 2> geng18_d6_$1.err | nice ./g6scan > scan18_d6_$1.txt 2> scan18_d6_$1.err
