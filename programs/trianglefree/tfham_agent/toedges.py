# toedges.py label < lines : print "n\n a b\n..." edge list (format of tf_agent programs) for the graph with that label
import sys
from conv import parse
for l in sys.stdin:
    if l.split() and l.split()[0]==sys.argv[1]:
        lab,n,E=parse(l); print(n)
        for a,b in E: print(a,b)
        break
