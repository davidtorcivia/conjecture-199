# col3.py < lines: 3-colourability by SAT
import sys
from hom import k3col
from conv import parse
c=[0,0]
for l in sys.stdin:
    if not l.strip(): continue
    lab,n,E=parse(l); r=k3col(n,E); c[r]+=1
    if not r: print(lab,"NOT 3-colourable",flush=True)
print("total %d graphs: %d 3-colourable, %d not"%(sum(c),c[1],c[0]))
