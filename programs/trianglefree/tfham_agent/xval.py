# xval.py: build explicit blow-ups B[t0] and B[t0-1] for fractional bases (from fracchk log) with n*t0<=LIM, to cross-validate
# the weighted search (wtree.h on the base) against the explicit search (tfn.h on the blow-up).
import sys
from conv import parse
from gen import line, blow
LIM=int(sys.argv[3]) if len(sys.argv)>3 else 128
mint={}
for l in open(sys.argv[1]):
    t=l.split()
    for i,x in enumerate(t):
        if x.startswith("min_t=") : mint[t[0]]=int(x[6:].rstrip(':'))
for l in open(sys.argv[2]):
    lab,n,E=parse(l)
    if lab not in mint or mint[lab]<2 or n*mint[lab]>LIM: continue
    t0=mint[lab]
    for t,exp in ((t0,1),(t0-1,0)):
        n2,E2=blow(n,E,t); print(line("%s[x%d]expect%d"%(lab,t,exp),n2,E2))
