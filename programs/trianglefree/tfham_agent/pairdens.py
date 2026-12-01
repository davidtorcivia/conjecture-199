# pairdens.py < lines: for graphs homomorphic to an Andrasfai graph A(j) (SAT finds a homomorphism f with minimal j):
# fibre sizes, and for every base edge ab actually used the minimum over x in V_a of |N(x) cap V_b| / |V_b|  ("pair density").
# Lemma H of REPORT.md needs pair density > 1/2 (precisely >= |V_b|/2+1) along a Hamilton cycle of the base.
import sys
from hom import andr, hom
from conv import parse
for line in sys.stdin:
    if not line.strip(): continue
    lab,n,E=parse(line); res=None
    for j in range(2,(n+1)//3+3):
        N,HE=andr(j); f=hom(n,E,N,HE)
        if f: res=(j,N,f); break
    if not res: print(lab,"no hom"); continue
    j,N,f=res; fib=[[v for v in range(n) if f[v]==c] for c in range(N)]; adj=[set() for _ in range(n)]
    for a,b in E: adj[a].add(b); adj[b].add(a)
    worst=1.0; bal=len(set(len(x) for x in fib))==1; hyp=bal
    for a in range(N):
        for b in range(N):
            if j<=(a-b)%N<2*j and fib[a] and fib[b]:
                for x in fib[a]:
                    c=len(adj[x]&set(fib[b])); d=c/len(fib[b]); worst=min(worst,d)
                    if 2*c<len(fib[b])+2: hyp=False     # Lemma H wants c >= t/2+1 on every pair (stronger than needed)
    print("%s n=%d minj=%d fibres=%s balanced=%s min_pair_density=%.3f LemmaH_hypothesis=%s"%(lab,n,j,[len(x) for x in fib],bal,worst,hyp),flush=True)
