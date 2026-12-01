# Slack family: is  tree(G) <= kappa(G) + 1 + j  =>  V(G) can be covered by j vertex-disjoint paths   (j = 1 is Conjecture 199)?
# Also the cycle end j = 0 (tree <= kappa+1 => Hamiltonian).  Exhaustive over connected graphs on n vertices.
import sys, subprocess, itertools
from collections import Counter
src=open('nearmiss.py').read().split("def cover")[0]
exec(src.replace("n=int(sys.argv[1]); resmod=sys.argv[2] if len(sys.argv)>2 else None; maxgap=int(sys.argv[3]) if len(sys.argv)>3 else 3",""))
n=int(sys.argv[1]); resmod=sys.argv[2] if len(sys.argv)>2 else None
def pathcover(adj,n):
    # minimum number of vertex-disjoint paths covering V: add j-1 universal vertices and test traceability
    if traceable(adj,n): return 1
    for j in range(2,n+1):
        N=n+j-1; ad=[a|(((1<<(j-1))-1)<<n) for a in adj]+[((1<<N)-1)&~(1<<(n+i)) for i in range(j-1)]
        if traceable(ad,N): return j
def hamiltonian(adj,n):
    if n<3: return False
    full=(1<<n)-1; reach=[0]*(1<<n); reach[1]=1
    for S in range(1,full+1):
        if not S&1: continue
        r=reach[S]
        while r:
            v=(r&-r).bit_length()-1; r&=r-1
            nb=adj[v]&~S
            while nb:
                w=(nb&-nb).bit_length()-1; nb&=nb-1
                reach[S|1<<w]|=1<<w
    return (reach[full]&adj[0])!=0
cmd=["/opt/homebrew/bin/geng","-cq",str(n)]+([resmod] if resmod else [])
cnt=Counter(); bad=[]
for line in subprocess.Popen(cmd,stdout=subprocess.PIPE,text=True).stdout:
    nn,adj=g6(line)
    if traceable(adj,nn):
        # only the cycle end can fail
        pcn=1
    else: pcn=pathcover(adj,nn)
    k=kappa(adj,nn); t=tree(adj,nn); j=t-k-1          # smallest j with tree <= kappa+1+j
    if j<=0:
        ok=hamiltonian(adj,nn) or nn<3
        cnt[("j<=0",ok)]+=1
        if not ok: bad.append((line.strip(),k,t,"not hamiltonian"))
    else:
        ok=pcn<=j
        cnt[(min(j,4),ok)]+=1
        if not ok: bad.append((line.strip(),k,t,pcn))
print("n=%d %s:"%(n,resmod or ""),dict(sorted(cnt.items(),key=str)),"violations:",bad[:8],flush=True)
