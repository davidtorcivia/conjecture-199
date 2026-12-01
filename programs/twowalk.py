# 2-walks: a spanning walk visiting every vertex at most twice (equivalently: the double blow-up, every vertex replaced by two
# adjacent twins, has a Hamiltonian path; the double blow-up of a graph in the hypothesis class is again in the class).
# Probe: among connected graphs with sc(G) <= 1 (c(G-S) <= |S|+1 for all S) that are NOT traceable, which have a 2-walk?
# Reported by connectivity.
import sys, subprocess, itertools
from collections import Counter
src=open('slacktab.py').read()
exec(src[:src.rindex("cmd=[")])
n=int(sys.argv[1]); flags=sys.argv[2] if len(sys.argv)>2 else "-cq"
def twowalk(adj,n):
    pw=[3**i for i in range(n)]
    full=sum(2*p for p in pw)
    # states: (counts code, current vertex); search for a state with all counts >= 1
    seen=set(); stack=[]
    for v in range(n): seen.add((pw[v],v)); stack.append((pw[v],v))
    def allcov(code):
        for i in range(n):
            if code%3==0: return False
            code//=3
        return True
    while stack:
        code,v=stack.pop()
        if allcov(code): return True
        nb=adj[v]
        while nb:
            w=(nb&-nb).bit_length()-1; nb&=nb-1
            if (code//pw[w])%3<2:
                st=(code+pw[w],w)
                if st not in seen: seen.add(st); stack.append(st)
    return False
cnt=Counter(); ex={}
for line in subprocess.Popen(["/opt/homebrew/bin/geng",flags,str(n)],stdout=subprocess.PIPE,text=True).stdout:
    nn,adj=g6(line)
    if traceable(adj,nn): continue
    if sc(adj,nn)>1: continue
    k=kappa(adj,nn); w=twowalk(adj,nn)
    cnt[(k,w)]+=1
    if (k,w) not in ex: ex[(k,w)]=line.strip()
print("n=%d %s: non-traceable graphs with sc <= 1, by (kappa, has a 2-walk): %s; examples %s"%(n,flags,dict(sorted(cnt.items())),ex),flush=True)
