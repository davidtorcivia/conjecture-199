# One-repeat configurations.  G non-traceable, x a vertex such that G + (a true twin of x) IS traceable
# (equivalently: G has a spanning walk visiting x twice and every other vertex once).
# Reduction: Conjecture 199 holds iff no graph in the hypothesis class has such an x.
# Test of a bold "star lemma": for such G, does some such x have kappa(G)+2 pairwise non-adjacent neighbours
# (so that the star at x is already an induced tree on kappa+3 vertices)?   All connected graphs on n vertices.
import sys, subprocess, itertools
from collections import Counter
src=open('slacktab.py').read()
exec(src[:src.rindex("cmd=[")])
n=int(sys.argv[1]); flags=sys.argv[2] if len(sys.argv)>2 else "-cq"
def alphaN(adj,n,x):
    vs=[u for u in range(n) if adj[x]>>u&1]; best=0
    for r in range(len(vs),0,-1):
        for c in itertools.combinations(vs,r):
            if all(not adj[a]>>b&1 for a,b in itertools.combinations(c,2)): return r
    return 0
cnt=Counter(); ex={}
for line in subprocess.Popen(["/opt/homebrew/bin/geng",flags,str(n)],stdout=subprocess.PIPE,text=True).stdout:
    nn,adj=g6(line)
    if traceable(adj,nn): continue
    X1=[]
    for x in range(nn):
        a2=[a|((1<<nn) if (a>>x&1) else 0) for a in adj]; a2[x]|=1<<nn; a2.append(adj[x]|1<<x)
        if traceable(a2,nn+1): X1.append(x)
    if not X1: cnt["no one-repeat walk"]+=1; continue
    k=kappa(adj,nn); t=tree(adj,nn)
    best=max(alphaN(adj,nn,x) for x in X1)
    key=("one-repeat","star at a repeat vertex has >= kappa+2 leaves" if best>=k+2 else "NO big star: kappa=%d tree=%d best alpha(N(x))=%d"%(k,t,best))
    cnt[key]+=1
    if key not in ex: ex[key]=(line.strip(),X1)
print("n=%d %s:"%(n,flags)); 
for key in cnt: print("   ",key,cnt[key],ex.get(key,""))
