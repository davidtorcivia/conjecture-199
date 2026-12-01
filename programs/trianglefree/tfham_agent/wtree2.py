# wtree2.py t [target] < base line : INDEPENDENT python re-implementation of the weighted induced-tree maximum for the
# uniform blow-up B[t] of a vertex-transitive base B (root 0 only; circulants are vertex-transitive by translation).
# Different organisation from wtree.h: binary include/exclude branching on one candidate, value recomputed from tree degrees,
# bound = (current optimistic value) + (total weight of all vertices that could still be added) - (greedy matching correction).
# Prints the maximum of  #internal + t*#leaves  over induced trees of B through vertex 0 if below target, else a witness.
import sys
from conv import parse
sys.setrecursionlimit(10000)
t=int(sys.argv[1]); lab,n,E=parse(sys.stdin.readline())
adj=[0]*n
for a,b in E: adj[a]|=1<<b; adj[b]|=1<<a
k=bin(adj[0]).count('1'); assert all(bin(x).count('1')==k for x in adj)
target=int(sys.argv[2]) if len(sys.argv)>2 else t*k+3
best=[0,None]; nodes=[0]
def value(deg):   # deg: dict vertex -> degree inside the tree
    m=len(deg)
    if m==1: return 1
    if m==2: return 1+t
    return sum(1 if d>=2 else t for d in deg.values())
def rec(T,deg,once,twice,excl):
    nodes[0]+=1
    val=value(deg)
    if val>best[0]: best[0]=val; best[1]=T
    if best[0]>=target: return True
    cand=once&~twice&~T&~excl
    if not cand: return False
    zero=((1<<n)-1)&~once&~T&~excl
    opt=sum(1 if d>=2 else t for d in deg.values())
    # candidates that end up in the tree are pairwise non-adjacent: greedy matching inside cand
    r=cand; c=0
    while r:
        v=(r&-r).bit_length()-1; r&=r-1; c+=1
        a=adj[v]&r
        if a: r&=~(a&-a)
    if opt+t*(c+bin(zero).count('1'))<target: return False
    v=(cand&-cand).bit_length()-1; p=(adj[v]&T).bit_length()-1
    # include v
    deg[v]=1; deg[p]+=1
    if rec(T|(1<<v),deg,once|adj[v],twice|(once&adj[v]),excl): return True
    del deg[v]; deg[p]-=1
    # exclude v
    return rec(T,deg,once,twice,excl|(1<<v))
found=rec(1,{0:0},adj[0],0,0)
if found: print("%s t=%d: induced tree with value %d >= target %d EXISTS: %s (nodes %d)"%(lab,t,best[0],target,[i for i in range(n) if best[1]>>i&1],nodes[0]))
else: print("%s t=%d k=%d: NO induced tree with #internal + t*#leaves >= %d; best value seen %d, kappa(B[t])=t*k=%d (nodes %d)"%(lab,t,k,target,best[0],t*k,nodes[0]))
