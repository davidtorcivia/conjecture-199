# clebcert.py: second certificate that "Clebsch[6] - lifted 2-factor" (and the same graph plus an edge) is not 3-colourable:
# (1) exhaustive check over all 3^16 colourings (with vertex 0 fixed to colour 0: 3^15) that the Clebsch graph has no proper 3-colouring;
# (2) an explicit embedding of the Clebsch graph: base vertex v -> copy v*6 + c(v), where consecutive vertices of the removed
#     Hamilton cycle get different copy indices, so no removed edge (they join equal copy indices) is used.
import sys, itertools
from conv import parse
from named import clebsch
from cleb import hamcycle_base
import io, contextlib
n,E=clebsch(); adj=[[] for _ in range(n)]
for a,b in E: adj[a].append(b); adj[b].append(a)
# (1) backtracking over all colourings, counting proper ones (exhaustive)
cnt=0; col=[-1]*n
def rec(v):
    global cnt
    if v==n: cnt+=1; return
    for c in range(3):
        if all(col[u]!=c for u in adj[v] if u<v):
            col[v]=c; rec(v+1); col[v]=-1
rec(0); print("proper 3-colourings of the Clebsch graph (exhaustive backtracking):",cnt)
C=hamcycle_base(n,E); idx={C[i]:i%2 for i in range(n)}   # 16-cycle is even: alternate copy 0,1
for fn,lab in ((sys.argv[1],sys.argv[2]),(sys.argv[3],sys.argv[4])):
    for l in open(fn):
        if l.split()[0]==lab:
            _,N,EG=parse(l); es=set(EG)|set((b,a) for a,b in EG)
            ok=all((a*6+idx[a],b*6+idx[b]) in es for a,b in E)
            print(lab,": Clebsch graph embedded as a subgraph via v -> 6v + (position of v on the removed cycle mod 2):",ok)
