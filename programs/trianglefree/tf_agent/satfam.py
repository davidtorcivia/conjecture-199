# satfam.py k n families   : like satsearch but only forbids induced trees (>= k+3 vertices) from chosen families.
# families (string of letters): A = O-edge double star with I-leaves; D = O-centre u + W subset N_O(u) + I_u + I-pendants of W;
#   S = I-centre b + L subset N(b) + I-pendants;  F = double stars at any edge;  X = I-O edge double star
# I = {0..k+1} independent, edge (k+2,k+3) outside I; min deg >= k, max deg <= k+1; triangle-free; connected; non-bipartite (lazy).
import sys, itertools, time, random
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
k=int(sys.argv[1]); n=int(sys.argv[2]); fam=sys.argv[3]; maximal=('M' in fam)
nI=k+2; target=k+3; Imask=(1<<nI)-1
var={}; cnt=0
for a in range(n):
    for b in range(a+1,n):
        if b<nI: continue
        cnt+=1; var[(a,b)]=cnt
def V(a,b):
    if a>b: a,b=b,a
    return var.get((a,b))
top=cnt
s=Cadical153()
for a,b,c in itertools.combinations(range(n),3):
    x,y,z=V(a,b),V(a,c),V(b,c)
    if x and y and z: s.add_clause([-x,-y,-z])
for v in range(n):
    lits=[V(v,u) for u in range(n) if u!=v and V(v,u)]
    c=CardEnc.atleast(lits=lits,bound=k,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
    for cl in c.clauses: s.add_clause(cl)
    c=CardEnc.atmost(lits=lits,bound=k+1,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
    for cl in c.clauses: s.add_clause(cl)
s.add_clause([V(nI,nI+1)])
if maximal:
    for v in range(nI,n): s.add_clause([V(v,b) for b in range(nI)])
def bits(m):
    while m:
        l=m&-m; yield l.bit_length()-1; m^=l
def popc(x): return bin(x).count("1")
def subsets(m):
    s_=m
    while True:
        yield s_
        if s_==0: break
        s_=(s_-1)&m
def exactly_one(adj,L,pool):
    once=0; twice=0
    for x in bits(L):
        twice|=once&adj[x]; once|=adj[x]
    return once&~twice&pool
def find(adj):
    res=[]
    O=((1<<n)-1)&~Imask
    if 'A' in fam:
        for u in bits(O):
            for v in bits(adj[u]&O):
                if v>u and popc((adj[u]|adj[v])&Imask)>=k+1:
                    res.append((1<<u)|(1<<v)|((adj[u]|adj[v])&Imask))
    if 'D' in fam:
        for u in bits(O):
            for W in subsets(adj[u]&O):
                P=exactly_one(adj,W,Imask&~adj[u])
                if 1+popc(W)+popc(adj[u]&Imask)+popc(P)>=k+3:
                    res.append((1<<u)|W|(adj[u]&Imask)|P)
                    if len(res)>60: return res
    if 'S' in fam:
        for b in range(nI):
            for L in subsets(adj[b]):
                P=exactly_one(adj,L,Imask&~(1<<b))
                if 1+popc(L)+popc(P)>=k+3:
                    res.append((1<<b)|L|P)
                    if len(res)>120: return res
    if 'F' in fam or 'X' in fam:
        for x in range(n):
            for y in bits(adj[x]):
                if y<x: continue
                if 'F' not in fam and not ((x<nI) ^ (y<nI)): continue
                A=adj[x]&~(1<<y); B=adj[y]&~(1<<x)
                # max independent set in bipartite graph (A,B): brute force over subsets of smaller side
                best=None; bs=-1
                for XA in subsets(A):
                    nb=0
                    for a_ in bits(XA): nb|=adj[a_]
                    YB=B&~nb
                    if popc(XA)+popc(YB)>bs: bs=popc(XA)+popc(YB); best=XA|YB
                if bs>=k+1: res.append((1<<x)|(1<<y)|best)
                if len(res)>200: return res
    return res
def comp(adj,v):
    seen=1<<v; fr=seen
    while fr:
        x=(fr&-fr).bit_length()-1; fr&=fr-1
        nb=adj[x]&~seen; seen|=nb; fr|=nb
    return seen
def bipartition(adj):
    col=[-1]*n; col[0]=0; st=[0]
    while st:
        v=st.pop(); a=adj[v]
        while a:
            w=(a&-a).bit_length()-1; a&=a-1
            if col[w]<0: col[w]=1-col[v]; st.append(w)
            elif col[w]==col[v]: return None
    return col
it=0; t0=time.time(); ntree=0; nbip=0; ncon=0; full=(1<<n)-1
while True:
    it+=1
    if not s.solve():
        print("UNSAT k=%d n=%d fam=%s after %d iterations (%d tree clauses, %d bip, %d conn) %.0fs"%(k,n,fam,it,ntree,nbip,ncon,time.time()-t0)); break
    model=s.get_model(); adj=[0]*n
    for (a,b),x in var.items():
        if model[x-1]>0: adj[a]|=1<<b; adj[b]|=1<<a
    C=comp(adj,0)
    if C!=full:
        s.add_clause([V(a,b) for a in range(n) if C>>a&1 for b in range(n) if not C>>b&1 and V(a,b)]); ncon+=1; continue
    trees=find(adj)
    if trees:
        for T in set(trees):
            vs=list(bits(T)); cl=[]
            for a,b in itertools.combinations(vs,2):
                x=V(a,b)
                if x is None: continue
                cl.append(-x if adj[a]>>b&1 else x)
            s.add_clause(cl); ntree+=1
        continue
    col=bipartition(adj)
    if col is not None:
        s.add_clause([V(a,b) for a in range(n) for b in range(a+1,n) if col[a]==col[b] and V(a,b)]); nbip+=1; continue
    print("FOUND k=%d n=%d fam=%s it=%d %.0fs"%(k,n,fam,it,time.time()-t0))
    for v in range(n): print(v,[w for w in range(n) if adj[v]>>w&1])
    break
