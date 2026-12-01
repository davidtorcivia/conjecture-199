# Local completion experiment.  For a graph G and a vertex v let G_v := G + all edges inside N(v).
# (My completion lemma: tree(G_v) <= tree(G); and kappa cannot drop: the hypothesis class is closed under this operation.)
# Question: when does completion at v create a Hamiltonian path?  Collect the isomorphism types H = G[N(v)] for which
# G is NOT traceable but G_v IS ("bad" types), over all connected graphs on n vertices.  Types never bad are "safe".
import sys, subprocess, itertools
from collections import defaultdict
n=int(sys.argv[1])
def pc(x): return bin(x).count("1")
def g6(s):
    s=s.strip(); n=ord(s[0])-63; bits=[]
    for ch in s[1:]:
        v=ord(ch)-63
        for i in range(5,-1,-1): bits.append(v>>i&1)
    adj=[0]*n; idx=0
    for j in range(1,n):
        for i in range(j):
            if bits[idx]: adj[i]|=1<<j; adj[j]|=1<<i
            idx+=1
    return n,adj
def traceable(adj,n):
    full=(1<<n)-1; reach=[0]*(1<<n)
    for v in range(n): reach[1<<v]=1<<v
    for S in range(1,full):
        r=reach[S]
        if not r: continue
        nbs=0
        while r:
            v=(r&-r).bit_length()-1; r&=r-1; nbs|=adj[v]
        nbs&=~S
        while nbs:
            w=(nbs&-nbs).bit_length()-1; nbs&=nbs-1
            reach[S|1<<w]|=1<<w
    return reach[full]!=0
canon_cache={}
def canon(adj,verts):
    d=len(verts)
    key0=tuple(sorted(pc(adj[a]&sum(1<<b for b in verts)) for a in verts))
    best=None
    # canonical form: minimum edge bitstring over permutations consistent with sorted degrees (d <= 7)
    mask=sum(1<<b for b in verts)
    for perm in itertools.permutations(verts):
        code=0; bit=0
        for i in range(d):
            for j in range(i+1,d):
                if adj[perm[i]]>>perm[j]&1: code|=1<<bit
                bit+=1
        if best is None or code<best: best=code
    return (d,best)
def describe(d,code):
    # complement edges (non-edges of H) as a list, and alpha(H)
    pairs=[(i,j) for i in range(d) for j in range(i+1,d)]
    E=set(p for b,p in enumerate(pairs) if code>>b&1)
    non=[p for p in pairs if p not in E]
    alpha=max(len(c) for r in range(1,d+1) for c in itertools.combinations(range(d),r) if all((a,b) not in E for a,b in itertools.combinations(c,2)))
    return "non-edges %s alpha %d"%(non,alpha)
tot=defaultdict(int); bad=defaultdict(int); ex={}
for line in subprocess.Popen(["/opt/homebrew/bin/geng","-cq",str(n)],stdout=subprocess.PIPE,text=True).stdout:
    nn,adj=g6(line)
    if traceable(adj,nn): continue
    for v in range(nn):
        N=adj[v]; verts=[u for u in range(nn) if N>>u&1]
        if len(verts)>6: continue
        if all((adj[a]>>b&1) for a,b in itertools.combinations(verts,2)): continue
        key=(tuple(sorted(pc(adj[a]&N) for a in verts)),)
        ck=(frozenset(verts),tuple(adj[a]&N for a in verts))
        c=canon(adj,verts)
        tot[c]+=1
        a2=adj[:]
        for a in verts: a2[a]|=N&~(1<<a)
        if traceable(a2,nn):
            bad[c]+=1
            if c not in ex: ex[c]=(line.strip(),v)
print("n=%d: neighbourhood types seen at non-simplicial vertices of non-traceable graphs: %d; types that are sometimes bad: %d"%(n,len(tot),len(bad)))
safe=[c for c in tot if c not in bad]
print("SAFE types (never create a Hamiltonian path), with number of occurrences:")
for c in sorted(safe): print("   size %d: %s  x%d"%(c[0],describe(*c),tot[c]))
print("BAD types with fewest non-edges:")
for c in sorted(bad,key=lambda c:(c[0],-bin(c[1]).count('1')))[:14]: print("   size %d: %s  bad %d of %d, e.g. %s"%(c[0],describe(*c),bad[c],tot[c],ex[c]))
