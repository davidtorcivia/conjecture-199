# Completion lemma test.  For a graph G and a vertex set C with G[C] connected, let G+ = G + all edges inside N(C)
# (N(C) = vertices outside C with a neighbour in C).  Question: is tree(G+) <= tree(G)?
#   (a) for C a clique,  (b) for C any connected set.
import random, itertools
def tree_num(adj,n):
    best=1
    # grow induced trees by DFS over connected induced acyclic sets (small n)
    seen=set()
    def grow(mask,size):
        nonlocal best
        if size>best: best=size
        cand=0
        m=mask
        while m:
            v=(m&-m).bit_length()-1; m&=m-1
            cand|=adj[v]
        cand&=~mask
        while cand:
            v=(cand&-cand).bit_length()-1; cand&=cand-1
            if bin(adj[v]&mask).count("1")==1:
                nm=mask|1<<v
                if nm not in seen:
                    seen.add(nm); grow(nm,size+1)
    for v in range(n):
        seen.add(1<<v); grow(1<<v,1)
    return best
def connected(adj,mask):
    st=mask&-mask; seen=st; fr=st
    while fr:
        v=(fr&-fr).bit_length()-1; fr&=fr-1
        nb=adj[v]&mask&~seen; seen|=nb; fr|=nb
    return seen==mask
random.seed(1); stats={'clique':[0,0],'conn':[0,0]}; examples={'clique':None,'conn':None}
for trial in range(1500):
    n=random.randint(5,9); p=random.choice([0.3,0.45,0.6])
    adj=[0]*n
    for a in range(n):
        for b in range(a+1,n):
            if random.random()<p: adj[a]|=1<<b; adj[b]|=1<<a
    if not connected(adj,(1<<n)-1): continue
    t0=tree_num(adj,n)
    for C in range(1,(1<<n)-1):
        if not connected(adj,C): continue
        vs=[v for v in range(n) if C>>v&1]
        isclique=all(adj[a]>>b&1 for a in vs for b in vs if a<b)
        if len(vs)>4 and not isclique: continue
        N=0
        for v in vs: N|=adj[v]
        N&=~C
        ns=[v for v in range(n) if N>>v&1]
        adj2=adj[:]
        for a in ns:
            for b in ns:
                if a!=b: adj2[a]|=1<<b
        if adj2==adj: continue
        t1=tree_num(adj2,n)
        key='clique' if isclique else 'conn'
        stats[key][0]+=1
        if t1>t0:
            stats[key][1]+=1
            if examples[key] is None: examples[key]=(n,adj,vs,t0,t1)
print("clique C: cases %d, tree increased in %d"%tuple(stats['clique']))
print("connected non-clique C: cases %d, tree increased in %d"%tuple(stats['conn']))
print(examples)
