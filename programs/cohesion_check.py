# Brute-force controls for the two lemmas Theorem PC rests on (both due to Neon, hand-audited once):
#  Lemma P: T induced tree on m vertices, w outside with a neighbour in T  =>  T+w contains an induced tree through w on >= ceil(m/2)+1 vertices.
#  Cohesion: connected G with tree(G) <= t: no u, v, disjoint X in N(u), Y in N(v), |X| = t-1, |Y| = t-2, X u Y independent,
#            u not in Y, v not in X, no edges u-Y, v-X.            (t = kappa + 2)
import random, itertools
def pc(x): return bin(x).count("1")
def conn(adj,mask):
    if mask==0: return False
    st=mask&-mask; seen=st; fr=st
    while fr:
        v=(fr&-fr).bit_length()-1; fr&=fr-1
        nb=adj[v]&mask&~seen; seen|=nb; fr|=nb
    return seen==mask
def is_tree(adj,mask):
    k=pc(mask); e=0; m=mask
    while m:
        v=(m&-m).bit_length()-1; m&=m-1; e+=pc(adj[v]&mask)
    return e==2*(k-1) and conn(adj,mask)
random.seed(2); nP=0; nC=0; nCfg=0
for trial in range(4000):
    n=random.randint(5,9); p=random.choice([0.25,0.4,0.55,0.7])
    adj=[0]*n
    for a in range(n):
        for b in range(a+1,n):
            if random.random()<p: adj[a]|=1<<b; adj[b]|=1<<a
    full=(1<<n)-1
    if not conn(adj,full): continue
    trees=[m for m in range(1,1<<n) if is_tree(adj,m)]
    t=max(pc(m) for m in trees)
    # Lemma P on every induced tree and every outside neighbour
    treeset=set(trees)
    for m in random.sample(trees,min(40,len(trees))):
        nb=0; mm=m
        while mm:
            v=(mm&-mm).bit_length()-1; mm&=mm-1; nb|=adj[v]
        nb&=~m
        while nb:
            w=(nb&-nb).bit_length()-1; nb&=nb-1
            best=max(pc(sub|1<<w) for sub in subsets(m) if (sub|1<<w) in treeset) if False else None
            # enumerate sub-masks of m
            best=0; sub=m
            while True:
                cand=sub|1<<w
                if cand in treeset: best=max(best,pc(cand))
                if sub==0: break
                sub=(sub-1)&m
            assert best>=(pc(m)+1)//2+1, ("Lemma P",n,adj,m,w,best)
            nP+=1
    # cohesion with |X| = t-1, |Y| = t-2
    if t>=3:
        for u in range(n):
            for v in range(n):
                if u==v: continue
                Nu=[x for x in range(n) if adj[u]>>x&1 and x!=v and not adj[v]>>x&1]
                Nv=[y for y in range(n) if adj[v]>>y&1 and y!=u and not adj[u]>>y&1]
                if len(Nu)<t-1 or len(Nv)<t-2: continue
                for X in itertools.combinations(Nu,t-1):
                    Xm=sum(1<<x for x in X)
                    if any(adj[x]&Xm for x in X): continue
                    rest=[y for y in Nv if not (Xm>>y&1) and not (adj[y]&Xm)]
                    for Y in itertools.combinations(rest,t-2):
                        Ym=sum(1<<y for y in Y)
                        if any(adj[y]&Ym for y in Y): continue
                        nCfg+=1; raise AssertionError(("cohesion violated",n,adj,u,v,X,Y,t))
        nC+=1
print("Lemma P checked on",nP,"(tree, vertex) pairs; cohesion checked on",nC,"connected graphs; configurations found:",nCfg)
