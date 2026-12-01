# Independent checks (Fable) of two lemmas of Neon's note 63, section 2.3, on all small split graphs.
# (1) "Dummies on C": split graph with m <= k and c(G-S) <= |S|+1 for all S (Theorem 1's conclusion).  Then every longest cycle of
#     the dummy graph B_d contains z and every dummy.   (Non-vacuous only when B_d is not Hamiltonian.)
# (2) "Empty biclique bound" (EB): split graph with tree <= kappa+2 (kappa = min column degree).  If P subset of I and Q subset of K
#     are non-empty with no edges between them, then |K \ Q| >= kappa and every v in Q has  |R_v| <= 2kappa+1 - 2kappa|P|/(k-|Q|).
import sys, itertools
from fractions import Fraction as Fr
def pc(x): return bin(x).count("1")
def comps_count(adj,mask):
    c=0
    while mask:
        seen=mask&-mask; fr=seen
        while fr:
            v=(fr&-fr).bit_length()-1; fr&=fr-1
            x=adj[v]&mask&~seen; seen|=x; fr|=x
        c+=1; mask&=~seen
    return c
def longest_cycles(adj,n):
    best=0; sets=set()
    # DFS from each start vertex, canonical start = smallest vertex of the cycle
    for s in range(n):
        stack=[(s,1<<s,1)]
        while stack:
            v,used,ln=stack.pop()
            nb=adj[v]&~used
            if ln>=3 and adj[v]>>s&1:
                if ln>best: best=ln; sets={used}
                elif ln==best: sets.add(used)
            while nb:
                w=(nb&-nb).bit_length()-1; nb&=nb-1
                if w>s: stack.append((w,used|1<<w,ln+1))
    return best,sets
t1=t1nv=0; t2=t2c=0
for arg in sys.argv[1:]:
    k,m=[int(v) for v in arg.split(',')]
    for rows in itertools.combinations_with_replacement(range(1<<m),k):
        col=[sum(r>>x&1 for r in rows) for x in range(m)]
        if min(col)==0: continue
        n=k+m; adj=[0]*n
        for u in range(k):
            adj[u]|=((1<<k)-1)&~(1<<u)
            for x in range(m):
                if rows[u]>>x&1: adj[u]|=1<<(k+x); adj[k+x]|=1<<u
        full=(1<<n)-1
        # (2) EB for class members
        kap=min(col)
        tr=max(max(pc(r) for r in rows)+1, max((pc(a^b) for a,b in itertools.combinations(rows,2)),default=0)+2)
        if tr<=kap+2:
            t2+=1
            for Q in range(1,1<<k):
                nbQ=0
                for u in range(k):
                    if Q>>u&1: nbQ|=rows[u]
                freeI=((1<<m)-1)&~nbQ
                if freeI==0: continue
                Pm=freeI                       # largest P is the strongest for the bound; also test all sub-P
                sub=Pm
                while sub:
                    t2c+=1
                    assert k-pc(Q)>=kap,("EB size",rows,Q)
                    bound=2*kap+1-Fr(2*kap*pc(sub),k-pc(Q))
                    assert all(pc(rows[u])<=bound for u in range(k) if Q>>u&1),("EB",rows,Q,sub)
                    sub=(sub-1)&Pm
        # (1) dummies on C
        if m<=k and all(comps_count(adj,full&~S)<=pc(S)+1 for S in range(1,full)):
            c=k-m; nx=k+1                       # X-side: I (0..m-1), dummies (m..k); Y-side: K (0..k-1), z (k)
            N=2*(k+1); b=[0]*N                  # vertices: X 0..k, Y k+1..2k+1
            def addb(x,y): b[x]|=1<<(k+1+y); b[k+1+y]|=1<<x
            for u in range(k):
                for x in range(m):
                    if rows[u]>>x&1: addb(x,u)
                for d in range(m,k+1): addb(d,u)
            for x in range(k+1): addb(x,k)
            L,sets=longest_cycles(b,N)
            t1+=1
            if L<N:
                t1nv+=1
                need=sum(1<<d for d in range(m,k+1))|(1<<(k+1+k))
                assert all(sm&need==need for sm in sets),("dummies lemma",rows,L)
print("EB: class members %d, (Q,P) pairs %d: holds.   Dummies-on-C: split graphs with the count condition %d, of which B_d non-Hamiltonian %d: every longest cycle contains z and all dummies."%(t2,t2c,t1,t1nv))
