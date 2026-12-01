# Brute-force check of Neon's Lemma W-Sat2 for s = 3, 4 with a single vertex z attached to c_j.
import itertools
def has_tree6(n,adj):
    for combo in itertools.combinations(range(n),6):
        e=0
        for a,b in itertools.combinations(combo,2):
            if adj[a]>>b&1: e+=1
        if e!=5: continue
        seen={combo[0]}; fr=[combo[0]]
        while fr:
            v=fr.pop()
            for w in combo:
                if w not in seen and adj[v]>>w&1: seen.add(w); fr.append(w)
        if len(seen)==6: return True
    return False
for s in (3,4):
    # vertices: p=0, q=1, K=2..s+1, r1=s+2, r2=s+3, c_i=s+4..2s+3, z=2s+4
    p,q=0,1; K=list(range(2,2+s)); r1,r2=s+2,s+3; C=list(range(s+4,2*s+4)); z=2*s+4; n=z+1
    tested=0; surv_case=[]; other=0
    for choice in itertools.product((q,r1,r2),repeat=s):
        base=[(p,q)]+[(p,k) for k in K]+list(itertools.combinations(K,2))+[(q,r1),(q,r2)]+[(K[i],C[i]) for i in range(s)]+[(K[i],choice[i]) for i in range(s)]
        for j in range(s):
            free=[q,r1,r2]+[C[i] for i in range(s) if i!=j]
            for mask in range(1<<len(free)):
                zn=[free[i] for i in range(len(free)) if mask>>i&1]+[C[j]]
                if sum(1 for v in zn if v in (r1,r2) or v in C)>3: continue      # d_I(z) <= 3
                E=base+[(z,v) for v in zn]
                adj=[0]*n
                for a,b in E: adj[a]|=1<<b; adj[b]|=1<<a
                tested+=1
                if has_tree6(n,adj): continue
                case1=(choice[j]!=q); case2=all(c==q for c in choice)
                if case1 or case2: surv_case.append((choice,j,zn))
                else: other+=1
    print("s=%d: configurations tested %d; survivors in the cases the proof uses: %d; survivors elsewhere (allowed): %d"%(s,tested,len(surv_case),other))
    for x in surv_case[:5]: print("   ",x)
