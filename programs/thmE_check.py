# Brute-force check of Theorem E' on random split graphs (m <= k):
# if the K-I edges ux with d_I(u) + d_K(x) >= m+1 contain a matching saturating I, then G is traceable.
# Also Theorem E: a saturating matching (any edges) whose mutually non-adjacent pairs all have weight sum >= 2m+1 => traceable.
import random, itertools
exec(open('thmD_check.py').read().split("random.seed")[0])
def sat_matching(m,nb):            # nb[x] = bitmask of allowed rows; Kuhn
    match={}
    def aug(x,seen):
        r=nb[x]
        while r:
            u=(r&-r).bit_length()-1; r&=r-1
            if u in seen: continue
            seen.add(u)
            if u not in match or aug(match[u],seen): match[u]=x; return True
        return False
    return all(aug(x,set()) for x in range(m))
random.seed(11); tot=0; hypE1=0; viol=0; hypE=0; violE=0
for trial in range(5000):
    k=random.randint(3,7); m=random.randint(2,k); p=random.choice([0.3,0.45,0.6])
    rows=[sum(1<<x for x in range(m) if random.random()<p) for u in range(k)]
    col=[sum(rows[u]>>x&1 for u in range(k)) for x in range(m)]
    if min(col)==0: continue
    tot+=1; w=[bin(r).count("1") for r in rows]; tr=None
    strong=[sum(1<<u for u in range(k) if rows[u]>>x&1 and w[u]+col[x]>=m+1) for x in range(m)]
    if sat_matching(m,strong):
        hypE1+=1; tr=traceable(k,m,rows)
        if not tr: viol+=1; print("VIOLATION E'",k,m,rows)
    # Theorem E: search all saturating matchings (small m)
    if m<=5:
        good=False
        for mu in itertools.permutations(range(k),m):
            if any(not rows[mu[x]]>>x&1 for x in range(m)): continue
            if all((rows[mu[x]]>>y&1) or (rows[mu[y]]>>x&1) or w[mu[x]]+w[mu[y]]+col[x]+col[y]>=2*m+1 for x in range(m) for y in range(x+1,m)): good=True; break
        if good:
            hypE+=1
            if tr is None: tr=traceable(k,m,rows)
            if not tr: violE+=1; print("VIOLATION E",k,m,rows)
print("graphs",tot,"| E' hypothesis holds",hypE1,"violations",viol,"| E hypothesis holds",hypE,"violations",violE)
