# Map of the "collapse" regime on real graphs: for (kappa, k, m) with m <= k <= 2m-3, try to realise a split graph with
# every row <= M = m-1-kappa, pairwise row difference <= kappa, columns >= kappa (so the hypothesis holds and no closure edge can be
# added before... ) ; for each realisation compute the closure gap of B_d (None = complete; <= 0 = Ferrara-Jacobson-Powell applies;
# >= 1 = strictly below the threshold) and test traceability (heuristic).
import sys, random, itertools, time
import numpy as np
from realise_sa import anneal
from realise import closure_and_ham
from closure_gap import gap
kap=int(sys.argv[1]); runs=int(sys.argv[2]) if len(sys.argv)>2 else 3; steps=int(sys.argv[3]) if len(sys.argv)>3 else 150000
rng=random.Random(kap); random.seed(kap)
for m in range(kap+3,2*kap+3):
    line=[]
    for k in range(m,2*m-2):
        res=[]
        for r in range(runs):
            A=anneal(kap,k,m,rng,steps=steps)
            if A is None: continue
            rows=[set(int(x) for x in np.nonzero(A[u])[0]) for u in range(k)]
            masks=[sum(1<<x for x in r_) for r_ in rows]
            g=gap(k,m,masks); comp,sl,found=closure_and_ham(kap,k,m,rows,tries=2000)
            res.append((g,found))
            if not found: print("   NO PATH FOUND: kappa=%d k=%d m=%d gap=%s rows=%s"%(kap,k,m,g,[sorted(r_) for r_ in rows]),flush=True)
        if not res: line.append("%d:-"%k)
        else:
            gs=[g for g,_ in res]
            line.append("%d:%s%s"%(k,"/".join("c" if g is None else str(g) for g in gs),"" if all(f for _,f in res) else "!"))
    print("kappa=%d m=%d (M=%d)  k:gap per realisation ('-' none found, c = closure complete, '!' = no path found): %s"%(kap,m,m-1-kap," ".join(line)),flush=True)
