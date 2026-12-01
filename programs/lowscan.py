# First-principles question: can a minimum critical cutset contain ANY low vertex (one meeting <= kappa-1 components)?
# Scan every admissible tuple (r, q, p, Delta) with p >= 1 -- no restriction on |S| -- with the basic and the sharper LP (floating point).
import sys, mstar, mstar3
for kap in [int(x) for x in sys.argv[1:]]:
    ntup=0; basic=[]; left=[]
    dmax = kap-3 if kap>=5 else kap-2
    for p in range(1,dmax+1):
        for Dl in range(p,dmax+1):
            if kap+1-(Dl-(p-1)+1) < 3 and p==1: continue           # a single low vertex needs degree >= 3
            for r in range(kap+Dl,2*kap-1):
                for q in range(0,2*kap-1-r):
                    if q+Dl>kap-2: continue
                    ntup+=1
                    if not mstar.feas(kap,r,q,p,Dl)[0]: continue
                    basic.append((r,q,p,Dl))
                    if p==1:
                        # theta ranges over 2..p in mstar3.alive; for p = 1 use the single class L (theta = 2 means H is empty)
                        ok=any(mstar3.feas(kap,r,q,p,Dl,2,0,rL) for rL in range(0,r+1))
                        if ok: left.append((r,q,p,Dl))
                    elif mstar3.alive(kap,r,q,p,Dl) is not None: left.append((r,q,p,Dl))
    print("kappa=%d: tuples with p>=1: %d; basic-LP feasible: %d; sharper-LP feasible: %d %s"%(kap,ntup,len(basic),len(left),left[:12]),flush=True)
