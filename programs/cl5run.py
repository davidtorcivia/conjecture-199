# For one cell (kappa, k, m): every mode (tau, r, ht, hm) of the structure-free programme:  LP feasible?  integer feasible?
# integer feasible with the D+ witness?   D+ (Ferrara-Jacobson-Powell): a non-traceable graph has, in the closure, a non-adjacent pair
# (u, x) with  w(u) + d(x) <= m - 2.  If r < tau the pair (u*, x*) is such a witness and D+ adds nothing.  If r = tau we require, for some
# block i and some degree d:  a column of degree d that is not full on block i, and block i has a row of weight <= m-2-d, i.e.
# total weight of block i <= (sz_i - 1) cap_i + (m-2-d).   (A relaxation of the witness, so exclusion is sound.)
import sys, numpy as np, time
from scipy.optimize import LinearConstraint
from cl5 import build, lp, ip
kap,k,m=map(int,sys.argv[1:4]); t0=time.time()
nlp=0; nip=0; nd=0; alive=[]; tlim=0
for tau in range(kap,m-1):
    for r in range(kap,tau+1):
        for ht in range(0,r+1):
            for hm in range(0,r-ht+1):
                s=build(kap,k,m,tau,r,ht,hm)
                if s is None or not lp(s): continue
                nlp+=1
                st,x=ip(s,tl=60)
                if st==2: continue
                if st!=0: tlim+=1
                nip+=1
                if r<tau: nd+=1; alive.append((tau-kap,r-kap,ht,hm,"r<tau")); continue
                cols,A,B,Ae,be,names=s
                M=min(m-1-tau,kap+1); W=min(M+r-kap,kap+1); sz=[ht,hm,r-ht-hm,k-r]; cap=[kap+1,W,M,M]
                ok=False
                for i in range(4):
                    if sz[i]==0: continue
                    for d in sorted(set(sum(t) for cl,t in cols)):
                        if m-2-d<0: continue
                        sel=np.array([1.0 if (sum(t)==d and t[i]<sz[i]) else 0.0 for cl,t in cols])
                        if sel.sum()==0: continue
                        wrow=np.array([float(t[i]) for cl,t in cols])
                        extra=LinearConstraint(np.vstack([sel,wrow]),[1,-np.inf],[np.inf,(sz[i]-1)*cap[i]+min(cap[i],m-2-d)])
                        st2,x2=ip(s,extra=extra,tl=60)
                        if st2!=2:
                            ok=True
                            if st2!=0: tlim+=1
                            break
                    if ok: break
                if ok: nd+=1; alive.append((tau-kap,r-kap,ht,hm,"r=tau"))
print("kappa=%d (k,m)=(%d,%d): modes LP-feasible %d; integer-feasible %d; integer-feasible with D+ %d; time-limit hits %d; alive modes (tau-kappa, r-kappa, ht, hm): %s  (%.0fs)"%(kap,k,m,nlp,nip,nd,tlim,alive[:12],time.time()-t0),flush=True)
