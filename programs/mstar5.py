# Combined exclusion test for a tuple (r, q, p, Delta) with |S| = r+q+p >= 2kappa+1 (floating point exploration):
#   1. basic LP (mstar.py) infeasible                                           -> excluded
#   2. single-low LP (mstar4.py): for each admissible low degree d, N(d) = set of feasible numbers n of saturated touchers.
#      K1: N(d) subset of {r} for every d  => every low vertex touches every saturated vertex => by Lemma (*) |S| <= 2kappa-2  -> excluded
#      K2: each saturated vertex misses at least 3 low vertices (Corollary of (*): missing <= 2 gives |S| <= 2kappa), each low vertex is
#          missed by at most r - nmin saturated vertices, nmin = min over d of min N(d):  3 r > p (r - nmin)                    -> excluded
#   3. sharper LP (mstar3.py), some theta kills every class split                -> excluded
import sys, time, mstar, mstar3, mstar4
def test(kap,r,q,p,Dl):
    if not mstar.feas(kap,r,q,p,Dl)[0]: return 'basic'
    dmin=max(3,kap-Dl+p-1); nmin=None; allr=True
    for d in range(dmin,kap):
        N=[n for n in range(2,r+1) if mstar4.feas(kap,r,q,p,Dl,d,n)]
        if N:
            nmin=min(N) if nmin is None else min(nmin,min(N))
            if N!=[r]: allr=False
    if allr: return 'K1'
    if 3*r>p*(r-nmin): return 'K2'
    for theta in range(2,p+1):
        if not any(mstar3.feas(kap,r,q,p,Dl,theta,rH,rL) for rH in range(0,r+1) for rL in range(0,r-rH+1)): return 'theta=%d'%theta
    return None
if __name__=="__main__":
    kap=int(sys.argv[1]); t0=time.time(); how={}; left=[]; npre=0
    for p in range(2,kap-2):
        for Dl in range(p,kap-2):
            for r in range(kap+Dl,2*kap-1):
                for q in range(0,2*kap-1-r):
                    if q+Dl>kap-2 or r+q+p<2*kap+1: continue
                    w=r+q
                    if kap*w*w-(2*kap*kap-kap-2*Dl)*w+2*(kap-p)*(p*kap-Dl)>0: continue     # implied by the basic LP
                    npre+=1; res=test(kap,r,q,p,Dl)
                    if res is None: left.append((r,q,p,Dl)); print("  ALIVE",(r,q,p,Dl),flush=True)
                    else: how[res]=how.get(res,0)+1
        print("  p=%d done %.0fs %s alive %d"%(p,time.time()-t0,how,len(left)),flush=True)
    print("kappa=%d: tuples passing f<=0: %d; excluded by %s; ALIVE: %d %s"%(kap,npre,how,len(left),left),flush=True)
