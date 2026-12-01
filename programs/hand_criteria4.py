# Hand criteria, version 4 (pure integer/rational arithmetic).  Changes from version 3 (after review):
#   - L3 holds for every q (the "sliver" was an artefact: in the sub-case with a negative coefficient use |B_z| >= iota);
#   - H3 is sharpened: the low vertices with sigma >= 4 share the budget sum (sigma_z - 2) <= Delta - p, so we maximise
#     sum V(sigma_z) (kappa+2-sigma_z) over all multisets of such sigma (knapsack), V(sigma) = bound of L4 for the gap of sigma.
import sys
from fractions import Fraction as Fr
def survivors(kap,detail=False):
    out=[]; D1 = kap if kap%2==0 else kap-1; iota=kap+1-D1//2
    for p in range(3,kap-2):
        for Dl in range(p,kap-2):
            B=Dl-p                                              # budget for sigma-2 beyond the minimum
            for r in range(kap+Dl,2*kap-1):
                K=kap*kap-kap-1-Dl+r-(r-1)*iota
                best=None
                for q in range(0,2*kap-1-r):
                    if q+Dl>kap-2: continue
                    s=r+q+p; jp=s-2*kap-1
                    if jp<0: continue
                    w=r+q
                    g_=kap*w*w-(2*kap*kap-3*kap-2*Dl)*w-2*r*kap+2*(kap-p+3+jp)*(p*kap-Dl)
                    if g_>0: continue                               # H1'
                    gamma=B//2; Om=kap*(2+jp)+Dl+p+q
                    if gamma*(kap-2)<Om: continue                   # H2
                    if best is None:
                        # value of one low vertex with a given sigma >= 4
                        val={}
                        for sig in range(4,B+3):
                            d=kap+1-sig
                            if d<3: break
                            g=(sig-2)//2 if kap%2==0 else (sig-3)//2
                            om=D1//2-g
                            if om<1: V=Fr(r-2)
                            else: V=(r-kap)+(Fr(K,om) if K>=0 else Fr(K,D1//2))
                            V=max(Fr(0),min(V,Fr(r-2)))
                            val[sig]=V*(kap+2-sig)
                        # knapsack: best[b] = max total value with total cost (sigma-2) <= b
                        best=[Fr(0)]*(B+1)
                        for b in range(1,B+1):
                            best[b]=best[b-1]
                            for sig,vv in val.items():
                                c=sig-2
                                if c<=b and best[b-c]+vv>best[b]: best[b]=best[b-c]+vv
                    if best[B]<r*Om: continue                       # H3 (sharpened)
                    out.append((r,q,p,Dl))
    return out
if __name__=="__main__":
    for kap in [int(x) for x in sys.argv[1:]]:
        sv=survivors(kap)
        print("kappa=%d: not excluded: %d %s"%(kap,len(sv),sv[:6]),flush=True)
