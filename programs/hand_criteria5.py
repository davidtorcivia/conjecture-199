# Hand criteria, version 5 (integer arithmetic).  New: a sharper bound on the number v of saturated non-touchers of a low vertex z.
# For a low z with v >= 1 non-touchers, n = r - v touchers, let G := sum over touchers u of (D1/2 - |C(u) & M_z|)  (0 <= G <= n g_z).
#   (a') non-toucher lemma:  (sigma_z + j') (kappa + 2 - p - q - v) <= G
#   (b') counting on B := union of the outside parts of the touchers (|B| <= kappa+1+G, sum of touchers there X = n iota + G, every
#        toucher/non-toucher pair shares >= iota components, all in B, and a component holds at most kappa + e_C saturated vertices):
#        n v iota <= kappa X + n E - X^2/(kappa+1+G),   E = r - kappa - Delta
#   (L4) v m0 <= (kappa-1)(kappa+1-m0) + E - (r-1)(iota-m0) for the actual m0 of any toucher (used as before)
# Vmax(sigma) := largest v >= 1 compatible with (a'), (b'), L4 for some G; 0 if none.  Low vertices with sigma <= 3: v = 0 by L3.
# H3: max over multisets of sigma >= 4 with sum (sigma-2) <= Delta-p of  sum Vmax(sigma)(kappa+2-sigma)  must be >= r Omega.
import sys
from fractions import Fraction as Fr
def survivors(kap):
    out=[]; D1 = kap if kap%2==0 else kap-1; iota=kap+1-D1//2
    for p in range(3,kap-2):
        for Dl in range(p,kap-2):
            B=Dl-p
            for r in range(kap+Dl,2*kap-1):
                E=r-kap-Dl; K=kap*kap-kap-1-Dl+r-(r-1)*iota
                for q in range(0,2*kap-1-r):
                    if q+Dl>kap-2: continue
                    s=r+q+p; jp=s-2*kap-1
                    if jp<0: continue
                    w=r+q
                    g_=kap*w*w-(2*kap*kap-3*kap-2*Dl)*w-2*r*kap+2*(kap-p+3+jp)*(p*kap-Dl)
                    if g_>0: continue                               # H1'
                    gamma=B//2; Om=kap*(2+jp)+Dl+p+q
                    if gamma*(kap-2)<Om: continue                   # H2
                    val={}
                    for sig in range(4,B+3):
                        d=kap+1-sig
                        if d<3: break
                        g=(sig-2)//2 if kap%2==0 else (sig-3)//2
                        om=D1//2-g
                        if om<1: L4=r-2
                        else:
                            L4f=(r-kap)+(Fr(K,om) if K>=0 else Fr(K,D1//2)); L4=int(min(L4f,Fr(r-2))//1)
                        vmax=0
                        for v in range(min(L4,r-2),0,-1):
                            n=r-v; Gmin=max(0,(sig+jp)*(kap+2-p-q-v)); ok=False
                            for G in range(Gmin,n*g+1):
                                X=n*iota+G
                                if n*v*iota*(kap+1+G) <= (kap*X+n*E)*(kap+1+G)-X*X: ok=True; break
                            if ok: vmax=v; break
                        val[sig]=vmax*(kap+2-sig)
                    best=[0]*(B+1)
                    for b in range(1,B+1):
                        best[b]=best[b-1]
                        for sig,vv in val.items():
                            c=sig-2
                            if c<=b and best[b-c]+vv>best[b]: best[b]=best[b-c]+vv
                    if best[B]<r*Om: continue                       # H3
                    out.append((r,q,p,Dl))
    return out
if __name__=="__main__":
    for kap in [int(x) for x in sys.argv[1:]]:
        sv=survivors(kap)
        print("kappa=%d: not excluded: %d %s"%(kap,len(sv),sv[:6]),flush=True)
