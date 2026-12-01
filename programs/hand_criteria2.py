# Hand criteria, version 2 (pure integer arithmetic).  A tuple (r,q,p,Delta) with |S| = 2kappa+1+j' is excluded if
#   H1': g = kappa w^2 - (2kappa^2-3kappa-2Delta) w - 2 r kappa + 2 (kappa-p+3+j')(p kappa - Delta) > 0     (Plotkin on W + cap p-3-j' from (*))
#   H2 : every low vertex with sigma <= 3 touches every saturated vertex, and the remaining low vertices (at most gamma = floor((Delta-p)/2),
#        each of weight <= kappa-2) are too light for (*):  gamma (kappa-2) < kappa (2+j') + Delta + p + q.
#        The first statement is proved when  q <= Delta-p+2  (non-toucher lemma + excess budget, saturated rows only), and for every q
#        outside the "sliver"  q >= (kappa-3)(kappa-p)/kappa - 1/2  (same argument including the degree-kappa rows).
import sys
from fractions import Fraction as Fr
def survivors(kap):
    out=[]
    for p in range(3,kap-2):
        for Dl in range(p,kap-2):
            for r in range(kap+Dl,2*kap-1):
                for q in range(0,2*kap-1-r):
                    if q+Dl>kap-2: continue
                    s=r+q+p; jp=s-2*kap-1
                    if jp<0: continue
                    w=r+q
                    g=kap*w*w-(2*kap*kap-3*kap-2*Dl)*w-2*r*kap+2*(kap-p+3+jp)*(p*kap-Dl)
                    if g>0: continue
                    gamma=(Dl-p)//2
                    sliver = Fr(q) >= Fr((kap-3)*(kap-p),kap)-Fr(1,2)
                    if (q<=Dl-p+2 or not sliver) and gamma*(kap-2)<kap*(2+jp)+Dl+p+q: continue
                    out.append((r,q,p,Dl))
    return out
for kap in [int(x) for x in sys.argv[1:]]:
    sv=survivors(kap)
    print("kappa=%d: not excluded: %d %s"%(kap,len(sv),sv[:8]),flush=True)
