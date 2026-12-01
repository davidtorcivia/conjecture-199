# Hand criteria, version 3 = version 2 + H3 (counting non-touching pairs at the low vertices with sigma >= 4).
#   From (*): every saturated u must MISS low vertices of total weight sum (d_z+1) >= Omega := kappa(2+j') + Delta + p + q.
#   Low vertices with sigma <= 3 are touched by every saturated vertex (H2 conditions).  So sum over the others of v_z (d_z+1) >= r Omega.
#   For a low z with v_z >= 1 non-touchers and any toucher u0 with m0 = |C(u0) & M_z| (omega_z <= m0 <= D1/2), counting attachments on the
#   kappa+1-m0 components of u0 outside M_z:   v_z m0 <= (kappa-1)(kappa+1-m0) + (r-kappa-Delta) - (r-1)(iota-m0),  iota = kappa+1-D1/2.
#   Hence v_z <= (r-kappa) + K/m0 with K = kappa^2-kappa-1-Delta+r-(r-1) iota;  if K >= 0 use m0 >= omega_z = D1/2 - g_z, else m0 <= D1/2.
#   At most gamma = floor((Delta-p)/2) low vertices have sigma >= 4, each of weight <= kappa-2 and gap g_z <= floor((Delta-p)/2).
import sys
from fractions import Fraction as Fr
def survivors(kap):
    out=[]; D1 = kap if kap%2==0 else kap-1; iota=kap+1-D1//2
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
                    gamma=(Dl-p)//2; Om=kap*(2+jp)+Dl+p+q
                    sliver = Fr(q) >= Fr((kap-3)*(kap-p),kap)-Fr(1,2)
                    if not (q<=Dl-p+2 or not sliver): out.append((r,q,p,Dl,'sliver')); continue
                    if gamma*(kap-2)<Om: continue                                   # H2
                    K=kap*kap-kap-1-Dl+r-(r-1)*iota
                    gmax=min(gamma,D1//2-1)
                    V = (r-kap)+ (Fr(K,D1//2-gmax) if K>=0 else Fr(K,D1//2))
                    V = min(V,Fr(r-2))
                    if gamma*V*(kap-2) < r*Om: continue                               # H3
                    out.append((r,q,p,Dl,'gap'))
    return out
for kap in [int(x) for x in sys.argv[1:]]:
    sv=survivors(kap)
    print("kappa=%d: not excluded: %d %s"%(kap,len(sv),sv[:6]),flush=True)
