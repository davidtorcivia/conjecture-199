# Which parameter tuples with |S| >= 2 kappa + 1 are NOT excluded by the hand-proved criteria?  Pure integer arithmetic, no LP.
#   H1': Plotkin on W with every component carrying at most p-3-j' low vertices (consequence of Lemma (*)), j' = s - 2kappa - 1:
#        g = kappa w^2 - (2kappa^2 - 3kappa - 2Delta) w - 2 r kappa + 2 (kappa - p + 3 + j') (p kappa - Delta)  must be <= 0.
#   H2': if q <= Delta - p + 2 then every low vertex with sigma <= 3 touches every saturated vertex (non-toucher lemma + excess budget);
#        the low vertices with sigma >= 4 number at most gamma = floor((Delta-p)/2) and weigh at most gamma (kappa-2) in Lemma (*),
#        which is contradicted as soon as gamma (kappa - 2) < kappa (2 + j') + Delta + p + q.
import sys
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
                    if q<=Dl-p+2 and gamma*(kap-2)<kap*(2+jp)+Dl+p+q: continue
                    out.append((r,q,p,Dl))
    return out
for kap in [int(x) for x in sys.argv[1:]]:
    sv=survivors(kap)
    print("kappa=%d: tuples not excluded by hand criteria: %d %s"%(kap,len(sv),sv[:8]),flush=True)
