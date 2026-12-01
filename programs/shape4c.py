# Shape of the survivor set of the 4-block LP (hist4c, floating point only -- exploratory, no certificates):
# for a given kappa, list the pairs (a, b) = (k - 2 kappa, 2 kappa - m) having at least one LP-feasible profile (q, t).
import sys, histlp, hist4c
kap=int(sys.argv[1]); out={}
for k in range(2*kap+1,4*kap-4):
    for m in range(kap+1,k):
        if 2*k>3*m-3: continue
        if not any(histlp.run(kap,k,m,r) for r in range(kap,m)): continue
        alive=[(q,t) for q in range(2,m) for t in range(1,m) if hist4c.feasible(kap,k,m,q,t)]
        print("kappa=%d a=%d b=%d (k=%d m=%d): %d feasible profiles %s"%(kap,k-2*kap,2*kap-m,k,m,len(alive),alive[:6]),flush=True)
