# Exploratory (floating point): which profiles survive hist4c and then hist4j (= hist4h + dummy-closure, all tau) for a given kappa.
import sys, histlp, hist4c, hist4j
kap=int(sys.argv[1]); tot=0
for k in range(2*kap+1,4*kap-4):
    for m in range(kap+1,k):
        if 2*k>3*m-3 or m>2*kap: continue
        if not any(histlp.run(kap,k,m,r) for r in range(kap,m)): continue
        e=k-m+1
        for q in range(2,m):
            for t in range(1,m):
                if not hist4c.feasible(kap,k,m,q,t): continue
                rho=m-1-q-t; nr=m-q-t; alive=[]
                for h in range(1,min(t,nr)+1):
                    for l in range(1,e+1):
                        if l>rho: continue
                        taus=[tau for tau in range(kap,m-1) if hist4j.feasible_hl(kap,k,m,q,t,h,l,0,tau)]
                        if taus: alive.append((h,l,taus))
                if alive: tot+=1; print("ALIVE kappa=%d k=%d m=%d q=%d t=%d: %s"%(kap,k,m,q,t,alive),flush=True)
    print("done k=%d"%k,flush=True)
print("kappa=%d: profiles alive after hist4j: %d"%(kap,tot),flush=True)
