import sys, mstar
for kap in [int(x) for x in sys.argv[1:]]:
    alive=[]
    for p in range(2,kap-2):
        for Dl in range(p,kap-2):
            for r in range(kap+Dl,2*kap-1):
                for q in range(0,2*kap-1-r):
                    if q+Dl>kap-2: continue
                    if r+q+p<2*kap+1: continue           # |S| <= 2 kappa is handled by the degree-sequence argument
                    if mstar.feas(kap,r,q,p,Dl)[0]: alive.append((r,q,p,Dl))
    print(kap,"tuples with |S| >= 2kappa+1 that are LP-feasible:",len(alive),alive[:14],flush=True)
