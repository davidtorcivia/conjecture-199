import sys, mstar, mstar3
for kap in [int(x) for x in sys.argv[1:]]:
    basic=[]; left=[]
    for p in range(2,kap-2):
        for Dl in range(p,kap-2):
            for r in range(kap+Dl,2*kap-1):
                for q in range(0,2*kap-1-r):
                    if q+Dl>kap-2 or r+q+p<2*kap+1: continue
                    if not mstar.feas(kap,r,q,p,Dl)[0]: continue
                    basic.append((r,q,p,Dl))
                    if mstar3.alive(kap,r,q,p,Dl) is not None: left.append((r,q,p,Dl))
    print("kappa=%d: |S|>=2kappa+1 tuples surviving basic LP: %d; surviving sharper LP: %d %s"%(kap,len(basic),len(left),left[:10]),flush=True)
