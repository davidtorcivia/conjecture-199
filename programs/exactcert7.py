import sys
import exactcert as X
kap=7; pairs=[(15,11),(15,12),(15,13),(15,14),(16,12),(16,13),(16,14),(17,13),(17,14),(18,13),(18,14),(19,14)]
def reset():
    for key in X.STATS: X.STATS[key]=0 if key!='worst' else None
reset(); bad=X.run('hist4c',kap,pairs)
print("hist4c: certified %d, LP-feasible %d %s, failed %d"%(X.STATS['certified'],X.STATS['feasible'],bad,X.STATS['failed']),flush=True)
reset(); bad2=X.run('hist4z',kap,pairs)
print("hist4z: certified %d, LP-feasible %d %s, failed %d"%(X.STATS['certified'],X.STATS['feasible'],bad2,X.STATS['failed']),flush=True)
import hist4f; hist4f.linprog=X.exact_linprog; reset(); alive=[]
for (k,m,q,t) in bad:
    e=k-m+1; rho=m-1-q-t; nr=m-q-t
    for h in range(1,min(t,nr)+1):
        for l in range(1,e+1):
            for zr in (0,1):
                if l-zr<0 or l-zr>rho: continue
                if hist4f.feasible_hl(kap,k,m,q,t,h,l,zr): alive.append((k,m,q,t,h,l,zr))
print("hist4f on the hist4c survivors: certified %d, LP-feasible %d %s, failed %d"%(X.STATS['certified'],X.STATS['feasible'],alive,X.STATS['failed']),flush=True)
import histlp; histlp.linprog=X.exact_linprog; reset(); al=[]
for k in range(2*kap+1,4*kap-4):
    for m in range(kap+1,k):
        if 2*k>3*m-3: continue
        for r in range(kap,m):
            if histlp.run(kap,k,m,r): al.append((k,m))
print("histlp triangle kappa=7: certified %d, LP-feasible triples %d in pairs %s, failed %d"%(X.STATS['certified'],X.STATS['feasible'],sorted(set(al)),X.STATS['failed']),flush=True)
