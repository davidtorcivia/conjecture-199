import sys
import exactcert as X
kap=int(sys.argv[1]) if len(sys.argv)>1 else 8
import histlp, hist4c, hist4z, hist4g, hist4h
def reset():
    for key in X.STATS: X.STATS[key]=0 if key!='worst' else None
histlp.linprog=X.exact_linprog; reset(); al=[]
for k in range(2*kap+1,4*kap-4):
    for m in range(kap+1,k):
        if 2*k>3*m-3: continue
        for r in range(kap,m):
            if histlp.run(kap,k,m,r): al.append((k,m))
pairs=sorted(set(al))
print("kappa=%d histlp triangle: certified %d, LP-feasible triples %d in %d pairs %s, failed %d"%(kap,X.STATS['certified'],X.STATS['feasible'],len(pairs),pairs,X.STATS['failed']),flush=True)
reset(); bad=X.run('hist4c',kap,pairs)
print("hist4c: certified %d, LP-feasible %d %s, failed %d"%(X.STATS['certified'],X.STATS['feasible'],bad,X.STATS['failed']),flush=True)
reset(); bad2=X.run('hist4z',kap,pairs)
print("hist4z: certified %d, LP-feasible %d %s, failed %d"%(X.STATS['certified'],X.STATS['feasible'],bad2,X.STATS['failed']),flush=True)
def sub(mod,profiles):
    mod.linprog=X.exact_linprog; reset(); alive=[]
    for (k,m,q,t) in profiles:
        e=k-m+1; rho=m-1-q-t; nr=m-q-t
        for h in range(1,min(t,nr)+1):
            for l in range(1,e+1):
                if l>rho: continue
                if mod.feasible_hl(kap,k,m,q,t,h,l,0): alive.append((k,m,q,t)); 
    return sorted(set(alive))
alive=sub(hist4g,bad)
print("hist4g (mirror structure, zr=0, two columns missing K_alt) on those: certified %d, LP-feasible sub-cases %d, profiles alive %s, failed %d"%(X.STATS['certified'],X.STATS['feasible'],alive,X.STATS['failed']),flush=True)
alive2=sub(hist4h,alive)
print("hist4h (per-vertex N2 labels) on those: certified %d, LP-feasible sub-cases %d, profiles alive %s, failed %d"%(X.STATS['certified'],X.STATS['feasible'],alive2,X.STATS['failed']),flush=True)
