import sys, ast
import exactcert as X
import hist4g, hist4h
kap=int(sys.argv[1]); bad=ast.literal_eval(open('surv%d.txt'%kap).read())
def reset():
    for key in X.STATS: X.STATS[key]=0 if key!='worst' else None
def sub(mod,profiles):
    mod.linprog=X.exact_linprog; reset(); alive=[]
    for (k,m,q,t) in profiles:
        e=k-m+1; rho=m-1-q-t; nr=m-q-t
        for h in range(1,min(t,nr)+1):
            for l in range(1,e+1):
                if l>rho: continue
                if mod.feasible_hl(kap,k,m,q,t,h,l,0): alive.append((k,m,q,t))
    return sorted(set(alive))
alive=sub(hist4g,bad)
print("kappa=%d hist4g on %d profiles: certified %d, LP-feasible sub-cases %d, profiles alive %s, failed %d"%(kap,len(bad),X.STATS['certified'],X.STATS['feasible'],alive,X.STATS['failed']),flush=True)
alive2=sub(hist4h,alive)
print("kappa=%d hist4h on %d profiles: certified %d, LP-feasible sub-cases %d, profiles alive %s, failed %d"%(kap,len(alive),X.STATS['certified'],X.STATS['feasible'],alive2,X.STATS['failed']),flush=True)
