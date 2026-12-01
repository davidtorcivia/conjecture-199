# kappa = 9, last step: the five sub-cases left by hist4h, each with the dummy-closure constraint for every tau in [kappa, m-2]; exact certificates.
import exactcert as X, hist4j
hist4j.linprog=X.exact_linprog
kap=9; bad=[]
for (k,m,q,t,h,l) in [(19,16,2,7,1,1),(19,16,2,7,1,2),(19,17,4,8,1,1),(19,17,4,9,1,1),(20,17,4,8,1,1)]:
    for tau in range(kap,m-1):
        if hist4j.feasible_hl(kap,k,m,q,t,h,l,0,tau): bad.append((k,m,q,t,h,l,tau))
print("kappa=9 hist4j: certified %d, LP-feasible %d %s, failed %d, least negative certificate value %s"%(X.STATS['certified'],X.STATS['feasible'],bad,X.STATS['failed'],X.STATS['worst']))
