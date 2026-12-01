import sys, re, ast, hist4k
kap=int(sys.argv[1]); logf=sys.argv[2]; tot=0
for line in open(logf):
    if not line.startswith('ALIVE'): continue
    k,m,q,t=[int(v) for v in re.findall(r'k=(\d+) m=(\d+) q=(\d+) t=(\d+)',line)[0]]
    subs=ast.literal_eval(line.split(': ',1)[1]); alive=[]
    for (h,l,taus) in subs:
        for tau in taus:
            idx=hist4k.feasible_hl(kap,k,m,q,t,h,l,0,tau,'count')
            ok=[i for i in idx if hist4k.feasible_hl(kap,k,m,q,t,h,l,0,tau,i)]
            if ok: alive.append((h,l,tau,len(ok),len(idx)))
    tot+=bool(alive)
    print("kappa=%d k=%d m=%d q=%d t=%d:"%(kap,k,m,q,t),"ALIVE (h,l,tau,#x* types feasible,#types)" if alive else "dead",alive,flush=True)
print("profiles alive after refined closure:",tot)
