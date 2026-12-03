import itertools as it, subprocess, json, ctypes as ct, functools, fractions, time
from search import lib, comps, bits, pop
P=it.combinations

def decode(s):
    n=ord(s[0])-63; seq=[(ord(c)-63)>>b&1 for c in s[1:] for b in range(5,-1,-1)]; a=[0]*n
    for (j,i),v in zip(((j,i) for j in range(1,n) for i in range(j)),seq):
        if v:a[i]|=1<<j;a[j]|=1<<i
    return a

def components(a,vs):
    remaining=set(vs); cs=[]
    while remaining:
        seen={remaining.pop()}; todo=list(seen)
        while todo:
            u=todo.pop()
            for v in list(remaining):
                if a[u]>>v&1: remaining.remove(v);seen.add(v);todo.append(v)
        cs.append(seen)
    return cs

def invariant(a):
    n=len(a); tree=0; alpha=0; kappa=n-1; tau=None
    for r in range(1,n+1):
        for vs in P(range(n),r):
            es=sum(bool(a[x]>>y&1) for x,y in P(vs,2)); cs=components(a,vs)
            if es==0:alpha=max(alpha,r)
            if es==r-1 and len(cs)==1:tree=max(tree,r)
            if len(cs)>1:
                kappa=min(kappa,n-r); ratio=fractions.Fraction(n-r,len(cs));tau=ratio if tau is None else min(tau,ratio)
    def path(cycle):
        @functools.lru_cache(None)
        def dfs(seqmask,last,start):
            if seqmask==(1<<n)-1:return not cycle or bool(a[last]>>start&1)
            return any(dfs(seqmask|1<<v,v,start) for v in range(n) if not seqmask>>v&1 and a[last]>>v&1)
        return any(dfs(1<<v,v,v) for v in ([0] if cycle else range(n)))
    return dict(n=n,kappa=kappa,tree=tree,alpha=alpha,toughness=str(tau),ham=path(True),traceable=path(False))

def canonical(a):
    n=len(a); independent=[]
    for r in range(n,0,-1):
        independent=next((list(vs) for vs in P(range(n),r) if not any(a[x]>>y&1 for x,y in P(vs,2))),None)
        if independent:break
    rest=[v for v in range(n) if v not in independent]
    rest.sort(key=lambda v:tuple(a[v]>>u&1 for u in independent)); order=independent+rest
    return [sum(1<<j for j,u in enumerate(order) if a[v]>>u&1) for v in order]

def crosscheck():
    total=0; counts={}; eligible=0; counterexamples=0; start=time.monotonic()
    for n in range(3,9):
        count=0
        output=subprocess.check_output(['geng','-q',str(n)],universal_newlines=True)
        for line in output.splitlines():
            a=decode(line); ca=(ct.c_uint32*32)(*a); buf=(ct.c_uint32*64)(); cy=(ct.c_int*(n*16))(); inv=invariant(a)
            assert bool(lib.ham_cycles(n,ca,cy,16))==inv['ham']
            assert bool(lib.trees6(n,ca,buf,40))==(inv['tree']>=6)
            assert bool(lib.small_cuts(n,ca,buf,40))==any(len(components(a,[v for v in range(n) if v not in cut]))>1 for r in range(3) for cut in P(range(n),r))
            for k in range(1,n+1):assert bool(lib.indep_sets(n,ca,k,buf,20))==(inv['alpha']>=k)
            # tough_viol intentionally excludes X=empty; compare exactly that domain.
            bad=any(len(components(a,[v for v in range(n) if not mask>>v&1]))>pop(mask) for mask in range(1,(1<<n)-1))
            assert bool(lib.tough_viol(n,ca,buf,20))==bad
            if inv['kappa']>=3 and inv['tree']<=5 and (inv['toughness']=='None' or fractions.Fraction(inv['toughness'])>=1):
                eligible+=1; counterexamples+=not inv['ham']
            count+=1
        counts[n]=count;total+=count
    print(json.dumps({'crosscheck_graphs':total,'orders':counts,'eligible':eligible,'nonham_eligible':counterexamples,'seconds':time.monotonic()-start}),flush=True)

if __name__=='__main__':
    crosscheck()
    a=[0]*10
    def edge(u,v):a[u]|=1<<v;a[v]|=1<<u
    for i in range(5):edge(i,(i+1)%5);edge(i,5+i);edge(5+i,5+(i+2)%5)
    examples={'petersen':a,'relaxed12':decode('K??HQ@Yqf~~~'),'k33':[sum(1<<u for u in range(6) if (u<3)!=(v<3)) for v in range(6)],'path6':[sum(1<<u for u in range(6) if abs(u-v)==1) for v in range(6)]}
    for name,a in examples.items():
        a=canonical(a);json.dump(a,open(name+'.json','w')); print(name,json.dumps(invariant(a)),flush=True)
