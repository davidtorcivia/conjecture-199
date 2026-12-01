import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
kappa=int(sys.argv[1]); m=int(sys.argv[2]); extra=int(sys.argv[3]) if len(sys.argv)>3 else 2
maxit=int(sys.argv[4]) if len(sys.argv)>4 else 10**9
nI=m+extra; n=m+nI           # X = 0..m-1, I = m..n-1 (independent, |I| = |X|+extra => no Hamiltonian path)
var={}; cnt=0
def V(a,b):
    global cnt
    if a>b: a,b=b,a
    if a>=m and b>=m: return None
    if (a,b) not in var: cnt+=1; var[(a,b)]=cnt
    return var[(a,b)]
for a in range(n):
    for b in range(a+1,n): V(a,b)
top=cnt
s=Cadical153()
for u in range(m,n):                     # every vertex of I has degree >= kappa
    lits=[V(v,u) for v in range(m)]
    c=CardEnc.atleast(lits=lits,bound=kappa,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
    for cl in c.clauses: s.add_clause(cl)
for v in range(m):                       # no star K_{1,kappa+2} centred in X with leaves in I
    lits=[V(v,u) for u in range(m,n)]
    c=CardEnc.atmost(lits=lits,bound=kappa+1,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
    for cl in c.clauses: s.add_clause(cl)
def conn(adj,mask):
    if mask==0: return False
    start=mask&-mask; seen=start; fr=start
    while fr:
        v=(fr&-fr).bit_length()-1; fr&=fr-1
        nb=adj[v]&mask&~seen; seen|=nb; fr|=nb
    return seen==mask
def comp(adj,mask,v):
    seen=1<<v; fr=seen
    while fr:
        x=(fr&-fr).bit_length()-1; fr&=fr-1
        nb=adj[x]&mask&~seen; seen|=nb; fr|=nb
    return seen
full=(1<<n)-1
def find_tree(adj,target):
    # greedy growth from every start and several orders, then exhaustive fallback
    for start in range(n):
        for shift in range(n):
            T=1<<start; grown=True
            while grown:
                grown=False
                for i in range(n):
                    v=(i+shift)%n
                    if not T>>v&1 and bin(adj[v]&T).count("1")==1:
                        T|=1<<v; grown=True
                        if bin(T).count("1")>=target: return T
    for size in (target,):
        for combo in itertools.combinations(range(n),size):
            M=0
            for v in combo: M|=1<<v
            e=sum(bin(adj[v]&M).count("1") for v in combo)
            if e==2*(size-1) and conn(adj,M): return M
    return None
it=0; t0=time.time()
while it<maxit:
    it+=1
    if not s.solve(): print("UNSAT after",it,"iterations: no counterexample with kappa=%d |X|=%d |I|=%d"%(kappa,m,nI),"time %.0fs"%(time.time()-t0)); break
    model=set(l for l in s.get_model() if l>0)
    adj=[0]*n
    for (a,b),x in var.items():
        if x in model: adj[a]|=1<<b; adj[b]|=1<<a
    # connectivity: look for a separator of size < kappa
    bad=None
    for r in range(0,kappa):
        for S in itertools.combinations(range(n),r):
            Sm=0
            for v in S: Sm|=1<<v
            rest=full&~Sm
            if not conn(adj,rest): bad=(Sm,rest); break
        if bad: break
    if bad:
        Sm,rest=bad; A=comp(adj,rest,(rest&-rest).bit_length()-1); B=rest&~A
        cl=[V(a,b) for a in range(n) if A>>a&1 for b in range(n) if B>>b&1 and V(a,b)]
        s.add_clause(cl); continue
    T=find_tree(adj,kappa+3)
    if T is None:
        print("COUNTEREXAMPLE kappa=%d n=%d"%(kappa,n)); print("adj",adj); break
    vs=[v for v in range(n) if T>>v&1]
    cl=[]
    for a,b in itertools.combinations(vs,2):
        x=V(a,b)
        if x is None: continue
        cl.append(-x if adj[a]>>b&1 else x)
    s.add_clause(cl)
    if it%2000==0: print("it",it,"time %.0fs"%(time.time()-t0),flush=True)
else:
    print("stopped at iteration cap",maxit)
