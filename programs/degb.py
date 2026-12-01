# Independent test of "d(x0) <= 4": look for a NON-Hamiltonian graph with tree <= 5 in which
# vertices 0..n-2 form a cycle and vertex n-1 has at least D neighbours on it.
import sys, itertools, time, subprocess, os
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
n=int(sys.argv[1]); D=int(sys.argv[2]); TREE=int(sys.argv[3]) if len(sys.argv)>3 else 6
e={}; cnt=0
for a in range(n):
    for b in range(a+1,n): cnt+=1; e[(a,b)]=cnt
def E(a,b): return e[(min(a,b),max(a,b))]
s=Cadical153(); x=n-1; m=n-1
for i in range(m): s.add_clause([E(i,(i+1)%m)])
c=CardEnc.atleast(lits=[E(i,x) for i in range(m)],bound=D,top_id=cnt,encoding=EncType.seqcounter)
for cl in c.clauses: s.add_clause(cl)
# symmetry: x adjacent to vertex 0
s.add_clause([E(0,x)])
CHK=os.path.join(os.path.dirname(os.path.abspath(__file__)),"checker2")
it=0; t0=time.time()
while True:
    if not s.solve(): print("UNSAT n=%d D=%d after %d iterations, %.0fs"%(n,D,it,time.time()-t0)); break
    it+=1; model=set(l for l in s.get_model() if l>0)
    adj=[0]*n
    for (a,b),v in e.items():
        if v in model: adj[a]|=1<<b; adj[b]|=1<<a
    out=subprocess.run([CHK,"0",str(TREE),"0","0","notough"],input=("%d\n"%n)+" ".join(str(a) for a in adj)+"\n",capture_output=True,text=True).stdout.strip().split("\n")
    added=0
    for line in out:
        if not line: continue
        tag=line[0]; body=line[1:]
        if tag=="T":
            vs=[int(v) for v in body.split()]
            s.add_clause([(-E(a,b) if adj[a]>>b&1 else E(a,b)) for a,b in itertools.combinations(vs,2)]); added+=1
        elif tag=="H":
            p=[int(v) for v in body.split()]
            s.add_clause([-E(p[k],p[(k+1)%n]) for k in range(n)]); added+=1
    if added==0:
        print("FOUND n=%d D=%d it=%d"%(n,D,it))
        for v in range(n): print(v,[w for w in range(n) if adj[v]>>w&1])
        break
