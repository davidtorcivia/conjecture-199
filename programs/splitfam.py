# Search for a NON-traceable split graph (K clique of size k, I independent of size m) with
#   d_K(x) >= kap,  d_I(u) <= kap+1+SL,  |N_I(u) xor N_I(v)| <= kap+SL   (i.e. tree <= kap+2+SL),
#   and sc <= 1 (for every proper nonempty S in K: #{x : N(x) in S} <= |S|; and m <= k+1).
# SL=0 is Conjecture 199 for split graphs; SL=1 is the "one unit of slack" statement.
import sys, itertools, subprocess, os, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
kap=int(sys.argv[1]); k=int(sys.argv[2]); m=int(sys.argv[3]); SL=int(os.environ.get('SL','1')); HX=int(os.environ.get('HX','0'))   # HX: require #{x: N(x) in S} <= |S| - HX for proper S
top=[0]; A={}
for u in range(k):
    for x in range(m): top[0]+=1; A[(u,x)]=top[0]
s=Cadical153()
def card(kind,lits,b):
    c=getattr(CardEnc,kind)(lits=lits,bound=b,top_id=top[0],encoding=EncType.seqcounter); top[0]=max(top[0],c.nv)
    for cl in c.clauses: s.add_clause(cl)
for x in range(m): card('atleast',[A[(u,x)] for u in range(k)],kap)
for u in range(k): card('atmost',[A[(u,x)] for x in range(m)],kap+1+SL)
for u,v in itertools.combinations(range(k),2):
    xs=[]
    for x in range(m):
        top[0]+=1; d=top[0]; xs.append(d); a,b=A[(u,x)],A[(v,x)]
        s.add_clause([-a,b,d]); s.add_clause([a,-b,d])
    card('atmost',xs,kap+SL)
# symmetry: columns (I-vertices) in non-increasing lexicographic order of their K-neighbourhoods
for x in range(m-1):
    prev=None
    for u in range(k):
        a=A[(u,x)]; b=A[(u,x+1)]; pre=[] if prev is None else [-prev]
        s.add_clause(pre+[a,-b])
        if u<k-1:
            top[0]+=1; q=top[0]; s.add_clause(pre+[-a,-b,q]); s.add_clause(pre+[a,b,q]); prev=q
HP=os.path.join(os.path.dirname(os.path.abspath(__file__)),"hp")
n=k+m; it=0; t0=time.time()
while True:
    if not s.solve(): print("kap=%d k=%d m=%d SL=%d: UNSAT after %d rounds, %.0fs"%(kap,k,m,SL,it,time.time()-t0)); break
    it+=1; mdl=set(l for l in s.get_model() if l>0)
    N=[[u for u in range(k) if A[(u,x)] in mdl] for x in range(m)]
    # toughness: find S (proper, nonempty) with more than |S| vertices x having N(x) inside S
    bad=None
    for r in range(1,k):
        for S in itertools.combinations(range(k),r):
            Ss=set(S); X=[x for x in range(m) if set(N[x])<=Ss]
            if len(X)>r-HX: bad=(Ss,X[:max(r-HX,0)+1]); break
        if bad: break
    if bad:
        Ss,X=bad; s.add_clause([A[(u,x)] for x in X for u in range(k) if u not in Ss]); continue
    adj=[0]*n
    for a_,b_ in itertools.combinations(range(k),2): adj[a_]|=1<<b_; adj[b_]|=1<<a_
    for x in range(m):
        for u in N[x]: adj[u]|=1<<(k+x); adj[k+x]|=1<<u
    out=subprocess.run([HP],input="%d\n%s\n"%(n," ".join(map(str,adj))),capture_output=True,text=True).stdout.split()
    if out and out[0]=="NONE":
        print("kap=%d k=%d m=%d SL=%d: FOUND non-traceable, tough"%(kap,k,m,SL)); 
        for x in range(m): print("   I%d ->"%x,N[x])
        break
    p=[int(v) for v in out]
    cl=[]
    for a_,b_ in zip(p,p[1:]):
        if a_<k and b_>=k: cl.append(-A[(a_,b_-k)])
        elif b_<k and a_>=k: cl.append(-A[(b_,a_-k)])
    s.add_clause(cl)
