# Search: prime, 3-connected, tree<=5, alpha>=5, Bondy-Chvatal (n-1)-closure not complete.
# Exact encoding of "closure incomplete": a second graph f >= e that is stable and not complete.
import sys, itertools, time, os
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
n=int(sys.argv[1]); KAP=int(os.environ.get('KAP',3)); ISZ=int(os.environ.get('ISZ',KAP+2)); TREE=int(os.environ.get("TREEV",KAP+3)); PRIME=(len(sys.argv)<3 or sys.argv[2]!="noprime")
cnt=0
def new():
    global cnt; cnt+=1; return cnt
e={}; f={}
for a in range(n):
    for b in range(a+1,n): e[(a,b)]=new()
for a in range(n):
    for b in range(a+1,n): f[(a,b)]=new()
def E(a,b): return e[(min(a,b),max(a,b))]
def F(a,b): return f[(min(a,b),max(a,b))]
s=Cadical153()
for a,b in itertools.combinations(range(ISZ),2): s.add_clause([-E(a,b)])      # independent 5-set
for p in e: s.add_clause([-e[p],f[p]])
s.add_clause([-f[p] for p in f])                                             # f not complete
top=cnt
for a in range(n):                                                           # min degree >= 3
    c=CardEnc.atleast(lits=[E(a,b) for b in range(n) if b!=a],bound=KAP,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
    for cl in c.clauses: s.add_clause(cl)
for a,b in itertools.combinations(range(n),2):                               # f stable
    lits=[F(a,x) for x in range(n) if x not in (a,b)]+[F(b,x) for x in range(n) if x not in (a,b)]
    c=CardEnc.atmost(lits=lits,bound=n-1,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
    for cl in c.clauses: s.add_clause(cl+[F(a,b)])
if os.environ.get('W3'):
    # World 1 is empty (Theorem W1): a vertex-minimal counterexample at kappa=3 has a degree-3 vertex
    sel=[]
    for a_ in range(n):
        top+=1; tv=top; sel.append(tv)
        c=CardEnc.atmost(lits=[E(a_,b) for b in range(n) if b!=a_],bound=3,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
        for cl in c.clauses: s.add_clause(cl+[-tv])
    s.add_clause(sel)
    if os.environ.get('WN'):
        # exact degree-3 indicators (min degree is 3): not sel[v] -> degree >= 4
        for a_ in range(n):
            c=CardEnc.atleast(lits=[E(a_,b) for b in range(n) if b!=a_],bound=4,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
            for cl in c.clauses: s.add_clause(cl+[sel[a_]])
        # W-Neigh (1): adjacent degree-3 vertices have no common neighbour
        for a_,b in itertools.combinations(range(n),2):
            for c_ in range(n):
                if c_ in (a_,b): continue
                s.add_clause([-sel[a_],-sel[b],-E(a_,b),-E(a_,c_),-E(b,c_)])
        # edge-maximality: no degree-3 vertex whose neighbourhood induces P3
        for w in range(n):
            others=[v for v in range(n) if v!=w]
            for x,y,z in itertools.permutations(others,3):
                if x<z:   # path x - y - z
                    s.add_clause([-sel[w],-E(w,x),-E(w,y),-E(w,z),-E(x,y),-E(y,z),E(x,z)])
    if os.environ.get('ALPHAEQ'):
        # alpha(H)=k exactly in a minimal counterexample: every vertex outside N(W) has degree <= k-1 (H-Hypo)
        kk=int(os.environ['ALPHAEQ']); low=[]
        for a_ in range(n):
            top+=1; lv=top; low.append(lv)
            c=CardEnc.atmost(lits=[E(a_,b) for b in range(n) if b!=a_],bound=kk-1,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
            for cl in c.clauses: s.add_clause(cl+[-lv])
        for a_ in range(n):
            hs=[]
            for b in range(n):
                if b==a_: continue
                top+=1; h=top; hs.append(h)
                s.add_clause([-h,E(a_,b)]); s.add_clause([-h,sel[b]])
            s.add_clause([low[a_]]+hs)
        if os.environ.get('WH'):
            # W-Hypo + H-Hypo: a degree-3 vertex whose neighbourhood is K2+K1 has its isolated neighbour of degree <= k-1;
            # if the neighbourhood is independent, some neighbour has degree <= k-1
            for w in range(n):
                others=[v for v in range(n) if v!=w]
                for x,y,z in itertools.combinations(others,3):
                    base=[-sel[w],-E(w,x),-E(w,y),-E(w,z)]
                    s.add_clause(base+[E(x,y),E(x,z),E(y,z),low[x],low[y],low[z]])
                    for (p,q,r_) in ((x,y,z),(x,z,y),(y,z,x)):
                        s.add_clause(base+[-E(p,q),E(p,r_),E(q,r_),low[r_]])
    if os.environ.get('DLO'):
        # conditional on Neon note 26 (d_C(x0) <= 4) + H-Hypo: every vertex with no degree-3 neighbour has degree <= DLO
        dl=int(os.environ['DLO'])
        for a_ in range(n):
            top+=1; lv=top
            c=CardEnc.atmost(lits=[E(a_,b) for b in range(n) if b!=a_],bound=dl,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
            for cl in c.clauses: s.add_clause(cl+[-lv])
            hs=[]
            for b in range(n):
                if b==a_: continue
                top+=1; h=top; hs.append(h)
                s.add_clause([-h,E(a_,b)]); s.add_clause([-h,sel[b]])
            s.add_clause([lv]+hs)
    if os.environ.get('PIN'):
        # PIN="NW,EW,NLO" (use -1 to leave free): exact number of degree-3 vertices, of edges among them,
        # and of vertices with degree >= 4 and no degree-3 neighbour.
        nw,ew,nlo=[int(x) for x in os.environ['PIN'].split(',')]
        def exact(lits,k):
            global top
            c=CardEnc.equals(lits=lits,bound=k,top_id=top,encoding=EncType.seqcounter); top=max(top,c.nv)
            for cl in c.clauses: s.add_clause(cl)
        if nw>=0: exact(sel,nw)
        if ew>=0:
            ws=[]
            for a_,b in itertools.combinations(range(n),2):
                top+=1; x_=top; ws.append(x_)
                s.add_clause([-x_,E(a_,b)]); s.add_clause([-x_,sel[a_]]); s.add_clause([-x_,sel[b]]); s.add_clause([x_,-E(a_,b),-sel[a_],-sel[b]])
            exact(ws,ew)
        if nlo>=0:
            los=[]
            for a_ in range(n):
                top+=1; lo_=top; los.append(lo_); hs=[]
                s.add_clause([-lo_,-sel[a_]])
                for b in range(n):
                    if b==a_: continue
                    top+=1; h=top; hs.append(h)
                    s.add_clause([-h,E(a_,b)]); s.add_clause([-h,sel[b]]); s.add_clause([h,-E(a_,b),-sel[b]])
                    s.add_clause([-lo_,-h])
                s.add_clause([lo_,sel[a_]]+hs)
            exact(los,nlo)
cnt=top

# static exclusion of every induced tree on TREE vertices (all labelled trees via Pruefer codes)
def prufer_trees(k):
    for code in itertools.product(range(k),repeat=k-2):
        deg=[1]*k
        for c in code: deg[c]+=1
        edges=[]; d=deg[:]
        for c in code:
            for leaf in range(k):
                if d[leaf]==1:
                    edges.append((min(leaf,c),max(leaf,c))); d[leaf]-=1; d[c]-=1; break
        last=[i for i in range(k) if d[i]==1]
        edges.append((last[0],last[1]))
        yield frozenset(edges)
shapes=list(prufer_trees(TREE)) if not os.environ.get('LAZY') else []; pairs6=list(itertools.combinations(range(TREE),2))
for combo in (itertools.combinations(range(n),TREE) if not os.environ.get('LAZY') else []):
    for sh in shapes:
        s.add_clause([(-E(combo[a],combo[b]) if (a,b) in sh else E(combo[a],combo[b])) for a,b in pairs6])
print("static tree clauses added",flush=True)

if os.environ.get('BLK'):
    # BLK="k;a-b,c-d,...;L": W = 0..k-1 with exactly the listed edges inside W and degree exactly 3;
    # V_lo = last L vertices (degree exactly 4, no W-neighbour); U = the rest (degree >= 4, at least one W-neighbour).
    k_,ed_,L_=os.environ['BLK'].split(';'); k_=int(k_); L_=int(L_)
    wed=set()
    for t_ in ed_.split(','):
        if t_ and t_!='*': a_,b=t_.split('-'); wed.add((min(int(a_),int(b)),max(int(a_),int(b))))
    Wv=list(range(k_)); Uv=list(range(k_,n-L_)); Lo=list(range(n-L_,n))
    if ed_!='*':
        for a_,b in itertools.combinations(Wv,2): s.add_clause([E(a_,b)] if (a_,b) in wed else [-E(a_,b)])
    def card(kind,v,bd):
        global cnt
        c=getattr(CardEnc,kind)(lits=[E(v,b) for b in range(n) if b!=v],bound=bd,top_id=cnt,encoding=EncType.seqcounter); cnt=max(cnt,c.nv)
        for cl in c.clauses: s.add_clause(cl)
    for v in Wv: card('equals',v,3)
    for v in Lo:
        card('equals',v,4)
        for w in Wv: s.add_clause([-E(v,w)])
    for v in Uv:
        card('atleast',v,4); s.add_clause([E(v,w) for w in Wv])
    # symmetry: U-vertices sorted by their trace on W
    for v in Uv[:-1]:
        prev=None
        for i in Wv:
            a=E(v,i); b=E(v+1,i)
            pre=[] if prev is None else [-prev]
            s.add_clause(pre+[-a,b])
            if i<k_-1:
                q=new()
                s.add_clause(pre+[a,b,q]); s.add_clause(pre+[-a,-b,q]); prev=q
if os.environ.get('LAB4K1'):
    assert n==22
    Wv=[0,1,2,3]; Lo=[4,5,18,19,20,21]; Uv=list(range(6,18))
    for i in Wv:
        nb=[6+3*i,7+3*i,8+3*i]
        for b in range(n):
            if b!=i: s.add_clause([E(i,b)] if b in nb else [-E(i,b)])
    for a_,b in (((4,18),(4,19),(18,19),(5,20),(5,21),(20,21)) if not os.environ.get('LABFREE') else ()): s.add_clause([E(a_,b)])
    for v in Lo:
        c=CardEnc.equals(lits=[E(v,b) for b in range(n) if b!=v],bound=4,top_id=cnt,encoding=EncType.seqcounter); cnt=max(cnt,c.nv)
        for cl in c.clauses: s.add_clause(cl)
    for v in Uv:
        c=CardEnc.atleast(lits=[E(v,b) for b in range(n) if b!=v],bound=4,top_id=cnt,encoding=EncType.seqcounter); cnt=max(cnt,c.nv)
        for cl in c.clauses: s.add_clause(cl)
    # matching between the two triangles: each low vertex has at most one neighbour in the other triangle
    for A_,B_ in ((([4,18,19],[5,20,21]),([5,20,21],[4,18,19])) if not os.environ.get('LABFREE') else ()):
        for v in A_:
            for x,y in itertools.combinations(B_,2): s.add_clause([-E(v,x),-E(v,y)])
    # light symmetry breaking inside each triple N(i): sorted by adjacency to vertex 4 then 5 is not sound in general; skip.
# symmetry breaking: vertices outside the independent 5-set sorted by their trace on it
for v in (range(ISZ,n-1) if not os.environ.get('LAB4K1') else []):
    prev=None
    for i in range(ISZ):
        a=E(v,i); b=E(v+1,i)
        pre=[] if prev is None else [-prev]
        s.add_clause(pre+[-a,b])
        if i<ISZ-1:
            q=new()
            s.add_clause(pre+[a,b,q]); s.add_clause(pre+[-a,-b,q]); prev=q
print("symmetry breaking added",flush=True)
full=(1<<n)-1
def conn(adj,mask):
    if mask==0: return True
    st=mask&-mask; seen=st; fr=st
    while fr:
        v=(fr&-fr).bit_length()-1; fr&=fr-1
        nb=adj[v]&mask&~seen; seen|=nb; fr|=nb
    return seen==mask
def comp(adj,mask):
    st=mask&-mask; seen=st; fr=st
    while fr:
        v=(fr&-fr).bit_length()-1; fr&=fr-1
        nb=adj[v]&mask&~seen; seen|=nb; fr|=nb
    return seen
def trees(adj,limit=40):
    out=[]; seen=set()
    for start in range(n):
        for shift in range(n):
            T=1<<start; order=[start]; grown=True
            while grown and len(order)<TREE:
                grown=False
                for i in range(n):
                    v=(i+shift)%n
                    if not T>>v&1 and bin(adj[v]&T).count("1")==1:
                        T|=1<<v; order.append(v); grown=True
                        if len(order)>=TREE: break
            if len(order)>=TREE and T not in seen:
                seen.add(T); out.append(order)
                if len(out)>=limit: return out
    if out: return out
    for combo in itertools.combinations(range(n),TREE):
        M=0
        for v in combo: M|=1<<v
        if sum(bin(adj[v]&M).count("1") for v in combo)==2*(TREE-1) and conn(adj,M): return [list(combo)]
    return out
xor={}
def X(v,a,b):
    a,b=min(a,b),max(a,b)
    if (v,a,b) not in xor:
        d=new(); xor[(v,a,b)]=d; p,q=E(v,a),E(v,b)
        s.add_clause([-d,p,q]); s.add_clause([-d,-p,-q]); s.add_clause([d,-p,q]); s.add_clause([d,p,-q])
    return xor[(v,a,b)]
if os.environ.get('CUBE'):
    # CUBE="v:bits;v2:bits2": fix the adjacency of vertex v to the independent set 0..ISZ-1
    for part in os.environ['CUBE'].split(";"):
        v_,bits=part.split(":"); v_=int(v_)
        for i_,ch in enumerate(bits):
            s.add_clause([E(v_,i_) if ch=="1" else -E(v_,i_)])
import subprocess
CHK=os.path.join(os.path.dirname(os.path.abspath(__file__)),"checker")
AEQ=int(os.environ.get('ALPHAEQ',0)); C4F=1 if os.environ.get('C4') else 0
it=0; t0=time.time()
while True:
    if not s.solve(): print("UNSAT n=%d after %d iterations, %.0fs"%(n,it,time.time()-t0),flush=True); break
    it+=1; model=set(l for l in s.get_model() if l>0)
    adj=[0]*n
    for (a,b),v in e.items():
        if v in model: adj[a]|=1<<b; adj[b]|=1<<a
    out=subprocess.run([CHK,str(KAP),str(TREE),str(AEQ),str(C4F)],input=("%d\n"%n)+" ".join(str(a) for a in adj)+"\n",capture_output=True,text=True).stdout.strip().split("\n")
    added=0
    for line in out:
        if not line: continue
        tag=line[0]; body=line[1:]
        if tag=="T":
            vs=[int(x) for x in body.split()]
            s.add_clause([(-E(a,b) if adj[a]>>b&1 else E(a,b)) for a,b in itertools.combinations(vs,2)]); added+=1
        elif tag=="C":
            l,r=body.split("|"); L=[int(x) for x in l.split()]; R=[int(x) for x in r.split()]
            s.add_clause([E(x,y) for x in L for y in R]); added+=1
        elif tag=="I":
            vs=[int(x) for x in body.split()]
            s.add_clause([E(x,y) for x,y in itertools.combinations(vs,2)]); added+=1
        elif tag=="X":
            parts=[[int(x) for x in p.split()] for p in body.split(";")]
            cl=[]
            for p,q in itertools.combinations(parts,2): cl+=[E(x,y) for x in p for y in q]
            s.add_clause(cl); added+=1
        elif tag=="H":
            p=[int(x) for x in body.split()]
            s.add_clause([-E(p[k],p[(k+1)%n]) for k in range(n)]); added+=1
    if added==0:
        print("FOUND n=%d it=%d"%(n,it))
        for v in range(n): print(v,[w for w in range(n) if adj[v]>>w&1])
        sys.stdout.flush(); break
    if it%200==0: print("it",it,"%.0fs"%(time.time()-t0),flush=True)
