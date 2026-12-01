# verify.py file [labels...]: INDEPENDENT re-verification of graphs (line format), using only code not shared with tfn.h/chk.c:
#   kappa      : previous agent's lib.kappa (python max-flow over all non-adjacent pairs)
#   alpha      : SAT (pysat/cadical): independent set of size a exists, of size a+1 does not
#   tree       : previous agent's tree64.c (plain exhaustive leaf-addition, no pruning bound): tree on kappa+3 absent, tree on `tree` present
#   Hamilton   : cycle printed by chk -cyc is re-checked here edge by edge
# Prints one line per graph, to be compared with chk output (compare.py does that).
import sys, subprocess, time
sys.path.insert(0,'prev')
import lib
from conv import parse
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def alpha_sat(n,E,start):
    def has(s):
        sol=Cadical153()
        for a,b in E: sol.add_clause([-(a+1),-(b+1)])
        c=CardEnc.atleast(lits=list(range(1,n+1)),bound=s,top_id=n,encoding=EncType.seqcounter)
        for cl in c.clauses: sol.add_clause(cl)
        return sol.solve()
    a=start
    if not has(a):
        while a>0 and not has(a): a-=1
        return a
    while has(a+1): a+=1
    return a
def tree64(n,E,target,timeout):
    # n<=64: previous agent's tree64.c ; always: tree_alt.c (separately written array-based search). Both must agree.
    res=[]
    if n<=64:
        inp="%d\n"%n+"".join("%d %d\n"%e for e in E)
        try:
            p=subprocess.run(["./prev_tree64",str(target)],input=inp,capture_output=True,text=True,timeout=timeout); res.append("EXISTS" in p.stdout)
        except subprocess.TimeoutExpired: pass
    inp="x %d %d %s\n"%(n,len(E)," ".join("%d %d"%e for e in E))
    try:
        p=subprocess.run(["./tree_alt",str(target)],input=inp,capture_output=True,text=True,timeout=timeout); res.append("EXISTS" in p.stdout)
    except subprocess.TimeoutExpired: pass
    if not res: return None
    assert len(set(res))==1, "tree programs disagree"
    USED.append(len(res))
    return res[0]
USED=[]
fn=sys.argv[1]; want=set(sys.argv[2:]); TO=float(__import__('os').environ.get('TREE_TIMEOUT','3600'))
for l in open(fn):
    if not l.strip(): continue
    lab,n,E=parse(l)
    if want and lab not in want: continue
    t0=time.time(); adj=lib.from_edges(n,E)
    tf=lib.triangle_free(adj); conn=lib.is_conn_mask(adj,(1<<n)-1); bip=lib.is_bipartite(adj)
    degs=sorted(set(lib.popc(a) for a in adj)); kap=lib.kappa(adj)
    big=tree64(n,E,kap+3,TO); tr=None
    if big is False:
        tr=kap+2
        while tr>1 and not tree64(n,E,tr,TO): tr-=1
    al=alpha_sat(n,E,kap)
    # Hamilton cycle from chk
    p=subprocess.run(["./chk","-all","-cyc"],input=l,capture_output=True,text=True); hc="nocycle"
    if "cycle:" in p.stdout:
        cyc=list(map(int,p.stdout.split("cycle:")[1].split())); es=set(E)|set((b,a) for a,b in E)
        hc="verified" if (sorted(cyc)==list(range(n)) and all((cyc[i],cyc[(i+1)%n]) in es for i in range(n))) else "INVALID"
    member = tf and conn and (not bip) and kap>=3 and big is False
    print("%s n=%d m=%d degs=%s trifree=%s bip=%s kappa=%d tree_k+3=%s tree=%s alpha=%d member=%s hamcycle=%s treeprogs=%s (%.0fs)"%(lab,n,len(E),degs,tf,bip,kap,{None:"TIMEOUT",True:"EXISTS",False:"none"}[big],tr,al,member,hc,("tree64+tree_alt" if n<=64 else "tree_alt"),time.time()-t0),flush=True)
