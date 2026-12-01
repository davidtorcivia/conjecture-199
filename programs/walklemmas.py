# Brute-force test of the exchange lemmas for extremal partial 2-walks (no hypothesis on the graph).
# W = walk visiting every vertex at most twice; choose W with the largest vertex set A, then the fewest twice-visited vertices.
# If A != V and h is unvisited:
#  (L1) every neighbour of h on W is twice-visited, is not an end occurrence, and has non-adjacent walk-neighbours at both occurrences;
#  (L2) no two occurrences of neighbours of h are consecutive; the successors of all occurrences of neighbours of h are pairwise
#       distinct, pairwise non-adjacent and not adjacent to h (same for predecessors);
#  (L3) for any two occurrences of neighbours of h (of the same or of different vertices) the two predecessors are not joined by a
#       path whose interior consists of once-visited vertices; same for successors; same for predecessor and successor of one occurrence;
#  (L4) for EVERY twice-visited vertex: its two predecessors are non-adjacent, and its two successors are non-adjacent.
import sys, subprocess, itertools
n=int(sys.argv[1]); LIMIT=int(sys.argv[2]) if len(sys.argv)>2 else 400
def pc(x): return bin(x).count("1")
def g6(s):
    s=s.strip(); n=ord(s[0])-63; bits=[]
    for ch in s[1:]:
        v=ord(ch)-63
        for i in range(5,-1,-1): bits.append(v>>i&1)
    adj=[0]*n; idx=0
    for j in range(1,n):
        for i in range(j):
            if bits[idx]: adj[i]|=1<<j; adj[j]|=1<<i
            idx+=1
    return n,adj
def best(adj,n):
    # all reachable (count-code, last) states; return max covered and min doubles
    pw=[3**i for i in range(n)]
    seen=set(); stack=[]
    for v in range(n): seen.add((pw[v],v)); stack.append((pw[v],v))
    bestkey=None
    while stack:
        code,v=stack.pop()
        c=code; cov=0; dbl=0
        for i in range(n):
            r=c%3; c//=3
            cov+=(r>0); dbl+=(r==2)
        key=(cov,-dbl)
        if bestkey is None or key>bestkey: bestkey=key
        nb=adj[v]
        while nb:
            w=(nb&-nb).bit_length()-1; nb&=nb-1
            if (code//pw[w])%3<2:
                st=(code+pw[w],w)
                if st not in seen: seen.add(st); stack.append(st)
    return bestkey[0],-bestkey[1]
def walks(adj,n,cov,dbl,limit):
    out=[]; L=cov+dbl
    cnt=[0]*n
    def go(path):
        if len(out)>=limit: return
        if len(path)==L:
            if sum(1 for c in cnt if c>0)==cov and sum(1 for c in cnt if c==2)==dbl: out.append(path[:])
            return
        v=path[-1]
        for w in range(n):
            if adj[v]>>w&1 and cnt[w]<2:
                cnt[w]+=1; path.append(w); go(path); path.pop(); cnt[w]-=1
    for s in range(n):
        cnt[s]=1; go([s]); cnt[s]=0
    return out
def osep(adj,n,a,b,once):
    # is there a path from a to b with all interior vertices once-visited (interior may be empty)?  returns True if SEPARATED
    if a==b: return False
    if adj[a]>>b&1: return False
    seen={a}; fr=[a]
    while fr:
        v=fr.pop()
        for w in range(n):
            if adj[v]>>w&1 and w not in seen:
                if w==b: return False
                if w in once: seen.add(w); fr.append(w)
    return True
tot=0; chk=0
for line in subprocess.Popen(["/opt/homebrew/bin/geng","-cq",str(n)],stdout=subprocess.PIPE,text=True).stdout:
    nn,adj=g6(line); cov,dbl=best(adj,nn)
    if cov==nn: continue
    tot+=1
    for W in walks(adj,nn,cov,dbl,LIMIT):
        chk+=1; L=len(W)
        cntW={v:W.count(v) for v in set(W)}; once={v for v,c in cntW.items() if c==1}
        unv=[h for h in range(nn) if h not in cntW]
        for x,c in cntW.items():
            if c==2:
                i,j=[k for k in range(L) if W[k]==x]
                if i>0 and j>0: assert not adj[W[i-1]]>>W[j-1]&1 and W[i-1]!=W[j-1],("L4 pred",line,W,x)
                if i<L-1 and j<L-1: assert not adj[W[i+1]]>>W[j+1]&1 and W[i+1]!=W[j+1],("L4 succ",line,W,x)
        for h in unv:
            occ=[k for k in range(L) if adj[h]>>W[k]&1]
            for k in occ:
                assert cntW[W[k]]==2,("L1 twice",line,W,h)
                assert 0<k<L-1,("L1 end",line,W,h)
                assert not adj[W[k-1]]>>W[k+1]&1,("L1 corner",line,W,h)
                assert osep(adj,nn,W[k-1],W[k+1],once),("L3 same pass",line,W,h,k)
            for a,b in itertools.combinations(occ,2):
                assert abs(a-b)>1,("L2 consecutive",line,W,h)
                for off,name in ((1,"succ"),(-1,"pred")):
                    y1,y2=W[a+off],W[b+off]
                    assert y1!=y2 and not adj[y1]>>y2&1,("L2 "+name,line,W,h,a,b)
                    assert osep(adj,nn,y1,y2,once),("L3 "+name,line,W,h,a,b)
            for k in occ:
                assert not adj[h]>>W[k+1]&1 and not adj[h]>>W[k-1]&1,("L2 h",line,W,h)
print("n=%d: graphs without a spanning 2-walk %d; extremal partial walks checked %d (limit %d per graph): lemmas L1-L4 hold"%(n,tot,chk,LIMIT),flush=True)
