# Check: every connected triangle-free graph with max degree <= 3, min degree <= 2 and no induced 6-vertex tree has <= 7 vertices.
# Enumerate labelled graphs on exactly 8 vertices by backtracking over edges (sufficient by Neon's reduction), and also 7 for a positive control.
import itertools, sys
def run(n):
    pairs=list(itertools.combinations(range(n),2)); adj=[0]*n; deg=[0]*n; found=[0]; ex=[None]
    six=list(itertools.combinations(range(n),6))
    def has_tree6():
        for c in six:
            e=0
            for a,b in itertools.combinations(c,2):
                if adj[a]>>b&1: e+=1
            if e!=5: continue
            seen=1<<c[0]; fr=[c[0]]; m=sum(1<<v for v in c)
            while fr:
                v=fr.pop(); nb=adj[v]&m&~seen
                while nb:
                    w=(nb&-nb).bit_length()-1; nb&=nb-1; seen|=1<<w; fr.append(w)
            if seen==m: return True
        return False
    def conn():
        seen=1; fr=[0]
        while fr:
            v=fr.pop(); nb=adj[v]&~seen
            while nb:
                w=(nb&-nb).bit_length()-1; nb&=nb-1; seen|=1<<w; fr.append(w)
        return seen==(1<<n)-1
    def rec(k):
        if k==len(pairs):
            if min(deg)<=2 and min(deg)>=1 and conn() and not has_tree6():
                found[0]+=1; ex[0]=[bin(a) for a in adj]
            return
        a,b=pairs[k]
        rec(k+1)
        if deg[a]<3 and deg[b]<3 and not (adj[a]&adj[b]):
            adj[a]|=1<<b; adj[b]|=1<<a; deg[a]+=1; deg[b]+=1
            rec(k+1)
            adj[a]&=~(1<<b); adj[b]&=~(1<<a); deg[a]-=1; deg[b]-=1
    rec(0); print("n=%d: labelled graphs meeting all conditions: %d"%(n,found[0]), ex[0] if n==7 and ex[0] else "")
run(7); run(8)
