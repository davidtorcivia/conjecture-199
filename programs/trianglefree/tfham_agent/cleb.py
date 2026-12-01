# cleb.py: Clebsch-based examples. Clebsch = folded 5-cube on 0..15 (x~y iff x^y in {1,2,4,8,15}).
import sys
from gen import line, blow, blow_w
from named import clebsch
def hamcycle_base(n,E):
    adj={i:set() for i in range(n)}
    for a,b in E: adj[a].add(b); adj[b].add(a)
    path=[0]
    def rec():
        if len(path)==n: return path[0] in adj[path[-1]]
        for w in sorted(adj[path[-1]]):
            if w not in path:
                path.append(w)
                if rec(): return True
                path.pop()
        return False
    assert rec(); return path
def minus_lifted_cycle(n,E,t,shifts=(0,)):
    # B[t] minus, for each shift s, the 2-factor {(c_i,x)-(c_{i+1},x+s*[i==last])}: lifted Hamilton cycle(s) of B
    C=hamcycle_base(n,E); n2,E2=blow(n,E,t); rem=set()
    for s in shifts:
        for x in range(t):
            for i in range(n):
                a=C[i]*t+x; b=C[(i+1)%n]*t+((x+s) if i%2==0 else x)%t
                rem.add((min(a,b),max(a,b)))
    E3=[e for e in set((min(a,b),max(a,b)) for a,b in E2) if e not in rem]
    return n2,E3
def delv(n,E,vs):
    keep=[v for v in range(n) if v not in vs]; idx={v:i for i,v in enumerate(keep)}
    return len(keep),[(idx[a],idx[b]) for a,b in E if a in idx and b in idx]
if __name__=="__main__":
    n,E=clebsch()
    for t in (3,4,5,6):
        n2,E2=minus_lifted_cycle(n,E,t); print(line("Clebsch_x%d-2f"%t,n2,E2))
        n3,E3=delv(n2,E2,{0}); print(line("Clebsch_x%d-2f-v"%t,n3,E3))
        if t>=4:
            n2,E2=minus_lifted_cycle(n,E,t,(0,1)); print(line("Clebsch_x%d-4f"%t,n2,E2))
            n3,E3=delv(n2,E2,{0}); print(line("Clebsch_x%d-4f-v"%t,n3,E3))
        n2,E2=blow(n,E,t); n3,E3=delv(n2,E2,{0}); print(line("Clebsch_x%d-v"%t,n3,E3))
        n3,E3=delv(n2,E2,{0,t}); print(line("Clebsch_x%d-2v"%t,n3,E3))
        w=[t]*16; w[0]=t+1; n3,E3=blow_w(n,E,w); print(line("Clebsch_w%d+1"%t,n3,E3))
