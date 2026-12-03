import json,itertools as it,time
from search import Encoding,violations
from pysat.solvers import Solver
start=time.monotonic();a=json.load(open('strong16.json'));n,k=16,5;pairs=list(it.combinations(range(n),2));swaps=list(it.combinations(range(k),2))+list(it.combinations(range(k,n),2));moves=0
while True:
    old=tuple(a[u]>>v&1 for u,v in pairs);changed=False
    for x,y in swaps:
        p=list(range(n));p[x],p[y]=y,x
        candidate=tuple(a[p[u]]>>p[v]&1 for u,v in pairs)
        if candidate<old:
            a=[sum(1<<v for v in range(n) if a[p[u]]>>p[v]&1) for u in range(n)];moves+=1;changed=True;break
    if not changed:break
enc=Encoding(n,k,strong=True);s=Solver(name='cadical195',bootstrap_with=enc.cl)
for (u,v),e in enc.e.items():s.add_clause([e if a[u]>>v&1 else -e])
assert s.solve();assert violations(enc,a,ham=False)==[]
assert all(kind=='ham' for kind,cl in violations(enc,a,ham=True))
assert violations(enc,a,ham=True)
json.dump(a,open('strong16_symmetric.json','w'))
print(json.dumps({'result':'PASS','transpositions':moves,'static_clauses':len(enc.cl),'seconds':time.monotonic()-start}),flush=True)
