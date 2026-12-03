import json,itertools as it
from controls import components
out={}
for name,t in [('petersen',7),('relaxed12',6),('strong14',5)]:
    a=json.load(open(name+'.json'));n=len(a)
    for vs in it.combinations(range(n),t):
        edges=[(x,y) for x,y in it.combinations(vs,2) if a[x]>>y&1]
        if len(edges)==t-1 and len(components(a,vs))==1:
            out[name]={'tree_vertices':vs,'tree_edges':edges,'tree_nonedges':[(x,y) for x,y in it.combinations(vs,2) if not a[x]>>y&1]};break
    if name=='strong14':
        def visit(seq):
            if len(seq)==n:return seq+[0] if a[seq[-1]]&1 else None
            for v in range(1,n):
                if v not in seq and a[seq[-1]]>>v&1:
                    ans=visit(seq+[v])
                    if ans:return ans
        seq=visit([0]);assert seq and len(set(seq[:-1]))==n and all(a[x]>>y&1 for x,y in zip(seq,seq[1:]));out[name]['cycle']=seq
json.dump(out,open('control_witnesses.json','w'),indent=2)
print(json.dumps(out),flush=True)
