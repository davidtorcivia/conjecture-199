"""Decode clauses, without trusting oracle witness selection, and verify validity."""
import itertools as it,json,glob,re,collections
P=it.combinations
from controls import components

def audit(path):
    m=re.search(r'n(\d+)_a(\d+)',path);n,k=map(int,m.groups());pairs=list(P(range(n),2));stats=collections.Counter()
    for line in open(path):
        kind,cl=json.loads(line); signed=[(l,pairs[abs(l)-1]) for l in cl];support=set(v for _,p in signed for v in p)
        assert all(1<=abs(l)<=len(pairs) for l in cl)
        edges={p for l,p in signed if l<0};nonedges={p for l,p in signed if l>0}
        if kind=='tree':
            assert len(support)==6 and len(cl)==15 and len(edges)==5 and len(edges|nonedges)==15
            a=[0]*n
            for x,y in edges:a[x]|=1<<y;a[y]|=1<<x
            assert len(components(a,support))==1
        elif kind=='ham':
            assert not nonedges and len(edges)==n and len(support)==n
            a=[0]*n
            for x,y in edges:a[x]|=1<<y;a[y]|=1<<x
            assert all(bin(x).count('1')==2 for x in a) and len(components(a,range(n)))==1
        elif kind=='alpha':
            assert not edges and len(support)==k+1 and nonedges==set(P(sorted(support),2))
        elif kind in ('connectivity','cut3','tough'):
            assert not edges
            # Complement of clause edge set on its support gives the components
            # that would remain mutually anticomplete if the clause were false.
            a=[0]*n
            for x,y in P(sorted(support),2):
                if (x,y) not in nonedges:a[x]|=1<<y;a[y]|=1<<x
            parts=components(a,support);cross={tuple(sorted((x,y))) for c,d in P(parts,2) for x in c for y in d}
            assert cross==nonedges and len(parts)>1
            r=n-len(support)
            if kind=='connectivity':assert r<=2
            if kind=='cut3':assert r==3 and (len(parts)!=2 or min(map(len,parts))!=1)
            if kind=='tough':assert len(parts)>r
        elif kind=='starcount':
            degrees=collections.Counter(x for p in edges for x in p); center=[x for x,d in degrees.items() if d==4]
            assert len(edges)==4 and len(center)==1
            leaves=set(degrees)-set(center);assert len(leaves)==4
            assert set(P(sorted(leaves),2))<=nonedges
            # Under falsification all positive literals are absent; these give
            # an upper bound on each leaf degree, independent of other edges.
            upper=sum(n-1-sum(x in p for p in nonedges) for x in leaves)
            assert n>1+upper
        else:raise AssertionError(kind)
        stats[kind]+=1
    return dict(stats)
if __name__=='__main__':
    for p in sorted(glob.glob('n*_a*.lazy.jsonl')):print(p,json.dumps(audit(p)),flush=True)
