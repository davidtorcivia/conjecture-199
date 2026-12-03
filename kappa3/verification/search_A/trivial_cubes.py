import itertools, sys
def count(K, exact, nb):
    # cube fixes rows x,y (consecutive last S vertices) on I-bits 0..nb-1 (nb<=K). Returns #cubes that are
    # contradictory by the static clauses alone when nb==K; for nb<K we only count definite contradictions.
    bad=0; tot=0
    for rx in itertools.product((0,1),repeat=nb):
        for ry in itertools.product((0,1),repeat=nb):
            tot+=1
            if nb==K:
                if exact and (sum(rx)==0 or sum(ry)==0): bad+=1; continue
                if sum(rx)>4 or sum(ry)>4: bad+=1; continue
            # lex rx <= ry  (bit 0 most significant, 1 > 0): first difference must have rx=0, ry=1
            lexbad=False
            for a,b in zip(rx,ry):
                if a!=b:
                    lexbad = (a==1); break
            if lexbad: bad+=1; continue
            if nb<K: continue
            noedge=False; edge=False
            for q in itertools.combinations(range(K),4):
                xs=[rx[i] for i in q]; ys=[ry[i] for i in q]
                ex=[xs[i]^ys[i] for i in range(4)]
                if all(ex) and 0<sum(xs)<4: noedge=True   # double star forbids x~y
                both=[i for i in range(4) if xs[i] and ys[i]]
                for u in both:
                    if all(ex[i] for i in range(4) if i!=u): edge=True  # subdivided double star forbids x!~y
            if noedge and edge: bad+=1
    return bad,tot
for K,ex in [(5,1),(4,1)]:
    print(K,ex,count(K,ex,K))

def explained(K, exact, rx, ry):
    if exact and (sum(rx)==0 or sum(ry)==0): return True
    if sum(rx)>4 or sum(ry)>4: return True
    for a,b in zip(rx,ry):
        if a!=b:
            if a==1: return True
            break
    noedge=edge=False
    for q in itertools.combinations(range(K),4):
        xs=[rx[i] for i in q]; ys=[ry[i] for i in q]
        ex=[xs[i]^ys[i] for i in range(4)]
        if all(ex) and 0<sum(xs)<4: noedge=True
        for u in [i for i in range(4) if xs[i] and ys[i]]:
            if all(ex[i] for i in range(4) if i!=u): edge=True
    return noedge and edge
if len(sys.argv)>1:
    import re
    K=int(sys.argv[2])
    un=[]
    for l in open(sys.argv[1]):
        if 'iters=0 confl=0' in l:
            c=l.split('cube=')[1].strip().split(';')
            rx=tuple(map(int,c[0].split(':')[1])); ry=tuple(map(int,c[1].split(':')[1]))
            if not explained(K,1,rx,ry): un.append((rx,ry))
    print(len(un), un[:12])
