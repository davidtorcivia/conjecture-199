# Three-valued check of the six-vertex trees of Table tab:app-step5 (Step 5 of the k=3 case of prop:cover-2factor).
# Rows match Table tab:app-step5 of paper/app_cover.tex.
# Knowledge base = (N1),(N2),(N3) + facts about w3 and y stated in the text + the assumptions of each case.
# A vertex is ('s',i) | ('D',i,name) = a vertex of D_i (name 't' = the vertex t_i itself) | ('w3',) | ('y',)
import itertools
Dof={1:{1,2,3,4},2:{1,2,3,5},3:{1,2,4,5}}     # D(s_i) as sets of indices of t's ; index 6 = some t outside {t1..t5}
def base(u,v,ctx):
    """return True (edge), False (non-edge) or None (unknown) from N1-N3 and standing facts in ctx"""
    for a,b in ((u,v),(v,u)):
        if a[0]=='s' and b[0]=='D': return b[1] in Dof[a[1]]                 # (N2): complete to its pieces, no nbr elsewhere
        if a[0]=='D' and b[0]=='D' and a[1]!=b[1]: return False              # (N1)
        if a[0]=='w3' and b[0]=='D' and b[1] in (1,2): return False          # (N3): w3 outside S* u D1 u D2
        if a[0]=='y' and b[0]=='D' and b[1] in (1,2): return False           # (N3): y outside S* u D1 u D2
    key=frozenset((u,v))
    return ctx.get(key)
def fact(ctx,u,v,val): ctx[frozenset((u,v))]=val
s1,s2,s3=('s',1),('s',2),('s',3)
t=lambda i:('D',i,'t')
x3=('D',3,'x3'); w3=('w3',); y=('y',)
def check(name,verts,ctx):
    assert len(set(verts))==6,name
    edges=[];unk=[]
    for u,v in itertools.combinations(verts,2):
        r=base(u,v,ctx)
        if r is None: unk.append((u,v))
        elif r: edges.append((u,v))
    comp={v:v for v in verts}
    def find(v):
        while comp[v]!=v: v=comp[v]
        return v
    for u,v in edges: comp[find(u)]=find(v)
    connected=len({find(v) for v in verts})==1
    ok=(not unk) and len(edges)==5 and connected
    print('%-34s unknown pairs=%d edges=%d connected=%s  -> %s'%(name,len(unk),len(edges),connected,'TREE' if ok else 'NOT ESTABLISHED'), unk if unk else '')
    return ok
allok=True
# standing: w3 ~ x3 (x3 in D3)
def std():
    c={}; fact(c,w3,x3,True); return c
# (A) w3 !~ s1, w3 has no neighbour in D4
c=std(); fact(c,w3,s1,False); fact(c,w3,t(4),False); allok&=check('(A)  {s1,t1,t2,t4,x3,w3}',[s1,t(1),t(2),t(4),x3,w3],c)
# (A') w3 !~ s2, no nbr in D5
c=std(); fact(c,w3,s2,False); fact(c,w3,t(5),False); allok&=check("(A') {s2,t1,t2,t5,x3,w3}",[s2,t(1),t(2),t(5),x3,w3],c)
# (B) w3 ~ s3, no nbr in D_j
for j in (4,5):
    c=std(); fact(c,w3,s3,True); fact(c,w3,t(j),False); allok&=check('(B) j=%d {s3,t1,t2,tj,w3,x3}'%j,[s3,t(1),t(2),t(j),w3,x3],c)
# (C) w3 !~ s3, w3 ~ x_i in D_i, no nbr in D_j
for i,j in ((4,5),(5,4)):
    xi=('D',i,'xi'); c=std(); fact(c,w3,s3,False); fact(c,w3,xi,True); fact(c,w3,t(j),False)
    allok&=check('(C) i=%d {s3,t1,t2,tj,xi,w3}'%i,[s3,t(1),t(2),t(j),xi,w3],c)
# from now on (cover-w3): w3~s1, w3~s2, w3!~s3, no nbr in D1,D2,D4,D5
def w3ctx():
    c={}; fact(c,w3,s1,True); fact(c,w3,s2,True); fact(c,w3,s3,False)
    for i in (4,5):
        for nm in ('t','xi'): fact(c,w3,('D',i,nm),False)
    return c
# Case (i): w3 in S\S*, y6 in D_{t6}, w3 ~ y6
y6=('D',6,'y'); c=w3ctx(); fact(c,w3,y6,True); allok&=check('(i)  {s1,t1,t2,t4,w3,y}',[s1,t(1),t(2),t(4),w3,y6],c)
# Case (ii): w3 in C in C+, x3=t3, y in C, y~w3, y !~ t3
def yctx():
    c=w3ctx(); fact(c,w3,t(3),True); fact(c,y,w3,True); fact(c,y,t(3),False); return c
c=yctx(); fact(c,y,t(5),False); fact(c,y,s2,True);  allok&=check('(ii) y!~t5, y~s2  K_{1,5}',[s2,t(1),t(2),t(3),t(5),y],c)
c=yctx(); fact(c,y,t(5),False); fact(c,y,s2,False); allok&=check('(ii) y!~t5, y!~s2',[s2,t(1),t(2),t(5),w3,y],c)
c=yctx(); fact(c,y,s3,True);  allok&=check('(ii-c) y~s3',[t(3),w3,y,s3,t(1),t(2)],c)
c=yctx(); fact(c,y,t(5),True); fact(c,y,s3,False); allok&=check('(ii-d) y~t5, y!~s3',[s3,t(5),y,w3,t(1),t(2)],c)
print('ALL TREES ESTABLISHED' if allok else 'SOME TREE NOT ESTABLISHED')
