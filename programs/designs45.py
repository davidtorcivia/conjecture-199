# Machine check of the two explicit split-graph instances in Neon note 45, section 1.2.
import itertools
def check(name,rows,m,claim):
    k=len(rows); dI=[bin(r).count("1") for r in rows]; dK=[sum(r>>x&1 for r in rows) for x in range(m)]
    mx=0
    for a in range(k):
        ra=rows[a]
        for b in range(a+1,k):
            d=bin(ra^rows[b]).count("1")
            if d>mx: mx=d
    kap=min(dK)
    print(name,": k=%d m=%d  min d_K=%d max d_K=%d  d_I values=%s  max Delta=%d"%(k,m,kap,max(dK),sorted(set(dI)),mx))
    print("   hypothesis holds (d_I<=kappa+1, Delta<=kappa):", max(dI)<=kap+1 and mx<=kap, "| open window:",2*kap+1<=k<=4*kap-5,"| 2k<=3m-3:",2*k<=3*m-3,"| max d_I+max d_K < m:",max(dI)+max(dK)<m,"| claimed:",claim)
    return rows
# 1. Rook's graph design M16 tensor J_{4x3}
pts=[(a,b) for a in range(4) for b in range(4)]
M16=[[1 if ((p[0]==a and p[1]!=b) or (p[1]==b and p[0]!=a)) else 0 for p in pts] for (a,b) in pts]
rows=[]
for r in M16:
    bits=0
    for j,v in enumerate(r):
        if v:
            for c in range(3): bits|=1<<(3*j+c)
    rows+= [bits]*4
check("M16 x J(4x3)",rows,48,"k=64 m=48 kappa=24 d_I=18 Delta<=24")
# 2. padded: H64 = (J4-2I4)^{tensor 3}; M64 = indicator of -1 entries; B x R = M64 tensor J(5x4); I0 of 12 complete to first 60 rows of B; A of 80 rows seeing exactly I0
H4=[[1 if i!=j else -1 for j in range(4)] for i in range(4)]
def kron(X,Y): return [[x*y for x in rx for y in ry] for rx in X for ry in Y]
H=kron(kron(H4,H4),H4); M64=[[1 if v==-1 else 0 for v in r] for r in H]
rows=[]; m=256+12
for i,r in enumerate(M64):
    bits=0
    for j,v in enumerate(r):
        if v:
            for c in range(4): bits|=1<<(4*j+c)
    for rep in range(5): rows.append(bits)
I0=sum(1<<(256+t) for t in range(12))
rows=[r|I0 if idx<60 else r for idx,r in enumerate(rows)]+[I0]*80
R=check("padded M64 design",rows,m,"k=400 m=268 kappa=140 d_I in {12,112,124} Delta<=140")
A=[i for i,r in enumerate(R) if r==I0]; Rset=(1<<256)-1
print("   empty rectangle: |A|=%d rows with no neighbour in R (|R|=256); |N_K(R)|=%d < 2|R|=512"%(len(A),sum(1 for r in R if r&Rset)))
