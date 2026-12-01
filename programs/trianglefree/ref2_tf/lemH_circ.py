import re,math,sys
res=[]
for f in ['circ_5_34.log','circ_35_46.log']:
    for line in open(f):
        if 'ALPHA' not in line: continue
        n=int(re.search(r'n=(\d+)',line).group(1)); S=[int(x) for x in re.search(r'S=\{([^}]*)\}',line).group(1).split(',') if x]
        k=int(re.search(r'kappa=(\d+)',line).group(1))
        full=set(S)|{n-s for s in S}
        best=None
        for d in range(5,n+1,3):  # d=3j-1
            if n%d: continue
            j=(d+1)//3; A={(1+3*i)%d for i in range(j)}; A|={(-a)%d for a in A}
            for u in range(1,n):
                if math.gcd(u,n)!=1: continue
                if all((u*s)%n%d in A for s in full):
                    t=n//d
                    # parts: class c = (u*x mod n) mod d ; min number of neighbours of a vertex in an adjacent part
                    mn=10**9
                    x=0
                    for c in A:   # adjacent part offsets
                        cnt=sum(1 for s in full if (u*s)%n%d==c)
                        mn=min(mn,cnt)
                    best=(d,j,u,t,mn); break
            if best: break
        if best:
            d,j,u,t,mn=best
            print(f"n={n} S={S} kappa={k}: spanning subgraph of A({j})[{t}] (multiplier {u}); min neighbours per adjacent part {mn} (t/2+1={t/2+1}) -> {'OK' if mn>=t/2+1 else 'FAILS'} ratio {mn}/{t}")
        else: print(f"n={n} S={S}: no Andrasfai blow-up structure found")
