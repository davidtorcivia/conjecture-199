import itertools,sys
src=open("ver5.py").read().split("# Neon example 1")[0]
exec(src)
def Gm(m):
    I=list(range(m)); idx=m; A={}
    for k in range(3,m):
        A[k]=[idx,idx+1,idx+2]; idx+=3
    d1,d2=idx,idx+1; n=idx+2
    K=[v for k in A for v in A[k]]
    E=list(itertools.combinations(K,2))+[(d1,d2)]
    for k in A:
        for v in A[k]: E+=[(0,v),(1,v),(2,v),(k,v)]
        a1,a2,a3=A[k]; E+=[(a1,d2),(a2,d1),(a3,d1),(a3,d2)]
    E+=[(1,d1),(2,d1),(0,d2),(2,d2)]
    return n,E
m=int(sys.argv[1]); n,E=Gm(m); analyse(n,E,"G_%d:"%m)
