# gen.py: writes graphs in line format "label n m a b ..."
import sys
def line(label,n,E):
    E=sorted(set((min(a,b),max(a,b)) for a,b in E if a!=b))
    return "%s %d %d %s"%(label,n,len(E)," ".join("%d %d"%e for e in E))
def circ(n,S):
    return [(i,(i+s)%n) for i in range(n) for s in S]
def andrasfai(k):
    n=3*k-1
    return n,[(i,(i+d)%n) for i in range(n) for d in range(k,2*k)]
def blow(n,E,t):
    return n*t,[(i*t+a,j*t+b) for i,j in E for a in range(t) for b in range(t)]
def blow_w(n,E,w):
    off=[0]
    for x in w: off.append(off[-1]+x)
    return off[-1],[(off[i]+a,off[j]+b) for i,j in E for a in range(w[i]) for b in range(w[j])]
if __name__=="__main__":
    known=[(25,[2,3,7,8]),(30,[2,3,7,8,12]),(30,[1,4,6,9,11]),(35,[2,3,7,8,12,13]),(40,[2,3,7,8,12,13]),(40,[3,4,5,11,12,13,20]),(40,[2,3,7,8,12,13,17]),(44,[2,5,6,9,13,16,17])]
    for n,S in known: print(line("C%d_%s"%(n,"_".join(map(str,S))),n,circ(n,S)))
    for k in range(3,8):
        n,E=andrasfai(k); print(line("A%d"%k,n,E))
    for k,t in [(2,2),(2,3),(2,4),(2,5),(3,2),(3,3),(4,2)]:
        n,E=andrasfai(k); n2,E2=blow(n,E,t); print(line("A%dx%d"%(k,t),n2,E2))
