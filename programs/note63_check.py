# Independent check (Fable) of the final inequality (4) in Neon's note 63, section 1, and of the prerequisite bounds.
#   For every low z with a saturated non-toucher that is "big" (9 sigma > 2 G, G = kappa - 2p + 1):
#        B (p + 2 sigma + j' - 1)(kappa + 2 - sigma)  <  Omega (sigma - 2) r
# with the weakest admissible values  Omega = (2+j') kappa + 2p + B  (q = 0)  and  r = kappa + p + B.
# Parameter ranges from the prerequisites: p >= 3, B >= 6, B >= 2j'+5, B <= G + j', G > B/2 + 2, 4 <= sigma <= B + 2.
# Also the "small" case constant: 9 sigma <= 2G  =>  2 sigma/(G - sigma) <= 4/7.
from fractions import Fraction as Fr
import sys
lo,hi=int(sys.argv[1]),int(sys.argv[2])
worst=None; cnt=0
for kap in range(lo,hi+1):
    for p in range(3,(kap+1)//2+1):
        G=kap-2*p+1
        if G<=5: continue
        for jp in range(0,G):
            for B in range(max(6,2*jp+5),G+jp+1):
                if not (G>Fr(B,2)+2): continue
                Om=(2+jp)*kap+2*p+B; r=kap+p+B
                for sig in range(4,B+3):
                    if 9*sig<=2*G:
                        assert Fr(2*sig,G-sig)<=Fr(4,7)
                        continue
                    lhs=B*(p+2*sig+jp-1)*(kap+2-sig); rhs=Om*(sig-2)*r
                    cnt+=1
                    if not lhs<rhs:
                        print("FAIL",kap,p,jp,B,sig,lhs,rhs); sys.exit()
                    m=Fr(rhs-lhs,rhs)
                    if worst is None or m<worst[0]: worst=(m,kap,p,jp,B,sig)
print("kappa %d..%d: inequality (4) checked on %d admissible (kappa,p,j',B,sigma) with sigma big: all hold; smallest relative margin %.4f at (kappa,p,j',B,sigma) = %s"%(lo,hi,cnt,float(worst[0]),worst[1:]))
