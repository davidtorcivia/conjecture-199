// wtree: max over induced trees T of a circulant base B (|T|>=3) of i(T)+t*l(T)  (root 0 by vertex-transitivity)
// usage: wtree t n s1 s2 ...
#include "tf.h"
static int Tw, WBEST; static long long WN; static u64 WSET;
static int val(u64 T){ int k=POP(T); if(k<3) return -1; int l=0; for(u64 q=T;q;q&=q-1) if(POP(ADJ[LOW(q)]&T)==1) l++; return (k-l)+Tw*l; }
static void wrec(u64 T, u64 ones, u64 twos, u64 X){
    WN++;
    int k=POP(T);
    int v=val(T); if(v>WBEST){WBEST=v;WSET=T;}
    u64 avail = ones & ~X & ~T; if(!avail) return;
    u64 addable = ALL & ~T & ~X & ~twos;
    int base = (k>=3)? v : Tw*k;
    // adding a vertex raises the value by at most Tw (new leaf +Tw; its attachment, if a leaf, loses Tw-1)
    if (base + Tw*POP(addable) <= WBEST) return;
    int u=LOW(avail); u64 b=1ULL<<u; u64 nu=ADJ[u]&~T;
    u64 ntwos = twos | (ones & nu);
    u64 nones = ((ones & ~nu) | (nu & ~ones & ~twos)) & ~b;
    wrec(T|b, nones, ntwos, X);
    wrec(T, ones, twos, X|b);
}
int main(int argc,char**argv){
    Tw=atoi(argv[1]); int n=atoi(argv[2]); int S[64],ns=0;
    for(int i=3;i<argc;i++){S[ns++]=atoi(argv[i]);S[ns++]=-atoi(argv[i]);}
    circulant(n,S,ns);
    int dmin=99,dmax=0; for(int i=0;i<N;i++){int d=POP(ADJ[i]); if(d<dmin)dmin=d; if(d>dmax)dmax=d;}
    int k=kappa(); int a=alpha();
    WBEST=1+Tw; WN=0; WSET=0;
    wrec(1ULL, ADJ[0], 0, 0);
    printf("base C%d: deg=%d..%d tf=%d bip=%d kappa=%d alpha=%d | t=%d: max_T i+t*l = %d, tree(B[t])=%d, kappa(B[t])=%d, alpha=%d, n=%d, hypothesis %s, n/kappa=%.3f [nodes %lld]\n",
        n,dmin,dmax,trianglefree(),bipartite(),k,a,Tw,WBEST,WBEST,Tw*k,Tw*a,n*Tw,WBEST<=Tw*k+2?"YES":"no",(double)n/k,WN);
    return 0;
}
