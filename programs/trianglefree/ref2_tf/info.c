// info: usage  info c n s1 s2 ...   (circulant, vertex-transitive -> root 0)
//              info g [allroots]  < g6 lines
#include "tf.h"
#include <time.h>
static void report(const char *name, int vt) {
    int dmin=99,dmax=0; long e=0;
    for(int i=0;i<N;i++){int d=POP(ADJ[i]);e+=d;if(d<dmin)dmin=d;if(d>dmax)dmax=d;}
    int tf=trianglefree(), bp=bipartite(), cn=connected_mask(ALL);
    int k=kappa(); int a=alpha();
    clock_t c0=clock();
    int ex = tree_search(k+3, vt?1ULL:ALL); long long n1=TNODES;
    int t = tree_search(0, vt?1ULL:ALL);
    printf("%s: n=%d m=%ld deg=%d..%d tf=%d bip=%d conn=%d kappa=%d alpha=%d tree=%d tree>=k+3:%d [nodes %lld/%lld, %.1fs]\n",
        name,N,e/2,dmin,dmax,tf,bp,cn,k,a,t,ex,n1,TNODES,(double)(clock()-c0)/CLOCKS_PER_SEC);
    printf("   a max tree:"); for(u64 q=TBESTSET;q;q&=q-1) printf(" %d",LOW(q)); printf("\n");
    fflush(stdout);
}
int main(int argc,char**argv){
    if(argv[1][0]=='c'){ int n=atoi(argv[2]); int S[64],ns=0; char name[256]="C"; sprintf(name,"C%d(",n);
        for(int i=3;i<argc;i++){S[ns++]=atoi(argv[i]); S[ns++]=-atoi(argv[i]); strcat(name,argv[i]); strcat(name,i+1<argc?",":")");}
        circulant(n,S,ns); report(name,1); }
    else { char line[512]; int vtflag = argc>2;
        while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!read_g6(line))continue; report(line,vtflag);} }
    return 0;
}
