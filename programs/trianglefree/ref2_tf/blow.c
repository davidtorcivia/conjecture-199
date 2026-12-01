// blow: test the blow-up lemma. usage: blow BASE tmax [allroots]
// BASE: C5 | wagner | petersen | clebsch | c20 | grotzsch
#include "tf.h"
#include <time.h>
static int BN; static u64 BADJ[64];
static void set_edge(int a,int b){BADJ[a]|=1ULL<<b;BADJ[b]|=1ULL<<a;}
static void use_base(void){N=BN;ALL=(1ULL<<N)-1;for(int i=0;i<N;i++)ADJ[i]=BADJ[i];}
static int maxi[65]; // max non-leaves for given number of leaves, over induced trees with >=3 vertices; -1 if none
static int col3_rec(int v,int*c){ if(v==BN) return 1; for(int k=0;k<3;k++){int ok=1; for(int u=0;u<v;u++) if(((BADJ[v]>>u)&1)&&c[u]==k){ok=0;break;} if(ok){c[v]=k; if(col3_rec(v+1,c)) return 1;}} return 0;}
int main(int argc,char**argv){
    const char*b=argv[1]; int tmax=atoi(argv[2]); int allroots=argc>3;
    memset(BADJ,0,sizeof BADJ);
    if(!strcmp(b,"C5")){BN=5;for(int i=0;i<5;i++)set_edge(i,(i+1)%5);}
    else if(!strcmp(b,"wagner")){BN=8;for(int i=0;i<8;i++){set_edge(i,(i+1)%8);set_edge(i,(i+4)%8);}}
    else if(!strcmp(b,"petersen")){BN=10;for(int i=0;i<5;i++){set_edge(i,(i+1)%5);set_edge(5+i,5+(i+2)%5);set_edge(i,5+i);}}
    else if(!strcmp(b,"clebsch")){BN=16;for(int x=0;x<16;x++)for(int y=x+1;y<16;y++){int z=x^y; if(z==1||z==2||z==4||z==8||z==15)set_edge(x,y);}}
    else if(!strcmp(b,"c20")){BN=20;int S[3]={2,3,7};for(int i=0;i<20;i++)for(int j=0;j<3;j++)set_edge(i,(i+S[j])%20);}
    else if(!strcmp(b,"grotzsch")){BN=11;for(int i=0;i<5;i++){set_edge(i,(i+1)%5);set_edge(5+i,(i+1)%5);set_edge(5+i,(i+4)%5);set_edge(10,5+i);}}
    else {fprintf(stderr,"unknown\n");return 1;}
    use_base();
    int dmin=99,dmax=0; for(int i=0;i<N;i++){int d=POP(ADJ[i]); if(d<dmin)dmin=d; if(d>dmax)dmax=d;}
    int kB=kappa(), aB=alpha(); int c[64]; int col3=col3_rec(0,c);
    printf("base %s: n=%d deg=%d..%d tf=%d bip=%d kappa=%d alpha=%d 3-colourable=%d\n",b,N,dmin,dmax,trianglefree(),bipartite(),kB,aB,col3);
    for(int l=0;l<=64;l++)maxi[l]=-1;
    long long ntrees=0;
    for(u64 S=1;S<=ALL;S++){ int k=POP(S); if(k>=3){ long e=0; int leaves=0; for(u64 q=S;q;q&=q-1){int d=POP(ADJ[LOW(q)]&S); e+=d; if(d==1)leaves++;}
            if(e/2==k-1 && connected_mask(S)){ ntrees++; if(k-leaves>maxi[leaves]) maxi[leaves]=k-leaves; } }
        if(S==ALL)break; }
    printf("  induced trees with >=3 vertices: %lld; profile leaves->max non-leaves:",ntrees);
    for(int l=0;l<=64;l++) if(maxi[l]>=0) printf(" %d->%d",l,maxi[l]); printf("\n");
    for(int t=1;t<=tmax;t++){
        int pred = 1+t; for(int l=0;l<=64;l++) if(maxi[l]>=0 && maxi[l]+t*l>pred) pred=maxi[l]+t*l;
        int bn=BN*t;
        printf("  t=%d: lemma predicts tree=%d alpha=%d kappa=%d; hypothesis(tree<=kappa+2): %s\n",t,pred,t*aB,t*kB,pred<=t*kB+2?"yes":"no");
        if(bn<=64 && (t<=3)){
            N=bn; ALL=(bn==64)?~0ULL:((1ULL<<bn)-1); for(int i=0;i<bn;i++)ADJ[i]=0;
            for(int u=0;u<BN;u++)for(int v=0;v<BN;v++) if((BADJ[u]>>v)&1) for(int i=0;i<t;i++)for(int j=0;j<t;j++) ADJ[u*t+i]|=1ULL<<(v*t+j);
            clock_t c0=clock();
            int k=kappa(), a=alpha(); int tr=tree_search(0, allroots?ALL:1ULL);
            int ex=tree_search(tr+1, ALL);
            printf("       direct (n=%d, roots=%s): tree=%d alpha=%d kappa=%d  [allroots-check no tree of size %d: %s] %.1fs %s\n",bn,allroots?"all":"0",tr,a,k,tr+1,ex?"FAIL":"ok",
               (double)(clock()-c0)/CLOCKS_PER_SEC, (tr==pred&&a==t*aB&&k==t*kB)?"MATCH":"MISMATCH");
            fflush(stdout);
        }
    }
    return 0;
}
