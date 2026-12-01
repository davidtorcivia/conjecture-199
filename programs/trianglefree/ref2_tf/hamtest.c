// Test Lemma tf-H on spanning subgraphs of C_m[t].
// usage: hamtest m t mode(0=exhaustive,1=random) samples seed [relax]
// relax=1: drop the +1 strengthening between V1 and V2 (to see whether it is needed)
#include "tf.h"
static int M_, T_;
static int hamfound; static long long steps;
static void dfs(int v,u64 vis,int cnt){
    if(hamfound) return; steps++;
    if(cnt==N){ if(ADJ[v]&1ULL) hamfound=1; return; }
    for(u64 a=ADJ[v]&~vis;a;a&=a-1){ dfs(LOW(a),vis|(1ULL<<LOW(a)),cnt+1); if(hamfound)return; }
}
static int ham(void){ hamfound=0; steps=0; dfs(0,1ULL,1); return hamfound; }
// all bipartite t x t graphs (as t*t bit masks) with min degree >= d on both sides
static int nb[8]; static unsigned *BIP[8]; // BIP[d]
static int list_bip(int t,int d,unsigned **out){
    int cap=1<<(t*t), c=0; unsigned *L=malloc(sizeof(unsigned)*cap);
    for(unsigned g=0; g<(1u<<(t*t)); g++){ int ok=1;
        for(int i=0;i<t&&ok;i++){ int r=0,s=0; for(int j=0;j<t;j++){ r+=(g>>(i*t+j))&1; s+=(g>>(j*t+i))&1; } if(r<d||s<d) ok=0; }
        if(ok) L[c++]=g; }
    *out=L; return c;
}
static unsigned *Lgen,*L12; static int ngen,n12;
static void build(unsigned *choice){
    N=M_*T_; ALL=(1ULL<<N)-1; for(int i=0;i<N;i++)ADJ[i]=0;
    for(int p=0;p<M_;p++){ int q=(p+1)%M_; unsigned g=choice[p];
        for(int i=0;i<T_;i++)for(int j=0;j<T_;j++) if((g>>(i*T_+j))&1){int a=p*T_+i,b=q*T_+j; ADJ[a]|=1ULL<<b; ADJ[b]|=1ULL<<a;} }
}
int main(int argc,char**argv){
    M_=atoi(argv[1]); T_=atoi(argv[2]); int mode=atoi(argv[3]); long samples=atol(argv[4]); srand(atoi(argv[5])); int relax=argc>6?atoi(argv[6]):0;
    int d=(T_+1)/2, d12=relax? d : (T_+2)/2+ (T_%2==0?0:0); // ceil(t/2+1) = floor(t/2)+1
    d12 = relax? d : (T_+1)/2+1;
    ngen=list_bip(T_,d,&Lgen); n12=list_bip(T_,d12,&L12);
    printf("m=%d t=%d: min deg %d on pairs, %d on V1V2; #pair graphs %d, #V1V2 graphs %d\n",M_,T_,d,d12,ngen,n12);
    if(n12==0){printf("hypothesis unsatisfiable (vacuous)\n");return 0;}
    unsigned ch[16]; long tested=0, fails=0;
    if(mode==0){ long tot=n12; for(int p=1;p<M_;p++) tot*=ngen; int idx[16]={0};
        for(long it=0;it<tot;it++){ long r=it; ch[0]=L12[r%n12]; r/=n12; for(int p=1;p<M_;p++){ch[p]=Lgen[r%ngen]; r/=ngen;}
            build(ch); tested++; if(!ham()){fails++; if(fails<5) printf("NON-HAMILTONIAN instance found\n");} } }
    else { for(long s=0;s<samples;s++){ ch[0]=L12[rand()%n12]; for(int p=1;p<M_;p++) ch[p]=Lgen[rand()%ngen]; build(ch); tested++; if(!ham()){fails++; if(fails<5)printf("NON-HAMILTONIAN instance found\n");} } }
    printf("tested %ld, non-Hamiltonian %ld\n",tested,fails);
    return 0;
}
