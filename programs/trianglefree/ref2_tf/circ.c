// circ: all connected non-bipartite triangle-free circulants C_n(S), nmin<=n<=nmax, with tree<=kappa+2.
// One line per multiplier class. Reports kappa, alpha, tree, and the minimum "pair density" for Lemma tf-H
// w.r.t. the blow-up structure is not computed here.
#include "tf.h"
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
int main(int argc,char**argv){
    int nmin=atoi(argv[1]), nmax=atoi(argv[2]);
    for(int n=nmin;n<=nmax;n++){
        int h=n/2; long members=0, big=0;
        for(long mask=1; mask < (1L<<h); mask++){
            // canonical under multipliers: skip if some unit u maps S to a lexicographically smaller mask
            int inS[64]={0}; for(int i=1;i<=h;i++) if(mask>>(i-1)&1){inS[i]=1;inS[n-i]=1;}
            // triangle-free: no a,b in S (with signs) with a+b in S
            int tf=1; for(int a=1;a<n&&tf;a++) if(inS[a]) for(int b=a;b<n;b++) if(inS[b] && inS[(a+b)%n]) {tf=0;break;}
            if(!tf) continue;
            int g=n; for(int i=1;i<=h;i++) if(inS[i]) g=gcd(g,i); if(g!=1) continue;
            int canon=1;
            for(int u=2;u<n&&canon;u++) if(gcd(u,n)==1){ long m2=0; for(int i=1;i<=h;i++) if(inS[i]){int j=(i*u)%n; if(j>h) j=n-j; m2|=1L<<(j-1);} if(m2<mask) canon=0; }
            if(!canon) continue;
            int S[64],ns=0; for(int i=1;i<n;i++) if(inS[i]) S[ns++]=i;
            circulant(n,S,ns);
            if(bipartite()) continue;
            int k=POP(ADJ[0]);
            if(tree_search(k+3,1ULL)) continue;   // tree>=deg+3 >= kappa+3
            int kap=kappa(); if(kap<k && tree_search(kap+3,1ULL)) continue;
            int a=alpha(); int t=tree_search(0,1ULL);
            members++; if(a>=kap+2) big++;
            printf("n=%d S={",n); for(int i=1;i<=h;i++) if(inS[i]) printf("%d,",i); printf("} deg=%d kappa=%d alpha=%d tree=%d%s\n",k,kap,a,t,a>=kap+2?" ALPHA>=KAPPA+2":"");
            fflush(stdout);
        }
        fprintf(stderr,"n=%d members=%ld alpha>=kappa+2: %ld\n",n,members,big);
    }
    return 0;
}
