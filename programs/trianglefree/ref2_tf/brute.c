// Independent brute-force checks (subset enumeration).
// mode r: random-graph cross-validation of tree_search/kappa/alpha against brute force.
// mode g25: G25 kappa (all sets of size<=7) and tree (all 11-subsets; count 10-subsets).
#include "tf.h"
static int is_tree_set(u64 S){ int k=POP(S); long e=0; for(u64 q=S;q;q&=q-1) e+=POP(ADJ[LOW(q)]&S); return e/2==k-1 && connected_mask(S);}
static int brute_tree(void){ int best=0; for(u64 S=1;S<=ALL;S++){ int k=POP(S); if(k>best && is_tree_set(S)) best=k; if(S==ALL)break;} return best;}
static int brute_alpha(void){ int best=0; for(u64 S=1;S<=ALL;S++){int k=POP(S); if(k>best){int ok=1; for(u64 q=S;q;q&=q-1) if(ADJ[LOW(q)]&S){ok=0;break;} if(ok)best=k;} if(S==ALL)break;} return best;}
static int brute_kappa(void){ // smallest S with G-S disconnected (|G-S|>=2), else n-1
    int best=N-1; for(u64 S=0;S<=ALL;S++){int k=POP(S); if(k<best && N-k>=2 && !connected_mask(ALL&~S)) best=k; if(S==ALL)break;} return best;}
// combinations of size k from n via recursion
static long long cntT; static int target;
static void comb(int start,int left,u64 S,int mode){
    if(!left){ if(mode==0){ if(is_tree_set(S)) cntT++; } else { if(!connected_mask(ALL&~S)) cntT++; } return; }
    for(int v=start; v<=N-left; v++) comb(v+1,left-1,S|(1ULL<<v),mode);
}
int main(int argc,char**argv){
    if(argv[1][0]=='r'){ srand(atoi(argv[2])); int bad=0;
        for(int it=0;it<3000;it++){ int n=4+rand()%11; N=n; ALL=(1ULL<<n)-1; for(int i=0;i<n;i++)ADJ[i]=0;
            int p=rand()%100; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(rand()%100<p){ADJ[i]|=1ULL<<j;ADJ[j]|=1ULL<<i;}
            if(!connected_mask(ALL)) continue;
            int t1=tree_search(0,ALL), t2=brute_tree(); int a1=alpha(),a2=brute_alpha(); int k1=kappa(),k2=brute_kappa();
            int e1 = tree_search(t2,ALL), e2 = tree_search(t2+1,ALL);
            if(t1!=t2||a1!=a2||k1!=k2||!e1||e2){bad++; printf("MISMATCH n=%d tree %d/%d alpha %d/%d kappa %d/%d\n",n,t1,t2,a1,a2,k1,k2);} }
        printf("random cross-check done, mismatches=%d\n",bad); return 0; }
    // g25
    int S[8]={2,-2,3,-3,7,-7,8,-8}; circulant(25,S,8);
    for(int k=1;k<=8;k++){ cntT=0; comb(0,k,0,1); printf("separating sets of size %d: %lld\n",k,cntT); fflush(stdout);}
    for(int k=10;k<=12;k++){ cntT=0; comb(0,k,0,0); printf("induced trees on %d vertices: %lld\n",k,cntT); fflush(stdout);}
    return 0;
}
