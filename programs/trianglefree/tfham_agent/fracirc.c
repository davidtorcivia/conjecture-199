// fracirc.c nmin nmax t [nodelimit]: circulants C_n(S) (connected, non-bipartite, triangle-free, one per multiplier class) whose
// balanced blow-up C_n(S)[t] is a TFN class member:  kappa(B[t]) = t*kappa(B) (twins argument) and
// tree(B[t]) = max_T (#internal + t*#leaves) <= t*kappa(B)+2.   Root-0 search is exhaustive by vertex-transitivity.
#include "wtree.h"
static int N,H,TT; static unsigned char inS[MAXN]; static long cnt,kept,undec; static long LIMIT; static FILE*corp;
static int gcd(int a,int b){ return b?gcd(b,a%b):a; }
static int units[MAXN],nu;
static void leaf(void){
  int k=0,g=N; for(int i=1;i<N;i++) if(inS[i]){k++; g=gcd(g,i);} if(k<3||g!=1) return;
  M m=0; for(int i=1;i<=H;i++) if(inS[i]) m|=B(i-1);
  for(int ui=0;ui<nu;ui++){ int u=units[ui]; M m2=0; for(int i=1;i<=H;i++) if(inS[i]){ int j=(int)(((long)i*u)%N); if(j>H) j=N-j; m2|=B(j-1);} if(m2<m) return; }
  g_clear(N); for(int v=0;v<N;v++) for(int i=1;i<N;i++) if(inS[i]) adj[v]|=B((v+i)%N);
  if(g_bip()) return;
  cnt++; for(int v=0;v<N;v++) wv[v]=TT;
  int r=g_wtree(TT*k+3,1,LIMIT); if(r==1) return;
  char lab[600]; int p=sprintf(lab,"C%d",N); for(int i=1;i<=H;i++) if(inS[i]) p+=sprintf(lab+p,"_%d",i);
  if(r==2){ undec++; printf("%s n=%d k=%d t=%d UNDECIDED(nodelimit)\n",lab,N,k,TT); fflush(stdout); return; }
  int kap=g_kappa(); if(kap<k){ r=g_wtree(TT*kap+3,1,(long)4e18); if(r==1){ printf("%s n=%d k=%d kappaB=%d t=%d NOTMEMBER(kappa<k)\n",lab,N,k,kap,TT); return; } }
  int tr=TT*kap+2; while(tr>1&&g_wtree(tr,1,(long)4e18)!=1) tr--; int al=g_alpha(); int self=(g_hastree(kap+3,1,(long)4e18)==0);
  kept++; printf("%s n=%d k=%d kappaB=%d t=%d tree(B[t])=%d kappa(B[t])=%d alpha(B)=%d a-k(B)=%d n/k=%.3f B_itself_member=%d\n",lab,N,k,kap,TT,tr,TT*kap,al,al-kap,(double)N/kap,self); fflush(stdout);
  if(corp){ g_writeline(corp,lab); fflush(corp); }
}
static void dfs(int i){
  if(i>H){ leaf(); return; }
  dfs(i+1);
  if(3*i%N==0) return;
  int ok=1; inS[i]=1; inS[N-i]=1;
  for(int a=1;a<N&&ok;a++) if(inS[a]){ if(inS[(a+i)%N]) ok=0; }
  if(ok) dfs(i+1);
  inS[i]=0; inS[N-i]=0;
}
int main(int argc,char**argv){ int n0=atoi(argv[1]),n1=atoi(argv[2]); TT=atoi(argv[3]); LIMIT=argc>4?atol(argv[4]):(long)4e18; char*cf=getenv("CORPUS"); corp=cf?fopen(cf,"a"):NULL;
  for(N=n0;N<=n1;N++){ H=N/2; nu=0; for(int u=2;u<N;u++) if(gcd(u,N)==1) units[nu++]=u; memset(inS,0,sizeof inS); cnt=kept=undec=0; dfs(1);
    fprintf(stderr,"n=%d t=%d: %ld circulants tested, %ld with B[t] in class, %ld undecided\n",N,TT,cnt,kept,undec); fflush(stderr); }
  return 0; }
