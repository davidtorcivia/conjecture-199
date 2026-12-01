// circ2.c nmin nmax [nodelimit] [res mod]: all connected non-bipartite triangle-free circulants C_n(S), one per multiplier class,
// enumerated by DFS over symmetric sum-free sets. Reports those with no induced tree on k+3 vertices (k=|S|; root-0 search is
// exhaustive by vertex-transitivity), then exact kappa (max-flow); member iff no induced tree on kappa+3.
// stdout: one line per member / undecided; graphs appended to file given by env CORPUS (line format).
#include "tfn.h"
static int N,H; static unsigned char inS[MAXN]; static long cnt,kept,undec; static long LIMIT; static FILE*corp;
static int gcd(int a,int b){ return b?gcd(b,a%b):a; }
static int units[MAXN],nu;
static void leaf(void){
  int k=0,g=N; for(int i=1;i<N;i++) if(inS[i]){k++; g=gcd(g,i);} if(k<3||g!=1) return;
  // canonical under multipliers (compare half-masks)
  M m=0; for(int i=1;i<=H;i++) if(inS[i]) m|=B(i-1);
  for(int ui=0;ui<nu;ui++){ int u=units[ui]; M m2=0; for(int i=1;i<=H;i++) if(inS[i]){ int j=(int)(((long)i*u)%N); if(j>H) j=N-j; m2|=B(j-1);} if(m2<m) return; }
  g_clear(N); for(int v=0;v<N;v++) for(int i=1;i<N;i++) if(inS[i]) adj[v]|=B((v+i)%N);
  if(g_bip()) return;
  cnt++;
  int r=g_hastree(k+3,1,LIMIT); if(r==1) return;
  char lab[600]; int p=sprintf(lab,"C%d",N); for(int i=1;i<=H;i++) if(inS[i]) p+=sprintf(lab+p,"_%d",i);
  if(r==2){ undec++; printf("%s n=%d k=%d UNDECIDED(nodelimit)\n",lab,N,k); fflush(stdout); return; }
  int kap=g_kappa(); int member=1; if(kap<k){ member=(g_hastree(kap+3,1,(long)4e18)==0); }
  if(kap<3) member=0;
  if(!member){ printf("%s n=%d k=%d kappa=%d NOTMEMBER(kappa<k)\n",lab,N,k,kap); fflush(stdout); return; }
  kept++; int tr=kap+2; while(tr>1&&g_hastree(tr,1,(long)4e18)!=1) tr--; int al=g_alpha();
  printf("%s n=%d k=%d kappa=%d tree=%d alpha=%d a-k=%d n/k=%.3f\n",lab,N,k,kap,tr,al,al-kap,(double)N/kap); fflush(stdout);
  if(corp){ g_writeline(corp,lab); fflush(corp); }
}
static long RES=0,MOD=1,leafid=0;
static void dfs(int i){
  if(i>H){ leaf(); return; }
  // exclude i
  dfs(i+1);
  // include i if sum-free is preserved
  if(3*i%N==0) return; if(N%2==0&&i==H){ /* involution n/2: i+i=0 not in S, fine */ }
  int ok=1; inS[i]=1; inS[N-i]=1;
  for(int a=1;a<N&&ok;a++) if(inS[a]){ if(inS[(a+i)%N]) ok=0; }
  if(ok) dfs(i+1);
  inS[i]=0; inS[N-i]=0;
}
int main(int argc,char**argv){ int n0=atoi(argv[1]),n1=atoi(argv[2]); LIMIT=argc>3?atol(argv[3]):(long)4e18; char*cf=getenv("CORPUS"); corp=cf?fopen(cf,"a"):NULL;
  for(N=n0;N<=n1;N++){ H=N/2; nu=0; for(int u=2;u<N;u++) if(gcd(u,N)==1) units[nu++]=u; memset(inS,0,sizeof inS); cnt=kept=undec=0; dfs(1);
    fprintf(stderr,"n=%d: %ld circulants tested, %ld members, %ld undecided\n",N,cnt,kept,undec); fflush(stderr); }
  return 0; }
