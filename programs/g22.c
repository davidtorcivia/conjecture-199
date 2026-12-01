#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 22
static unsigned adj[N]; static unsigned full=(1u<<N)-1;
static void add(int a,int b){adj[a]|=1u<<b; adj[b]|=1u<<a;}
static int conn(unsigned mask){ if(!mask) return 0; unsigned start=mask&-mask, seen=start, fr=start; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&mask&~seen; seen|=nb; fr|=nb;} return seen==mask; }
int main(){ /* S=0..5, K=6..9, u=10, D=11..21 */
  for(int a=0;a<10;a++) for(int b=a+1;b<10;b++) add(a,b);
  for(int s=0;s<6;s++) add(10,s);
  for(int k=6;k<10;k++) for(int d=11;d<22;d++) add(k,d);
  int col[11]={0};
  for(int i=0;i<6;i++) for(int j=0;j<6;j++){ int d=(2*i+j)%11; add(i,11+d); col[d]++; }
  printf("S-degrees of D:"); for(int d=0;d<11;d++) printf(" %d",col[d]); printf("\n");
  int mindeg=N; for(int v=0;v<N;v++){int c=__builtin_popcount(adj[v]); if(c<mindeg) mindeg=c;} printf("min degree %d\n",mindeg);
  /* kappa: check all subsets of size <=6 */
  int kappa=N-1; long ncuts=0; unsigned cut0=0;
  for(unsigned m=0;m<=full;m++){ int c=__builtin_popcount(m); if(c>6) continue; if(c>kappa) continue; if(!conn(full&~m)){ if(c<kappa){kappa=c; ncuts=0;} ncuts++; cut0=m; } }
  printf("kappa %d  number of minimum cuts %ld  (last cut mask %x)\n",kappa,ncuts,cut0);
  /* non-traceable certificate: independent set {u} U D has 12 vertices, the other 10 vertices; 12 > 10+1 */
  unsigned I=(1u<<10); for(int d=11;d<22;d++) I|=1u<<d; int indep=1; for(int v=0;v<N;v++) if(I>>v&1) if(adj[v]&I) indep=0;
  printf("independent set of size %d vs %d other vertices: %s\n",__builtin_popcount(I),N-__builtin_popcount(I),indep?"independent => no Hamiltonian path":"NOT independent");
  /* trees */
  unsigned char *ist=malloc(1u<<N); int tree=0;
  for(unsigned m=1;m<=full;m++){ int c=__builtin_popcount(m); int e=0; unsigned mm=m; while(mm){int v=__builtin_ctz(mm); mm&=mm-1; e+=__builtin_popcount(adj[v]&m);} ist[m]=(e==2*(c-1))&&conn(m); if(ist[m]&&c>tree) tree=c; }
  printf("tree(G) %d   kappa+2 = %d\n",tree,kappa+2);
  unsigned Sm=cut0; unsigned allowed=full&~Sm; int best=0;
  for(int x=0;x<N;x++) if(Sm>>x&1){ int bx=0; for(unsigned sub=allowed;;sub=(sub-1)&allowed){ unsigned W=sub|(1u<<x); if(ist[W]){int c=__builtin_popcount(W); if(c>bx) bx=c;} if(!sub) break; } printf("  root %d: T_S = %d\n",x,bx); if(bx>best) best=bx; }
  printf("max over roots %d  vs kappa+3 = %d  => %s\n",best,kappa+3,best>=kappa+3?"witness exists":"NO WITNESS in the unique minimum cut");
  return 0; }
