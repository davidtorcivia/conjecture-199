// Path-cover family test:  is  pc(G) <= max(1, tree(G) - kappa(G) - 1)  for every connected graph G?
// (pc = minimum number of vertex-disjoint paths covering V; the case "= 1" is Conjecture 199.)
#include <stdio.h>
#include <string.h>
static int n; static unsigned adj[16];
static int conn(unsigned mask){ if(!mask) return 1; unsigned seen=mask&-mask, fr=seen; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&mask&~seen; seen|=nb; fr|=nb; } return seen==mask; }
static unsigned short pe[1<<11]; static unsigned char f[1<<11];
int main(){ char line[64]; long total=0,bad=0; static long tab[12][12]; static long tight[12];
  while(fgets(line,64,stdin)){ n=line[0]-63; memset(adj,0,sizeof adj); int k=0;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int b=(line[1+k/6]-63)>>(5-k%6)&1; k++; if(b){adj[i]|=1u<<j; adj[j]|=1u<<i;} }
    unsigned full=(1u<<n)-1; total++;
    for(unsigned Q=1;Q<=full;Q++){ if(!(Q&(Q-1))){ pe[Q]=Q; continue; } unsigned r=0,t=Q; while(t){ int v=__builtin_ctz(t); t&=t-1; if(pe[Q&~(1u<<v)]&adj[v]) r|=1u<<v; } pe[Q]=r; }
    int pc;
    if(pe[full]) pc=1; else {
      f[0]=0;
      for(unsigned S=1;S<=full;S++){ if(pe[S]){ f[S]=1; continue; } unsigned low=S&-S, rest=S^low; int best=99;
        for(unsigned Q=rest;;Q=(Q-1)&rest){ unsigned P=Q|low; if(pe[P]){ int v=f[S^P]+1; if(v<best){ best=v; if(best==2) break; } } if(!Q) break; }
        f[S]=best; }
      pc=f[full]; }
    int e2=0; for(int i=0;i<n;i++) e2+=__builtin_popcount(adj[i]);
    int kap=n-1; if(e2!=n*(n-1)){ kap=n; for(unsigned S=0;S<full;S++){ int sz=__builtin_popcount(S); if(sz>=kap||sz>n-2) continue; if(!conn(full&~S)) kap=sz; } }
    int tr=1; for(unsigned S=1;S<=full;S++){ int sz=__builtin_popcount(S); if(sz<=tr) continue; int ee=0; unsigned t=S; while(t){int v=__builtin_ctz(t); t&=t-1; ee+=__builtin_popcount(adj[v]&S);} if(ee==2*(sz-1)&&conn(S)) tr=sz; }
    int pred=tr-kap-1; if(pred<1) pred=1;
    if(pc>pred){ bad++; if(bad<=8) printf("VIOLATION n=%d kappa=%d tree=%d pc=%d predicted<=%d  %s",n,kap,tr,pc,pred,line); }
    if(pc==pred&&pc>=2) tight[pc]++;
    tab[pc<11?pc:11][pred<11?pred:11]++;
  }
  printf("graphs %ld, violations %ld; tight with pc>=2:",total,bad); for(int i=2;i<7;i++) printf(" pc=%d:%ld",i,tight[i]); printf("\n"); return 0; }
