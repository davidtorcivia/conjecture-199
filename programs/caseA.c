// Case (A) test: G connected, NOT traceable, s a vertex with G-s traceable.  Record max of deg(s) - tree(G).
// If deg(s) <= tree(G) - 3 always, case (A) cannot occur in a counterexample (deg(s) >= kappa >= tree-2).
// Also record the same with delta(G) (minimum degree) in place of deg(s), and with kappa.
#include <stdio.h>
#include <string.h>
static int n; static unsigned adj[16];
static int conn(unsigned mask){ if(!mask) return 1; unsigned seen=mask&-mask, fr=seen; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&mask&~seen; seen|=nb; fr|=nb; } return seen==mask; }
static unsigned short pe[1<<11];
static int traceable(unsigned mask){ return pe[mask]!=0; }
int main(){ char line[64]; long total=0,nt=0,pairs=0; int best=-99; char ex[32]=""; long hist[12]={0}; int bestk=-99; char exk[32]="";
  while(fgets(line,64,stdin)){ n=line[0]-63; memset(adj,0,sizeof adj); int k=0;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int b=(line[1+k/6]-63)>>(5-k%6)&1; k++; if(b){adj[i]|=1u<<j; adj[j]|=1u<<i;} }
    unsigned full=(1u<<n)-1; total++;
    for(unsigned Q=1;Q<=full;Q++){ if(!(Q&(Q-1))){ pe[Q]=Q; continue; } unsigned r=0,t=Q; while(t){ int v=__builtin_ctz(t); t&=t-1; if(pe[Q&~(1u<<v)]&adj[v]) r|=1u<<v; } pe[Q]=r; }
    if(traceable(full)) continue; nt++;
    int tr=1; for(unsigned S=1;S<=full;S++){ int sz=__builtin_popcount(S); if(sz<=tr) continue; int ee=0; unsigned t=S; while(t){int v=__builtin_ctz(t); t&=t-1; ee+=__builtin_popcount(adj[v]&S);} if(ee==2*(sz-1)&&conn(S)) tr=sz; }
    int kap=n; for(unsigned S=0;S<full;S++){ int sz=__builtin_popcount(S); if(sz>=kap||sz>n-2) continue; if(!conn(full&~S)) kap=sz; }
    for(int s=0;s<n;s++){ if(!traceable(full&~(1u<<s))) continue; pairs++; int d=__builtin_popcount(adj[s]); int v=d-tr; if(v>best){best=v; strncpy(ex,line,31);} int h=v+11; if(h<0)h=0; if(h>11)h=11; hist[h]++;
        if(kap-tr>bestk){bestk=kap-tr; strncpy(exk,line,31);} }
  }
  printf("graphs %ld, non-traceable %ld, (G,s) pairs with G-s traceable %ld; max deg(s)-tree = %d (example %.*s); max kappa-tree over such G = %d\n",total,nt,pairs,best,(int)strcspn(ex,"\n"),ex,bestk);
  printf("  histogram of deg(s)-tree: "); for(int h=5;h<12;h++) printf("%d:%ld ",h-11,hist[h]); printf("\n"); return 0; }
