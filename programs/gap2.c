// For connected NON-traceable graphs: sc(G) = max_S (c(G-S) - |S|)  (sc >= 2 is the toughness obstruction to a Hamiltonian path).
// Record, for graphs with sc <= 1 ("tough but not traceable"), the minimum of tree(G) - kappa(G), with examples.
#include <stdio.h>
#include <string.h>
long *csp; static int n; static unsigned adj[16];
static int comps(unsigned mask){ int c=0; while(mask){ unsigned seen=mask&-mask, fr=seen; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&mask&~seen; seen|=nb; fr|=nb; } mask&=~seen; c++; } return c; }
static unsigned short pe[1<<11];
int main(){ char line[64]; long total=0,nt=0,tough=0; static long hist[2][16]; int mn=99; char ex[8][32]; int nex=0;
  while(fgets(line,64,stdin)){ n=line[0]-63; memset(adj,0,sizeof adj); int k=0;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int b=(line[1+k/6]-63)>>(5-k%6)&1; k++; if(b){adj[i]|=1u<<j; adj[j]|=1u<<i;} }
    unsigned full=(1u<<n)-1; total++;
    for(unsigned Q=1;Q<=full;Q++){ if(!(Q&(Q-1))){ pe[Q]=Q; continue; } unsigned r=0,t=Q; while(t){ int v=__builtin_ctz(t); t&=t-1; if(pe[Q&~(1u<<v)]&adj[v]) r|=1u<<v; } pe[Q]=r; }
    if(pe[full]) continue; nt++;
    int kap=n, sc=-99; for(unsigned S=0;S<full;S++){ int c=comps(full&~S), sz=__builtin_popcount(S); if(c>1&&sz<kap) kap=sz; if(c-sz>sc) sc=c-sz; }
    int tr=1; for(unsigned S=1;S<=full;S++){ int sz=__builtin_popcount(S); if(sz<=tr) continue; int ee=0; unsigned t=S; while(t){int v=__builtin_ctz(t); t&=t-1; ee+=__builtin_popcount(adj[v]&S);} if(ee==2*(sz-1)&&comps(S)==1) tr=sz; }
    int g=tr-kap; hist[sc<=1][g<15?g:15]++;
    if(sc<=1&&g==3){ // split test (Hammer-Simeone): sort degrees desc, m=max{i: d_i>=i-1}; split iff sum_{i<=m} d_i = m(m-1)+sum_{i>m} d_i
      int d[16]; for(int i=0;i<n;i++) d[i]=__builtin_popcount(adj[i]); for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) if(d[j]>d[i]){int t=d[i];d[i]=d[j];d[j]=t;}
      int m=0; for(int i=1;i<=n;i++) if(d[i-1]>=i-1) m=i; int a=0,b=0; for(int i=0;i<m;i++) a+=d[i]; for(int i=m;i<n;i++) b+=d[i];
      int issplit=(a==m*(m-1)+b); static long cs[2][8]; cs[issplit][kap<7?kap:7]++; if(!issplit) { static int shown=0; if(shown<6){ shown++; fprintf(stderr,"NONSPLIT sharp tough: kappa=%d tree=%d %s",kap,tr,line);} }
      if(0) printf("%ld",cs[0][0]); extern long *csp; csp=&cs[0][0]; }
    if(sc<=1){ tough++; if(g<mn){ mn=g; nex=0; } if(g==mn&&nex<4){ strncpy(ex[nex],line,31); ex[nex][strcspn(ex[nex],"\n")]=0; nex++; } }
  }
  printf("graphs %ld non-traceable %ld tough-nontraceable(sc<=1) %ld min(tree-kappa) among them %d ex:",total,nt,tough,mn); for(int i=0;i<nex;i++) printf(" %s",ex[i]); printf("\n");
  printf("  tree-kappa histogram, sc>=2:"); for(int g=2;g<10;g++) printf(" %d:%ld",g,hist[0][g]); printf("\n  tree-kappa histogram, sc<=1:"); for(int g=2;g<10;g++) printf(" %d:%ld",g,hist[1][g]); printf("\n"); if(csp){ printf("  sharp tough (sc<=1, tree=kappa+3): non-split by kappa:"); for(int k=1;k<8;k++) printf(" %d:%ld",k,csp[k]); printf(" | split by kappa:"); for(int k=1;k<8;k++) printf(" %d:%ld",k,csp[8+k]); printf("\n"); } return 0; }
