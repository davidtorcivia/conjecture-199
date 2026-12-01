// Test P2: for every connected non-complete graph G with t = tree(G), m = max(1,t-2), and EVERY start vertex s:
// is there a spanning walk from s visiting s at most cap(s) times and every other vertex at most m times?
// MODE 0: cap(s) = alpha(G[N(s)])      MODE 1: cap(s) = m+1      MODE 2: cap(s) = min(m+1, alpha(G[N(s)]))
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n,m,root,capr; static unsigned adj[16]; static long pw[16]; static unsigned char *memo; static long memosz=0;
static int conn(unsigned mask){ if(!mask) return 1; unsigned seen=mask&-mask, fr=seen; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&mask&~seen; seen|=nb; fr|=nb; } return seen==mask; }
static int base;
static int dfs(int v,long code,int covered){ if(covered==n) return 1; long key=code*n+v; if(memo[key]) return 0; memo[key]=1; unsigned nb=adj[v];
    while(nb){ int w=__builtin_ctz(nb); nb&=nb-1; int c=(code/pw[w])%base; if(c>=(w==root?capr:m)) continue; if(dfs(w,code+pw[w],covered+(c==0))) return 1; } return 0; }
int main(int argc,char**argv){ int mode=atoi(argv[1]); char line[64]; long total=0,bad=0,pairs=0;
  while(fgets(line,64,stdin)){ n=line[0]-63; memset(adj,0,sizeof adj); int k=0;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int b=(line[1+k/6]-63)>>(5-k%6)&1; k++; if(b){adj[i]|=1u<<j; adj[j]|=1u<<i;} }
    unsigned full=(1u<<n)-1; int e2=0; for(int i=0;i<n;i++) e2+=__builtin_popcount(adj[i]); if(e2==n*(n-1)) continue; total++;
    int tr=1; for(unsigned S=1;S<=full;S++){ int sz=__builtin_popcount(S); if(sz<=tr) continue; int ee=0; unsigned t=S; while(t){int v=__builtin_ctz(t); t&=t-1; ee+=__builtin_popcount(adj[v]&S);} if(ee==2*(sz-1)&&conn(S)) tr=sz; }
    m=tr-2; if(m<1) m=1; base=m+2; pw[0]=1; for(int i=1;i<=n;i++) pw[i]=pw[i-1]*base; long need=pw[n]*n; if(need>memosz){ free(memo); memo=malloc(need); memosz=need; }
    for(int s=0;s<n;s++){ int al=0; for(unsigned S=adj[s];S;S=(S-1)&adj[s]){ int sz=__builtin_popcount(S); if(sz<=al) continue; int ok=1; unsigned t=S; while(t){int v=__builtin_ctz(t); t&=t-1; if(adj[v]&S){ok=0;break;}} if(ok) al=sz; }
      capr = mode==0?al : mode==1?m+1 : (al<m+1?al:m+1); if(capr>m+1) capr=m+1;
      memset(memo,0,need); root=s; pairs++; if(!dfs(s,pw[s],1)){ bad++; if(bad<=6) printf("FAIL n=%d tree=%d m=%d start=%d alphaN=%d cap=%d  %s",n,tr,m,s,al,capr,line); } } }
  printf("mode %d: graphs %ld, (graph,start) pairs %ld, failures %ld\n",mode,total,pairs,bad); return 0; }
