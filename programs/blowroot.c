// Blow-up test of Conjecture 199.  For a non-complete connected graph G, the lexicographic product G[K_m]
// (every vertex replaced by a clique of size m) has kappa = m*kappa(G) and the same largest induced tree.
// So Conjecture 199 applied to G[K_m] says:  tree(G) <= m*kappa(G)+2  ==>  G[K_m] has a Hamiltonian path,
// i.e. G has a spanning walk visiting every vertex at most m times ("open m-walk").
// For each input graph (graph6 on stdin) with m0 = ceil((tree-2)/kappa) >= 2, test whether an open m0-walk exists.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n; static unsigned adj[16];
static int conn(unsigned mask){ if(!mask) return 1; unsigned seen=mask&-mask, fr=seen; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&mask&~seen; seen|=nb; fr|=nb; } return seen==mask; }
static int m; static long pw[16]; static unsigned char *memo; static long memosz=0;
static int root;
static int dfs(int v,long code,int covered){            // code = sum cnt[u]*pw[u]
    if(covered==n) return 1;
    long key=code*n+v; if(memo[key]) return 0; memo[key]=1;
    unsigned nb=adj[v];
    while(nb){ int w=__builtin_ctz(nb); nb&=nb-1; int c=(code/pw[w])%(m+2); if(c>=m+(w==root)) continue;
        if(dfs(w,code+pw[w],covered+(c==0))) return 1; }
    return 0;
}
int main(int argc,char**argv){
    int mcap=argc>1?atoi(argv[1]):3; char line[64]; long total=0,tested=0,bad=0, bym[8]={0};
    while(fgets(line,64,stdin)){
        n=line[0]-63; memset(adj,0,sizeof adj); int k=0;
        for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int b=(line[1+k/6]-63)>>(5-k%6)&1; k++; if(b){adj[i]|=1u<<j; adj[j]|=1u<<i;} }
        total++; unsigned full=(1u<<n)-1;
        int e2=0; for(int i=0;i<n;i++) e2+=__builtin_popcount(adj[i]);
        if(e2==n*(n-1)) continue;                         // complete graph
        // kappa
        int kap=n;
        for(unsigned S=0;S<=full;S++){ int sz=__builtin_popcount(S); if(sz>=kap||sz>n-2) continue; if(!conn(full&~S)) kap=sz; }
        // largest induced tree
        int tr=1;
        for(unsigned S=1;S<=full;S++){ int sz=__builtin_popcount(S); if(sz<=tr) continue; int ee=0; unsigned t=S; while(t){int v=__builtin_ctz(t); t&=t-1; ee+=__builtin_popcount(adj[v]&S);} if(ee==2*(sz-1)&&conn(S)) tr=sz; }
        int m0=(tr-2+kap-1)/kap; if(m0<1) m0=1;
        if(m0<2||m0>mcap) continue;                       // m0 = 1 is the conjecture on G itself (checked elsewhere)
        m=m0; pw[0]=1; for(int i=1;i<=n;i++) pw[i]=pw[i-1]*(m+2);
        long need=pw[n]*n; if(need>memosz){ free(memo); memo=malloc(need); memosz=need; }
        int ok=1; if(kap!=1) continue;
        for(int s=0;s<n&&ok;s++){ memset(memo,0,need); root=s; ok=dfs(s,pw[s],1); }
        tested++; bym[m0]++;
        if(!ok){ bad++; printf("COUNTEREXAMPLE CANDIDATE n=%d kappa=%d tree=%d m=%d  %s",n,kap,tr,m0,line); fflush(stdout); }
    }
    printf("graphs read %ld, tested (m0>=2) %ld [m=2:%ld m=3:%ld m=4:%ld], with some start vertex lacking a rooted walk: %ld\n",total,tested,bym[2],bym[3],bym[4],bad);
    return 0;
}
