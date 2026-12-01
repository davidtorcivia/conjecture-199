// Leaf-version test:  is  minleaves(G) <= max(2, tree(G) - kappa(G))  for every connected graph?
// (l = 2 is Conjecture 199; this is the analogue of Win's theorem "alpha <= kappa + l - 1 => spanning tree with <= l leaves".)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n; static unsigned adj[16];
static int conn(unsigned mask){ if(!mask) return 1; unsigned seen=mask&-mask, fr=seen; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&mask&~seen; seen|=nb; fr|=nb; } return seen==mask; }
static unsigned short pe[1<<11];      // pe[Q] = set of vertices v such that G[Q] has a Hamiltonian path ending at v
static unsigned char g[1<<11];
int main(){
    char line[64]; long total=0,bad=0,tight=0; long hist[16]={0};
    while(fgets(line,64,stdin)){
        n=line[0]-63; memset(adj,0,sizeof adj); int k=0;
        for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int b=(line[1+k/6]-63)>>(5-k%6)&1; k++; if(b){adj[i]|=1u<<j; adj[j]|=1u<<i;} }
        total++; unsigned full=(1u<<n)-1;
        int e2=0; for(int i=0;i<n;i++) e2+=__builtin_popcount(adj[i]);
        int kap=n-1;
        if(e2!=n*(n-1)){ kap=n; for(unsigned S=0;S<=full;S++){ int sz=__builtin_popcount(S); if(sz>=kap||sz>n-2) continue; if(!conn(full&~S)) kap=sz; } }
        int tr=1;
        for(unsigned S=1;S<=full;S++){ int sz=__builtin_popcount(S); if(sz<=tr) continue; int ee=0; unsigned t=S; while(t){int v=__builtin_ctz(t); t&=t-1; ee+=__builtin_popcount(adj[v]&S);} if(ee==2*(sz-1)&&conn(S)) tr=sz; }
        for(unsigned Q=1;Q<=full;Q++){ if(!(Q&(Q-1))){ pe[Q]=Q; continue; } unsigned r=0,t=Q; while(t){ int v=__builtin_ctz(t); t&=t-1; if(pe[Q&~(1u<<v)]&adj[v]) r|=1u<<v; } pe[Q]=r; }
        // g[S] = min leaves of a tree with vertex set S: a path (2 leaves, or 1 if single vertex counted as 2) plus pendant paths
        for(unsigned S=1;S<=full;S++){
            int best=pe[S]?2:99;
            if(best>2){
                // S = S' + Q, Q a path with an end adjacent to S'
                for(unsigned Q=(S-1)&S;Q;Q=(Q-1)&S){ unsigned Sp=S&~Q; if(g[Sp]+1>=best) continue; if(!pe[Q]) continue;
                    unsigned nbS=0,t=Sp; while(t){ int v=__builtin_ctz(t); t&=t-1; nbS|=adj[v]; }
                    if(pe[Q]&nbS){ best=g[Sp]+1; if(best==3) break; } }
            }
            g[S]=best;
        }
        int ml=g[full], pred=tr-kap; if(pred<2) pred=2;
        if(ml>pred){ bad++; if(bad<=20) printf("VIOLATION n=%d kappa=%d tree=%d minleaves=%d predicted<=%d  %s",n,kap,tr,ml,pred,line); }
        if(ml==pred&&pred>=3) tight++;
        hist[ml<15?ml:15]++;
    }
    printf("graphs %ld, violations %ld, tight with l>=3: %ld; min-leaf histogram:",total,bad,tight); for(int i=2;i<10;i++) printf(" %d:%ld",i,hist[i]); printf("\n");
    return 0;
}
