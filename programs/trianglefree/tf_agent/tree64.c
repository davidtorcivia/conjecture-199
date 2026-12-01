// tree64.c: generic (n<=64) exhaustive search for an induced tree on `target` vertices; edge list on stdin ("n" then pairs).
// Enumerates induced trees by leaf-addition from every root (with root exclusion); no symmetry assumptions.
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64;
static int n,target; static u64 adj[64]; static long nodes; static u64 found;
static int trec(u64 T,u64 once,u64 twice,u64 excl,int size){
  nodes++;
  if(size>=target){ found=T; return 1; }
  u64 cand=once&~twice&~T&~excl; u64 ex=excl;
  while(cand){ int v=__builtin_ctzll(cand); cand&=cand-1; u64 a=adj[v];
    if(trec(T|(1ULL<<v),once|a,twice|(once&a),ex,size+1)) return 1; ex|=1ULL<<v; }
  return 0;
}
int main(int argc,char**argv){ target=atoi(argv[1]); if(scanf("%d",&n)!=1) return 1; int a,b; while(scanf("%d %d",&a,&b)==2){ adj[a]|=1ULL<<b; adj[b]|=1ULL<<a; }
  u64 ex=0; int r=0; for(int i=0;i<n&&!r;i++){ r=trec(1ULL<<i,adj[i],0,ex,1); ex|=1ULL<<i; }
  if(r){ printf("n=%d: induced tree on %d vertices EXISTS:",n,target); for(int v=0;v<n;v++) if((found>>v)&1) printf(" %d",v); printf("\n"); }
  else printf("n=%d: NO induced tree on %d vertices (exhaustive, %ld search nodes)\n",n,target,nodes);
  return 0; }
