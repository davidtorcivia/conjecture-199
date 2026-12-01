// cay.c a b c : all Cayley graphs on Z_a x Z_b x Z_c (n = abc <= 64) with symmetric sum-free connection set S,
// connected, non-bipartite, degree k>=3: keep those with no induced tree on k+3 vertices; print k, alpha, S.
// (No isomorph rejection: the same graph may be printed several times.)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
static int n,k,A,B,C; static u64 adj[64]; static int target;
static int add(int x,int y){ int xa=x/(B*C), xb=(x/C)%B, xc=x%C, ya=y/(B*C), yb=(y/C)%B, yc=y%C; return ((xa+ya)%A)*B*C+((xb+yb)%B)*C+(xc+yc)%C; }
static int neg(int x){ int xa=x/(B*C), xb=(x/C)%B, xc=x%C; return ((A-xa)%A)*B*C+((B-xb)%B)*C+(C-xc)%C; }
static int trec(u64 T,u64 once,u64 twice,u64 excl,int size){
  if(size>=target) return 1;
  u64 cand=once&~twice&~T&~excl; u64 ex=excl;
  while(cand){ int v=__builtin_ctzll(cand); cand&=cand-1; u64 a=adj[v];
    if(trec(T|(1ULL<<v),once|a,twice|(once&a),ex,size+1)) return 1; ex|=1ULL<<v; }
  return 0; }
static int amax;
static void arec(u64 cand,int size){
  if(size+__builtin_popcountll(cand)<=amax) return;
  if(!cand){ amax=size; return; }
  int bv=-1,bd=-1; u64 c=cand; while(c){int v=__builtin_ctzll(c); c&=c-1; int d=__builtin_popcountll(adj[v]&cand); if(d>bd){bd=d;bv=v;}}
  if(bd==0){ amax=size+__builtin_popcountll(cand); return; }
  arec(cand&~((1ULL<<bv)|adj[bv]),size+1); arec(cand&~(1ULL<<bv),size); }
int main(int argc,char**argv){ A=atoi(argv[1]); B=atoi(argv[2]); C=atoi(argv[3]); n=A*B*C;
  int rep[64],nr=0; for(int x=1;x<n;x++) if(neg(x)>=x) rep[nr++]=x;
  u64 full=(n==64)?~0ULL:((1ULL<<n)-1); long tested=0,kept=0,cex=0;
  for(u64 m=1;m<(1ULL<<nr);m++){
    u64 S=0; for(int i=0;i<nr;i++) if((m>>i)&1){ S|=1ULL<<rep[i]; S|=1ULL<<neg(rep[i]); }
    k=__builtin_popcountll(S); if(k<3) continue;
    int ok=1; for(int x=1;x<n&&ok;x++) if((S>>x)&1) for(int y=x;y<n;y++) if(((S>>y)&1)&&((S>>add(x,y))&1)){ok=0;break;}
    if(!ok) continue;
    for(int v=0;v<n;v++){ adj[v]=0; for(int x=1;x<n;x++) if((S>>x)&1) adj[v]|=1ULL<<add(v,x); }
    // connected and non-bipartite: BFS 2-colouring from 0
    int col[64]; memset(col,-1,sizeof col); int st[64],sp=0,bip=1,seen=1; col[0]=0; st[sp++]=0;
    while(sp){ int v=st[--sp]; u64 a=adj[v]; while(a){int w=__builtin_ctzll(a); a&=a-1; if(col[w]<0){col[w]=1-col[v]; st[sp++]=w; seen++;} else if(col[w]==col[v]) bip=0; } }
    if(seen<n||bip) continue;
    tested++; target=k+3; if(trec(1ULL,adj[0],0,0,1)) continue;
    amax=0; arec(full,0); kept++; if(amax>=k+2) cex++;
    if(amax>=k+2){ printf("Z%dxZ%dxZ%d n=%d k=%d alpha=%d COUNTEREXAMPLE(delta-version) S=",A,B,C,n,k,amax); for(int x=1;x<n;x++) if((S>>x)&1) printf("%d,",x); printf("\n"); fflush(stdout); }
  }
  printf("Z%dxZ%dxZ%d n=%d: %ld connected non-bipartite triangle-free Cayley graphs tested, %ld with tree<=k+2, %ld of them with alpha>=k+2\n",A,B,C,n,tested,kept,cex); return 0; }
