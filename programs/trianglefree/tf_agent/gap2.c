// gap2.c: connected triangle-free graphs from geng. For non-bipartite (or bipartite if arg2=1) graphs, compute alpha, then search for an induced tree
// of size alpha+1+extra. Print graphs where none exists (i.e. tree <= alpha+extra), with exact tree.
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
static int n; static unsigned adj[32]; static int best, target;
static int amax;
static void arec(unsigned cand,int size){
  if(size+__builtin_popcount(cand)<=amax) return;
  if(!cand){ amax=size; return; }
  int bv=-1,bd=-1; unsigned c=cand; while(c){int v=__builtin_ctz(c); c&=c-1; int d=__builtin_popcount(adj[v]&cand); if(d>bd){bd=d;bv=v;}}
  if(bd==0){ amax=size+__builtin_popcount(cand); return; }
  arec(cand&~((1u<<bv)|adj[bv]),size+1);
  arec(cand&~(1u<<bv),size);
}
static int trec(unsigned T,unsigned once,unsigned twice,unsigned excl,int size){
  if(size>best){ best=size; if(best>=target) return 1; }
  unsigned cand=once&~twice&~T&~excl; unsigned ex=excl;
  while(cand){ int v=__builtin_ctz(cand); cand&=cand-1; unsigned a=adj[v];
    if(trec(T|(1u<<v),once|a,twice|(once&a),ex,size+1)) return 1; ex|=1u<<v; }
  return 0;
}
int main(int argc,char**argv){
  char line[256]; long tot=0,bad=0; int extra=argc>1?atoi(argv[1]):0; int keepbip=argc>2?atoi(argv[2]):0;
  while(fgets(line,sizeof line,stdin)){
    n=line[0]-63; int i,j,bit=0; const char*p=line+1; memset(adj,0,sizeof adj);
    for(j=1;j<n;j++) for(i=0;i<j;i++){ int c=p[bit/6]-63; if((c>>(5-bit%6))&1){adj[i]|=1u<<j; adj[j]|=1u<<i;} bit++; }
    int dmin=99,dmax=0; for(i=0;i<n;i++){int d=__builtin_popcount(adj[i]); if(d<dmin)dmin=d; if(d>dmax)dmax=d;}
    int bip=1;
    { int col[32]; for(i=0;i<n;i++) col[i]=-1; int st[32],sp=0; col[0]=0; st[sp++]=0; while(sp&&bip){int v=st[--sp]; unsigned a=adj[v]; while(a){int w=__builtin_ctz(a); a&=a-1; if(col[w]<0){col[w]=1-col[v]; st[sp++]=w;} else if(col[w]==col[v]) bip=0;}} }
    if(bip!=keepbip) continue; tot++;
    unsigned full=(n==32)?~0u:((1u<<n)-1);
    amax=0; arec(full,0);
    target=amax+1+extra; best=0; unsigned ex=0; int found=0;
    for(i=0;i<n&&!found;i++){ found=trec(1u<<i,adj[i],0,ex,1); ex|=1u<<i; }
    if(!found){ bad++; line[strcspn(line,"\n")]=0; printf("n=%d d=%d D=%d alpha=%d tree=%d gap=%d %s\n",n,dmin,dmax,amax,best,best-amax,line); }
  }
  fprintf(stderr,"total %ld bad %ld\n",tot,bad); return 0;
}
