// circ.c: all triangle-free connected non-bipartite circulants C_n(S), n in [nlo,nhi], degree k>=3:
// keep those with NO induced tree on k+3 vertices (i.e. tree <= delta+2). Print n, k, S, alpha.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
static int n,k; static u64 adj[64]; static int target; static long nodes; static long nodelimit;
static int trec(u64 T,u64 once,u64 twice,u64 excl,int size){
  if(size>=target) return 1;
  if(++nodes>nodelimit) return 2;
  u64 cand=once&~twice&~T&~excl; u64 ex=excl;
  while(cand){ int v=__builtin_ctzll(cand); cand&=cand-1; u64 a=adj[v];
    int r=trec(T|(1ULL<<v),once|a,twice|(once&a),ex,size+1); if(r) return r; ex|=1ULL<<v; }
  return 0;
}
static int amax;
static void arec(u64 cand,int size){
  if(size+__builtin_popcountll(cand)<=amax) return;
  if(!cand){ amax=size; return; }
  int bv=-1,bd=-1; u64 c=cand; while(c){int v=__builtin_ctzll(c); c&=c-1; int d=__builtin_popcountll(adj[v]&cand); if(d>bd){bd=d;bv=v;}}
  if(bd==0){ amax=size+__builtin_popcountll(cand); return; }
  arec(cand&~((1ULL<<bv)|adj[bv]),size+1);
  arec(cand&~(1ULL<<bv),size);
}
static int gcd(int a,int b){ while(b){int t=a%b;a=b;b=t;} return a; }
int main(int argc,char**argv){
  int nlo=atoi(argv[1]), nhi=atoi(argv[2]); nodelimit=argc>3?atol(argv[3]):2000000000L;
  for(n=nlo;n<=nhi;n++){
    int h=n/2; long cnt=0,kept=0;
    for(unsigned long m=1;m<(1UL<<h);m++){
      // S = {i, n-i : bit i-1 of m}
      int inS[64]; memset(inS,0,sizeof inS); k=0; int g=n;
      for(int i=1;i<=h;i++) if((m>>(i-1))&1){ inS[i]=1; inS[n-i]=1; g=gcd(g,i); }
      for(int i=1;i<n;i++) k+=inS[i];
      if(k<3||g!=1) continue;
      // sum-free: no a,b in S with a+b in S (mod n)
      int ok=1; for(int a=1;a<n&&ok;a++) if(inS[a]) for(int b=a;b<n;b++) if(inS[b]&&inS[(a+b)%n]){ok=0;break;}
      if(!ok) continue;
      // canonical under multipliers: skip if some unit u gives smaller mask
      int canon=1; for(int u=2;u<n&&canon;u++){ if(gcd(u,n)!=1) continue; unsigned long m2=0; for(int i=1;i<=h;i++) if((m>>(i-1))&1){ int j=(i*u)%n; if(j>h) j=n-j; m2|=1UL<<(j-1);} if(m2<m) canon=0; }
      if(!canon) continue;
      // bipartite iff n even and all elements of S odd
      if(n%2==0){ int allodd=1; for(int i=1;i<n;i++) if(inS[i]&&i%2==0) allodd=0; if(allodd) continue; }
      cnt++;
      for(int v=0;v<n;v++){ adj[v]=0; for(int i=1;i<n;i++) if(inS[i]) adj[v]|=1ULL<<((v+i)%n); }
      target=k+3; nodes=0; int r=trec(1ULL,adj[0],0,0,1);
      if(r==1) continue;
      amax=0; arec(n==64?~0ULL:((1ULL<<n)-1),0);
      kept++; printf("n=%d k=%d alpha=%d %s S={",n,k,amax,r==2?"UNDECIDED(nodelimit)":"tree<=k+2");
      for(int i=1;i<n;i++) if(inS[i]) printf("%d,",i); printf("}%s\n",amax>=k+2?"  COUNTEREXAMPLE?":""); fflush(stdout);
    }
    fprintf(stderr,"n=%d: %ld circulants tested, %ld kept\n",n,cnt,kept);
  }
  return 0;
}
