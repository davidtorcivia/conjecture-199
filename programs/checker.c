/* Lazy-constraint oracle for the H-Tough search.
   stdin: n, then n adjacency masks.  args: KAP TREE ALPHAEQ C4FLAG
   Output lines:
     T v...            induced tree on TREE vertices
     C a.. | b..       no edge between the two sides (cut of size < KAP, or 3-cut with both sides >= 2)
     I v...            independent set of size ALPHAEQ+1
     X a.. ; b.. ; ..  toughness violation: components after removing 3 or 4 vertices
     H v...            Hamiltonian cycle
   Stages: structural (T,C,I); if none, X; if none, H. */
#include <stdio.h>
#include <stdlib.h>
static int n,KAP,TREE,AEQ,C4; static unsigned adj[32],full; static int cntT=0,cntI=0,out=0;
static unsigned comp(unsigned mask){ unsigned s=mask&-mask,seen=s,fr=s; while(fr){int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&mask&~seen; seen|=nb; fr|=nb;} return seen; }
static void pr(unsigned m){ while(m){ int v=__builtin_ctz(m); m&=m-1; printf(" %d",v);} }
static void rec(unsigned T,int size,unsigned forb){ if(cntT>=40) return; if(size==TREE){ printf("T"); pr(T); printf("\n"); cntT++; out++; return; }
  for(int v=0;v<n && cntT<40;v++){ if((T>>v&1)||(forb>>v&1)) continue; if(__builtin_popcount(adj[v]&T)==1){ rec(T|1u<<v,size+1,forb); forb|=1u<<v; } } }
static void indep(unsigned cur,int size,int start){ if(cntI>=20) return; if(size==AEQ+1){ printf("I"); pr(cur); printf("\n"); cntI++; out++; return; }
  for(int v=start;v<n && cntI<20;v++){ if(adj[v]&cur) continue; indep(cur|1u<<v,size+1,v+1); } }
static void subsets(int r,int start,unsigned S,int mode){
  if(r==0){ unsigned rest=full&~S;
    if(mode==0){ unsigned c=comp(rest); if(c!=rest){ printf("C"); pr(c); printf(" |"); pr(rest&~c); printf("\n"); out++; } }
    else if(mode==1){ unsigned r2=rest; unsigned c=comp(rest); if(c==rest) return; while(r2){ c=comp(r2); r2&=~c; unsigned d=rest&~c; if(__builtin_popcount(c)>=2 && __builtin_popcount(d)>=2){ printf("C"); pr(c); printf(" |"); pr(d); printf("\n"); out++; break; } } }
    else { int k=__builtin_popcount(S); unsigned r2=rest; int nc=0; unsigned cs[32]; while(r2){ unsigned c=comp(r2); r2&=~c; cs[nc++]=c; } if(nc>k){ printf("X"); for(int i=0;i<nc;i++){ pr(cs[i]); if(i<nc-1) printf(" ;"); } printf("\n"); out++; } }
    return; }
  for(int v=start;v<=n-r;v++) subsets(r-1,v+1,S|1u<<v,mode); }
int main(int argc,char**argv){ KAP=atoi(argv[1]); TREE=atoi(argv[2]); AEQ=atoi(argv[3]); C4=atoi(argv[4]);
  if(scanf("%d",&n)!=1) return 1; for(int i=0;i<n;i++) scanf("%u",&adj[i]); full=(n==32)?~0u:((1u<<n)-1);
  for(int s=0;s<n && cntT<40;s++) rec(1u<<s,1,(1u<<s)-1);
  for(int r=0;r<KAP;r++) subsets(r,0,0,0);
  if(C4) subsets(KAP,0,0,1);
  if(AEQ>0) indep(0,0,0);
  if(out) return 0;
  subsets(3,0,0,2); subsets(4,0,0,2);
  if(out) return 0;
  unsigned *dp=calloc((size_t)1<<n,sizeof(unsigned)); dp[1]=1;
  for(unsigned m=3;m<=full;m+=2){ unsigned e=0,mm=m&~1u; while(mm){ unsigned vb=mm&-mm; mm^=vb; int v=__builtin_ctz(vb); if(dp[m^vb]&adj[v]) e|=vb; } dp[m]=e; if(m==full) break; }
  unsigned ends=dp[full]&adj[0]; int c=0;
  while(ends && c<8){ unsigned vb=ends&-ends; ends^=vb; int v=__builtin_ctz(vb); unsigned m=full; printf("H %d",v); while(m!=1){ m^=1u<<v; unsigned cc=dp[m]&adj[v]; v=__builtin_ctz(cc); printf(" %d",v);} printf("\n"); c++; }
  return 0; }
