// tree_alt.c target [maxnodes] < "label n m a b ..." : second, separately written exhaustive search for an induced tree on
// `target` vertices. No bitmasks: adjacency lists and counters, n <= 600. Every induced tree has a unique smallest vertex r;
// for each r we grow trees inside {r,...,n-1} by adding a vertex with exactly one tree-neighbour, with the usual
// "branch on include / forbid" scheme. Pruning (proved in REPORT.md): vertices that can still join are
//   C = allowed vertices with exactly one tree-neighbour,  Z = allowed vertices with no tree-neighbour;
// those of C that join are pairwise non-adjacent, so at most |C| - (size of any matching inside C) of them join.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MX 600
static int n,target,deg[MX],*nb[MX]; static char A[MX][MX]; static int cnt[MX],inT[MX],forb[MX]; static long nodes,maxnodes; static int witness[MX],wsz;
static int tvert[MX],tsz;
static int rec(void){
  if(tsz>=target){ wsz=tsz; memcpy(witness,tvert,sizeof(int)*tsz); return 1; }
  if(++nodes>maxnodes) return 2;
  static int stackbuf[MX*MX]; static int sp=0; int *cand=stackbuf+sp; int nc=0,nz=0;
  for(int v=0;v<n;v++) if(!inT[v]&&!forb[v]){ if(cnt[v]==1) cand[nc++]=v; else if(cnt[v]==0) nz++; }
  // greedy matching inside cand
  { static char used[MX]; int m=0; for(int i=0;i<nc;i++) used[cand[i]]=0;
    for(int i=0;i<nc;i++){ int v=cand[i]; if(used[v]) continue; for(int j=i+1;j<nc;j++){ int u=cand[j]; if(!used[u]&&A[v][u]){ used[v]=used[u]=1; m++; break; } } }
    if(tsz+nz+nc-m<target) return 0; }
  sp+=nc; int res=0; int done=0;
  for(int i=0;i<nc&&!res;i++){ int v=cand[i];
    // include v
    inT[v]=1; tvert[tsz++]=v; for(int j=0;j<deg[v];j++) cnt[nb[v][j]]++;
    res=rec();
    tsz--; inT[v]=0; for(int j=0;j<deg[v];j++) cnt[nb[v][j]]--;
    forb[v]++; done=i+1; }
  for(int i=0;i<done;i++) forb[cand[i]]--;
  sp-=nc; return res; }
int main(int argc,char**argv){ target=atoi(argv[1]); maxnodes=argc>2?atol(argv[2]):(long)4e18; char lab[256]; int m;
  if(scanf("%255s %d %d",lab,&n,&m)!=3) return 1; for(int i=0;i<m;i++){ int a,b; scanf("%d %d",&a,&b); A[a][b]=A[b][a]=1; }
  for(int v=0;v<n;v++){ nb[v]=malloc(sizeof(int)*n); deg[v]=0; for(int u=0;u<n;u++) if(A[v][u]) nb[v][deg[v]++]=u; }
  int res=0;
  for(int r=0;r<n&&!res;r++){ // trees whose smallest vertex is r: vertices < r are forbidden
    memset(cnt,0,sizeof cnt); memset(inT,0,sizeof inT); for(int v=0;v<n;v++) forb[v]=(v<r);
    inT[r]=1; tvert[0]=r; tsz=1; for(int j=0;j<deg[r];j++) cnt[nb[r][j]]++;
    res=rec(); }
  if(res==1){ printf("%s n=%d: induced tree on %d vertices EXISTS:",lab,n,target); for(int i=0;i<wsz;i++) printf(" %d",witness[i]); printf(" (nodes %ld)\n",nodes); }
  else if(res==2) printf("%s n=%d: UNDECIDED (node limit %ld)\n",lab,n,maxnodes);
  else printf("%s n=%d: NO induced tree on %d vertices (exhaustive, %ld nodes)\n",lab,n,target,nodes);
  return 0; }
