// wtree.h: weighted induced-tree search on a base graph B with positive integer vertex weights wv[].
// For the blow-up B[w] (vertex v replaced by an independent set of wv[v] twins) every induced tree is an induced tree T of B in
// which only leaves are duplicated (two twins of a vertex with two tree-neighbours would close a 4-cycle). Hence
//   tree(B[w]) = max over induced trees T of B of val(T),  val(T) = #internal(T) + sum of wv over leaves(T)   (|T|>=3),
//   val(edge uv) = 1 + max(wv[u],wv[v]),  val(single vertex) = 1.
#include "tfn.h"
static int wv[MAXN]; static int w_target; static long w_nodes,w_limit; static int w_deg[MAXN]; static M w_found; static int w_best;
static inline int wsum(M s){ int t=0; while(s){ int v=lo(s); s&=s-1; t+=wv[v]; } return t; }
// opt = sum over T of (deg>=2 ? 1 : wv); for |T|>=3 this is val(T)
static int w_rec(M T,M once,M twice,M excl,int size,int opt){
  int val = size>=3?opt:(size==2?-1:1);
  if(size==2){ int a=lo(T); M r=T&(T-1); int b=lo(r); val=1+(wv[a]>wv[b]?wv[a]:wv[b]); }
  if(val>w_best){ w_best=val; w_found=T; }
  if(val>=w_target){ return 1; }
  if(++w_nodes>w_limit) return 2;
  M cand=once&~twice&~T&~excl; M zero=ALL&~once&~T&~excl;
  { int ub=opt+wsum(zero); M r=cand; int add=0; while(r){ int v=lo(r); r&=r-1; M a=adj[v]&r; if(a){ int u=lo(a); r&=~B(u); add+=(wv[u]>wv[v]?wv[u]:wv[v]); } else add+=wv[v]; } ub+=add; if(ub<w_target) return 0; }
  M ex=excl;
  while(cand){ int v=lo(cand); cand&=cand-1; M a=adj[v]; int p=lo(a&T); int nopt=opt+wv[v]; if(w_deg[p]==1 && size>=2) nopt+=1-wv[p]; /* p becomes internal */
    w_deg[p]++; w_deg[v]=1; int r=w_rec(T|B(v),once|a,twice|(once&a),ex,size+1,nopt); w_deg[p]--; w_deg[v]=0; if(r) return r; ex|=B(v); }
  return 0; }
// 1 if an induced tree of B with val >= target exists, 0 if not, 2 if limit. Also leaves w_best = best value seen (exact max if result 0 and target unreachable).
static int g_wtree(int target,int vt,long limit){ w_target=target; w_nodes=0; w_limit=limit; w_best=0; M ex=0; memset(w_deg,0,sizeof w_deg);
  for(int i=0;i<n;i++){ int r=w_rec(B(i),adj[i],0,ex,1,wv[i]); if(r) return r; ex|=B(i); if(vt) break; }
  return 0; }
