// tfn.h: graph toolkit on 128-bit masks (n <= 128). Written from scratch for tfham_agent (independent of tf_agent code).
#ifndef TFN_H
#define TFN_H
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 M;
typedef unsigned long long u64;
#define MAXN 128
#define B(i) (((M)1)<<(i))
static int n; static M adj[MAXN]; static M ALL;
static inline int pc(M x){ return __builtin_popcountll((u64)x)+__builtin_popcountll((u64)(x>>64)); }
static inline int lo(M x){ u64 l=(u64)x; return l?__builtin_ctzll(l):64+__builtin_ctzll((u64)(x>>64)); }
static void g_clear(int nn){ n=nn; memset(adj,0,sizeof adj); ALL=(n==128)?~(M)0:(B(n)-1); }
static void g_add(int a,int b){ adj[a]|=B(b); adj[b]|=B(a); }
static int g_edges(void){ int e=0; for(int i=0;i<n;i++) e+=pc(adj[i]); return e/2; }
static void g_degs(int*dmin,int*dmax){ int a=999,b=0; for(int i=0;i<n;i++){int d=pc(adj[i]); if(d<a)a=d; if(d>b)b=d;} *dmin=a; *dmax=b; }
static int g_trifree(void){ for(int i=0;i<n;i++){ M a=adj[i]>>(i+1)<<(i+1); while(a){int j=lo(a); a&=a-1; if(adj[i]&adj[j]) return 0;} } return 1; }
static int g_conn_mask(M S){ if(!S) return 1; M seen=S&-S, fr=seen; while(fr){ int v=lo(fr); fr&=fr-1; M nw=adj[v]&S&~seen; seen|=nw; fr|=nw; } return seen==S; }
static int g_ncomp(M S){ int c=0; while(S){ M seen=S&-S, fr=seen; while(fr){ int v=lo(fr); fr&=fr-1; M nw=adj[v]&S&~seen; seen|=nw; fr|=nw; } S&=~seen; c++; } return c; }
static int g_bip(void){ // 1 if bipartite (graph assumed connected or not)
  int col[MAXN]; for(int i=0;i<n;i++) col[i]=-1; int st[MAXN];
  for(int s=0;s<n;s++){ if(col[s]>=0) continue; int sp=0; col[s]=0; st[sp++]=s;
    while(sp){ int v=st[--sp]; M a=adj[v]; while(a){ int w=lo(a); a&=a-1; if(col[w]<0){col[w]=1-col[v]; st[sp++]=w;} else if(col[w]==col[v]) return 0; } } }
  return 1; }
static int g_diam(void){ int diam=0; for(int i=0;i<n;i++){ M seen=B(i), fr=seen; int d=0; while(seen!=ALL){ M nw=0,f=fr; while(f){int v=lo(f); f&=f-1; nw|=adj[v];} nw&=~seen; if(!nw) return 999; seen|=nw; fr=nw; d++; } if(d>diam) diam=d; } return diam; }

// ---- vertex connectivity by unit-capacity augmenting paths in the split graph ----
// local connectivity between nonadjacent s,t, stopping once `cap` paths are found
static int g_local(int s,int t,int cap){
  static unsigned char fio[MAXN]; static M fl[MAXN]; // fl[u] bit v: flow on arc u_out -> v_in
  memset(fio,0,sizeof fio); memset(fl,0,sizeof fl);
  int flow=0;
  static int q[2*MAXN], par[2*MAXN];
  while(flow<cap){
    // nodes: 2v = v_in, 2v+1 = v_out. start s_out, goal t_in
    for(int i=0;i<2*n;i++) par[i]=-2; int qh=0,qt=0; q[qt++]=2*s+1; par[2*s+1]=-1; int found=0;
    while(qh<qt&&!found){ int x=q[qh++]; int v=x>>1;
      if(x&1){ // v_out: forward arcs to w_in where adj and no flow; backward to v_in if fio[v] (cancel internal flow)
        M a=adj[v]&~fl[v]; while(a){ int w=lo(a); a&=a-1; if(par[2*w]==-2){ par[2*w]=x; if(w==t){found=1;break;} q[qt++]=2*w; } }
        if(!found && v!=s && fio[v] && par[2*v]==-2){ par[2*v]=x; q[qt++]=2*v; }
      } else { // v_in: forward to v_out if !fio[v]; backward to u_out for u with fl[u] bit v
        if(v!=s && !fio[v] && par[2*v+1]==-2){ par[2*v+1]=x; q[qt++]=2*v+1; }
        for(int u=0;u<n;u++) if((fl[u]>>v)&1) if(par[2*u+1]==-2){ par[2*u+1]=x; q[qt++]=2*u+1; }
      }
    }
    if(!found) break;
    int x=2*t; while(par[x]!=-1){ int p=par[x]; int v=x>>1,u=p>>1;
      if((p&1)&&!(x&1)){ if(u==v){ fio[v]=0; } else fl[u]|=B(v); }          // p=u_out -> x=v_in : forward arc (or cancel internal if same vertex)
      else if(!(p&1)&&(x&1)){ if(u==v) fio[v]=1; else fl[v]&=~B(u); }        // p=u_in -> x=v_out: internal forward (u==v) or cancel arc v_out->u_in
      x=p; }
    flow++;
  }
  return flow; }
// kappa: min over s in first (delta+1) vertices, t nonadjacent to s (valid since a minimum separator misses one of them)
static int g_kappa(void){ int dmin,dmax; g_degs(&dmin,&dmax); if(!g_conn_mask(ALL)) return 0; int best=dmin; if(best>n-1) best=n-1;
  for(int s=0;s<=dmin && s<n;s++){ M na=ALL&~adj[s]&~B(s); while(na){ int t=lo(na); na&=na-1; int f=g_local(s,t,best); if(f<best) best=f; } }
  return best; }
static int g_kappa_allpairs(void){ int dmin,dmax; g_degs(&dmin,&dmax); if(!g_conn_mask(ALL)) return 0; int best=dmin;
  for(int s=0;s<n;s++){ M na=ALL&~adj[s]&~B(s); na=na>>(s+1)<<(s+1); if(s==127) na=0; while(na){ int t=lo(na); na&=na-1; int f=g_local(s,t,best); if(f<best) best=f; } }
  return best; }

// ---- independence number: branch and bound ----
static int a_best; static M a_set; static long a_nodes;
static void a_rec(M cand,M cur,int size){
  a_nodes++;
  if(size+pc(cand)<=a_best) return;
  if(!cand){ a_best=size; a_set=cur; return; }
  // max degree vertex in cand; also matching bound
  int bv=-1,bd=-1; M c=cand; while(c){ int v=lo(c); c&=c-1; int d=pc(adj[v]&cand); if(d>bd){bd=d;bv=v;} if(d==0){ // isolated: take it
      a_rec(cand&~B(v),cur|B(v),size+1); return; } }
  if(bd<=2){ // paths and cycles: solve greedily per component exactly
    M rem=cand; int s=size; M cu=cur;
    // first peel degree<=1 vertices greedily, then cycles
    int changed=1; while(changed){ changed=0; M r=rem; while(r){ int v=lo(r); r&=r-1; if(!((rem>>v)&1)) continue; if(pc(adj[v]&rem)<=1){ cu|=B(v); s++; rem&=~(B(v)|adj[v]); changed=1; } } }
    while(rem){ int v=lo(rem); cu|=B(v); s++; rem&=~(B(v)|adj[v]);
      changed=1; while(changed){ changed=0; M r=rem; while(r){ int w=lo(r); r&=r-1; if(!((rem>>w)&1)) continue; if(pc(adj[w]&rem)<=1){ cu|=B(w); s++; rem&=~(B(w)|adj[w]); changed=1; } } } }
    if(s>a_best){ a_best=s; a_set=cu; } return; }
  // matching bound: greedy matching in G[cand]; alpha <= |cand| - |M|
  { M r=cand; int m=0; while(r){ int v=lo(r); r&=r-1; M a=adj[v]&r; if(a){ r&=~(a&-a); m++; } } if(size+pc(cand)-m<=a_best) return; }
  a_rec(cand&~(B(bv)|adj[bv]),cur|B(bv),size+1);
  a_rec(cand&~B(bv),cur,size);
}
static int g_alpha(void){ a_best=0; a_set=0; a_nodes=0; a_rec(ALL,0,0); return a_best; }

// ---- induced tree search: is there an induced tree on `target` vertices? leaf-addition with exclusion + bound ----
static int t_target; static long t_nodes, t_limit; static M t_found; static int t_usebound=1;
static int t_rec(M T,M once,M twice,M excl,int size){
  if(size>=t_target){ t_found=T; return 1; }
  if(++t_nodes>t_limit) return 2;
  M cand=once&~twice&~T&~excl;
  if(t_usebound){
    M zero=ALL&~once&~T&~excl; int ub=size+pc(zero);
    // attached new vertices among cand must be independent: bound by |cand| - greedy matching
    M r=cand; int m=0; while(r){ int v=lo(r); r&=r-1; M a=adj[v]&r; if(a){ r&=~(a&-a); m++; } }
    ub+=pc(cand)-m;
    if(ub<t_target) return 0;
  }
  M ex=excl;
  while(cand){ int v=lo(cand); cand&=cand-1; M a=adj[v];
    int r=t_rec(T|B(v),once|a,twice|(once&a),ex,size+1); if(r) return r; ex|=B(v); }
  return 0; }
// returns 1 if an induced tree on target vertices exists (t_found), 0 if none, 2 if node limit hit.
// roots: all vertices (earlier roots excluded) unless vt!=0 (vertex-transitive: root 0 only)
static int g_hastree(int target,int vt,long limit){ t_target=target; t_nodes=0; t_limit=limit; M ex=0;
  for(int i=0;i<n;i++){ int r=t_rec(B(i),adj[i],0,ex,1); if(r) return r; ex|=B(i); if(vt) break; }
  return 0; }
// exact tree number given a lower start: smallest t with no induced tree on t+1 vertices (monotone: deleting a leaf)
static int g_treenum(int start,int vt){ int t=start; while(g_hastree(t+1,vt,(long)4e18)==1) t++; return t; }

// ---- Hamilton cycle heuristic (rotation/extension with restarts). cyc[] gets the cycle. returns 1 if found ----
static u64 rs=88172645463325252ULL; static inline u64 rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static int g_hamcycle(int*cyc,int restarts,long steps){
  static int path[MAXN],pos[MAXN];
  for(int rr=0;rr<restarts;rr++){
    for(int i=0;i<n;i++) pos[i]=-1; int len=0; int s=rnd()%n; path[len]=s; pos[s]=len; len++;
    for(long it=0;it<steps;it++){
      int v=path[len-1];
      if(len==n && ((adj[v]>>path[0])&1)){ memcpy(cyc,path,n*sizeof(int)); return 1; }
      // prefer unvisited neighbour
      M un=adj[v]; M inp=0; for(int i=0;i<len;i++) inp|=B(path[i]); M fresh=un&~inp;
      if(fresh){ int k=rnd()%pc(fresh); while(k--) fresh&=fresh-1; int w=lo(fresh); path[len]=w; pos[w]=len; len++; continue; }
      // rotation: pick random neighbour on path (not the predecessor)
      M c=un&~B(path[len-2>=0?len-2:0]); if(!c) break; int k=rnd()%pc(c); while(k--) c&=c-1; int w=lo(c); int i=pos[w];
      // reverse path[i+1..len-1]
      for(int a=i+1,b=len-1;a<b;a++,b--){ int t=path[a]; path[a]=path[b]; path[b]=t; pos[path[a]]=a; pos[path[b]]=b; }
      // occasionally also reverse the whole path to use the other end
      if((rnd()&15)==0){ for(int a=0,b=len-1;a<b;a++,b--){ int t=path[a]; path[a]=path[b]; path[b]=t; pos[path[a]]=a; pos[path[b]]=b; } }
    }
  }
  return 0; }
static int g_checkcycle(int*cyc){ M seen=0; for(int i=0;i<n;i++){ int a=cyc[i],b=cyc[(i+1)%n]; if(a<0||a>=n) return 0; if((seen>>a)&1) return 0; seen|=B(a); if(!((adj[a]>>b)&1)) return 0; } return seen==ALL; }

// ---- I/O: one graph per line:  label n m  a b  a b ... ----
static char g_label[256];
static int g_readline(FILE*f){ int m; if(fscanf(f,"%255s %d %d",g_label,&n,&m)!=3) return 0; g_clear(n); for(int i=0;i<m;i++){ int a,b; if(fscanf(f,"%d %d",&a,&b)!=2) return 0; g_add(a,b);} return 1; }
static void g_writeline(FILE*f,const char*label){ fprintf(f,"%s %d %d",label,n,g_edges()); for(int i=0;i<n;i++){ M a=adj[i]>>(i+1)<<(i+1); if(i==127) a=0; while(a){int j=lo(a); a&=a-1; fprintf(f," %d %d",i,j);} } fprintf(f,"\n"); }
#endif
