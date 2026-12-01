// perturb.c mode [maxn]: for each input graph G (assumed TFN, kappa=K computed here) try single moves and print resulting TFN graphs.
// mode add : add an edge xy between vertices with no common neighbour (keeps triangle-free; kappa cannot drop).
// mode sw  : 2-switch ab,cd -> ac,bd (ac, bd non-edges, result triangle-free).
// mode del : delete one edge.     mode vdel: delete one vertex.
// Membership of the result: connected, non-bipartite, kappa'>=3, no induced tree on kappa'+3 vertices (full search, all roots).
#include "tfn.h"
static M sav[MAXN]; static int K0; static long tried,found;
static int member(int*kap){ if(!g_conn_mask(ALL)) return 0; int k=g_kappa(); *kap=k; if(k<3) return 0; if(g_bip()) return 0; return g_hastree(k+3,0,(long)4e18)==0; }
static void report(const char*lab,const char*what,int a,int b,int c,int d){ int dmin,dmax; g_degs(&dmin,&dmax); int kap=g_kappa(); char L[400]; sprintf(L,"%s+%s_%d_%d_%d_%d",lab,what,a,b,c,d); g_writeline(stdout,L); fflush(stdout); found++; }
int main(int argc,char**argv){ const char*mode=argv[1]; int maxn=argc>2?atoi(argv[2]):128;
  while(g_readline(stdin)){ if(n>maxn) continue; char lab[256]; strcpy(lab,g_label); memcpy(sav,adj,sizeof adj); int n0=n; K0=g_kappa(); tried=found=0; int kap;
    if(!strcmp(mode,"add")){
      for(int x=0;x<n;x++) for(int y=x+1;y<n;y++){ if((adj[x]>>y)&1) continue; if(adj[x]&adj[y]) continue; tried++; g_add(x,y);
        if(member(&kap)) report(lab,"add",x,y,0,0); memcpy(adj,sav,sizeof adj); } }
    else if(!strcmp(mode,"addr")){ // add an edge; root-restricted search: G has no induced tree on K0+3, so a new one must contain x and y
      for(int x=0;x<n;x++) for(int y=x+1;y<n;y++){ if((adj[x]>>y)&1) continue; if(adj[x]&adj[y]) continue; tried++; g_add(x,y);
        t_target=K0+3; t_nodes=0; t_limit=(long)4e18; int ok=(t_rec(B(x),adj[x],0,0,1)==0); if(ok) ok=(g_kappa()==K0);
        if(ok) report(lab,"add",x,y,0,0); memcpy(adj,sav,sizeof adj); } }
    else if(!strcmp(mode,"del")){
      for(int x=0;x<n;x++) for(int y=x+1;y<n;y++){ if(!((adj[x]>>y)&1)) continue; tried++; adj[x]&=~B(y); adj[y]&=~B(x);
        if(member(&kap)) report(lab,"del",x,y,0,0); memcpy(adj,sav,sizeof adj); } }
    else if(!strcmp(mode,"vdel")){
      for(int x=0;x<n0;x++){ tried++; // relabel: move last vertex into slot x
        g_clear(n0-1); for(int i=0;i<n0;i++) for(int j=i+1;j<n0;j++) if((sav[i]>>j)&1){ if(i==x||j==x) continue; int a=i==n0-1?x:i,b=j==n0-1?x:j; if(a!=b) g_add(a,b);} 
        if(member(&kap)) report(lab,"vdel",x,0,0,0); n=n0; ALL=(n==128)?~(M)0:(B(n)-1); memcpy(adj,sav,sizeof adj); } }
    else if(!strcmp(mode,"sw")){
      for(int a=0;a<n;a++){ M na=sav[a]; while(na){ int b=lo(na); na&=na-1; // edge ab (ordered: a,b)
        for(int c=a+1;c<n;c++){ if(c==b||b<a) continue; M nc=sav[c]; while(nc){ int d=lo(nc); nc&=nc-1; if(d==a||d==b) continue; // edge cd (ordered)
          // new edges ac, bd
          if((sav[a]>>c)&1) continue; if((sav[b]>>d)&1) continue;
          if(d<a) continue; // representation with a = min(a,b,c,d) is unique
          adj[a]&=~B(b); adj[b]&=~B(a); adj[c]&=~B(d); adj[d]&=~B(c);
          if((adj[a]&adj[c])||(adj[b]&adj[d])){ memcpy(adj,sav,sizeof adj); continue; }
          g_add(a,c); g_add(b,d); tried++;
          if(member(&kap)) report(lab,"sw",a,b,c,d); memcpy(adj,sav,sizeof adj); } } } } }
    fprintf(stderr,"%s n=%d kappa=%d mode=%s: tried %ld, TFN results %ld\n",lab,n0,K0,mode,tried,found); fflush(stderr);
  } return 0; }
