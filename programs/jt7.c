#include <stdio.h>
#include <string.h>
static int n; static unsigned adj[16];
static int conn(unsigned mask){ if(!mask) return 0; unsigned start=mask&-mask, seen=start, fr=start; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&mask&~seen; seen|=nb; fr|=nb;} return seen==mask; }
static unsigned compof(unsigned mask,int v){ unsigned seen=1u<<v, fr=seen; while(fr){ int u=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[u]&mask&~seen; seen|=nb; fr|=nb;} return seen; }
static unsigned char istree[1<<12]; static int kappa,maxlen; static int path[16]; static char line[256];
struct C{int ok,S,ej,star,h,len; unsigned J,NH; int p[12]; int both; int sd;}; static struct C cs[800000]; static int ncs;
static int capJ(unsigned J){ unsigned full=(1u<<n)-1; int best=0; for(unsigned W=1;W<=full;W++){ if(!istree[W]) continue; int c=__builtin_popcount(W); if(c<kappa+3) continue; int cap=__builtin_popcount(W&J); if(cap>best) best=cap; } return best; }
static void dfs(int len,unsigned used){ int last=path[len-1]; unsigned nb=adj[last]&~used; int ext=0;
  while(nb){ int v=__builtin_ctz(nb); nb&=nb-1; ext=1; path[len]=v; dfs(len+1,used|(1u<<v)); }
  if(!ext && len==maxlen){ unsigned full=(1u<<n)-1; unsigned rest=full&~used; unsigned rem=rest;
    while(rem){ unsigned H=compof(rest,__builtin_ctz(rem)); rem&=~H; unsigned NH=0; unsigned hh=H; while(hh){int v=__builtin_ctz(hh); hh&=hh-1; NH|=adj[v];} NH&=used;
      unsigned J=1u<<path[0], Jr=1u<<path[len-1]; for(int i=0;i+1<len;i++){ if(NH>>path[i]&1) J|=1u<<path[i+1]; if(NH>>path[i+1]&1) Jr|=1u<<path[i]; }
      unsigned hs=H; while(hs){ int h=__builtin_ctz(hs); hs&=hs-1; unsigned JJ=J|(1u<<h), JR=Jr|(1u<<h); if(ncs>=800000) continue; struct C*c=&cs[ncs++]; c->J=JJ; c->NH=NH; c->h=h; c->len=len; memcpy(c->p,path,sizeof(int)*len);
        c->ok=capJ(JJ)>=kappa+2; c->both= c->ok || capJ(JR)>=kappa+2; c->S=__builtin_popcount(NH); int ej=0,star=0,sd=0; unsigned jj=JJ; while(jj){int v=__builtin_ctz(jj); jj&=jj-1; ej+=__builtin_popcount(adj[v]&NH); sd+=__builtin_popcount(adj[v]);} unsigned nn=NH; while(nn){int x=__builtin_ctz(nn); nn&=nn-1; int s=__builtin_popcount(adj[x]&JJ); if(s>star) star=s;} c->ej=ej; c->star=star; c->sd=sd; } } } }
int main(int argc,char**argv){ int dump=0; long graphs=0; long tab[3][2]={{0}};  long r_any=0,r_ej=0,r_star=0,r_both_any=0,r_ejstar=0,r_some=0,r_starS=0; int printed=0;
 while(fgets(line,sizeof line,stdin)){ n=line[0]-63; memset(adj,0,sizeof adj); int k=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int byte=line[1+k/6]-63; if(byte>>(5-k%6)&1){adj[i]|=1u<<j; adj[j]|=1u<<i;} k++; }
  line[strcspn(line,"\n")]=0; unsigned full=(1u<<n)-1;
  maxlen=1; static unsigned short d[1<<12]; for(unsigned m=1;m<=full;m++){ if((m&(m-1))==0){ d[m]=m; continue;} unsigned short e=0; unsigned mm=m; while(mm){int v=__builtin_ctz(mm); mm&=mm-1; if(d[m^(1u<<v)]&adj[v]) e|=1u<<v;} d[m]=e; if(e){int c=__builtin_popcount(m); if(c>maxlen) maxlen=c;} }
  if(maxlen==n) continue;
  kappa=n-1; for(unsigned S=0;S<=full;S++){ int c=__builtin_popcount(S); if(c>=kappa) continue; if(!conn(full&~S)) kappa=c; }
  if(kappa<2) continue; graphs++;
  for(unsigned S=1;S<=full;S++){ int c=__builtin_popcount(S); int e=0; unsigned ss=S; while(ss){int v=__builtin_ctz(ss); ss&=ss-1; e+=__builtin_popcount(adj[v]&S);} istree[S]=(e==2*(c-1))&&conn(S); }
  ncs=0; for(int s=0;s<n;s++){ path[0]=s; dfs(1,1u<<s); }
  int mxej=0,mxstar=0,mxS=0; for(int i=0;i<ncs;i++){ if(cs[i].ej>mxej)mxej=cs[i].ej; if(cs[i].star>mxstar)mxstar=cs[i].star; if(cs[i].S>mxS)mxS=cs[i].S; }
  int mxej_star=0; for(int i=0;i<ncs;i++) if(cs[i].star==mxstar && cs[i].ej>mxej_star) mxej_star=cs[i].ej;
  int mxstarS=0; for(int i=0;i<ncs;i++) if(cs[i].S==mxS && cs[i].star>mxstarS) mxstarS=cs[i].star;
  int a_any=1,a_ej=1,a_star=1,a_both=1,a_es=1,some=0,a_sS=1;
  for(int i=0;i<ncs;i++){ if(cs[i].ok) some=1; if(!cs[i].ok) a_any=0; if(!cs[i].both) a_both=0; if(cs[i].ej==mxej && !cs[i].ok) a_ej=0; if(cs[i].star==mxstar && !cs[i].ok) a_star=0; if(cs[i].star==mxstar && cs[i].ej==mxej_star && !cs[i].ok) a_es=0; if(cs[i].S==mxS&&cs[i].star==mxstarS&&!cs[i].ok) a_sS=0; }
  { int alpha=0; for(unsigned W=1;W<=full;W++){ int c=__builtin_popcount(W); if(c<=alpha) continue; int e=0; unsigned ss=W; while(ss){int v=__builtin_ctz(ss); ss&=ss-1; if(adj[v]&W){e=1;break;} } if(!e) alpha=c; }
    int dense = (2*alpha >= n+2); int some_star=0; for(int i=0;i<ncs;i++) if(cs[i].star==mxstar && cs[i].ok) some_star=1;
    int cls = a_star?0:(some_star?1:2); tab[cls][dense]++;
    if(cls>=1 && !dense && printed<8){ printed++; printf("RULEFAIL-NOTDENSE %s kappa=%d alpha=%d n=%d cls=%d some=%d\n",line,kappa,alpha,n,cls,some); } }
  r_any+=a_any; r_ej+=a_ej; r_star+=a_star; r_both_any+=a_both; r_ejstar+=a_es; r_some+=some; r_starS+=a_sS;
  if(dump && !a_star && printed<6){ printed++; printf("GRAPH %s kappa=%d maxstar=%d\n",line,kappa,mxstar); int shown=0; for(int i=0;i<ncs&&shown<6;i++) if(cs[i].star==mxstar){ printf("  %s S=%d ej=%d star=%d h=%d path:",cs[i].ok?"OK  ":"FAIL",cs[i].S,cs[i].ej,cs[i].star,cs[i].h); for(int j=0;j<cs[i].len;j++) printf(" %d",cs[i].p[j]); printf("  J=%x N=%x\n",cs[i].J,cs[i].NH); if(!cs[i].ok||shown<2) shown++; } }
 }
 fprintf(stderr,"n=%d graphs=%ld | some config works: %ld | every config: %ld | every config, either direction: %ld | rule max-edges: %ld | rule best-root-star: %ld | rule star then edges: %ld | rule maxS then star: %ld\n",n,graphs,r_some,r_any,r_both_any,r_ej,r_star,r_ejstar,r_starS); fprintf(stderr,"   TABLE rule-always/dense=%ld rule-always/notdense=%ld | rule-sometimes/dense=%ld rule-sometimes/notdense=%ld | rule-never/dense=%ld rule-never/notdense=%ld\n",tab[0][1],tab[0][0],tab[1][1],tab[1][0],tab[2][1],tab[2][0]); return 0; }
