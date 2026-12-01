// Exhaustive test of the target lemma on split graphs, input from genbg (graph6; first k vertices = clique side K, last m = independent side I).
// Lemma: G non-traceable, G - x traceable for every x in I  ==>  G - x0 - y0 traceable for some x0 in I, y0 in K.
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
static unsigned short reach[1<<15];
static int trace(const unsigned *rows,int k,int m,int skx,int sky){
  int us[16],xs[16],kk=0,mm=0,i,j; unsigned adj[16];
  for(i=0;i<k;i++) if(i!=sky) us[kk++]=i;
  for(j=0;j<m;j++) if(j!=skx) xs[mm++]=j;
  int n=kk+mm; if(mm>kk+1) return 0;
  unsigned cl=(1u<<kk)-1;
  for(j=0;j<mm;j++) adj[kk+j]=0;
  for(i=0;i<kk;i++){ unsigned a=cl&~(1u<<i); for(j=0;j<mm;j++) if(rows[us[i]]>>xs[j]&1){a|=1u<<(kk+j); adj[kk+j]|=1u<<i;} adj[i]=a; }
  unsigned full=(1u<<n)-1,S; memset(reach,0,sizeof(unsigned short)*(full+1));
  for(i=0;i<n;i++) reach[1u<<i]=1u<<i;
  for(S=1;S<full;S++){ unsigned r=reach[S]; if(!r) continue; unsigned nb=0; while(r){int v=__builtin_ctz(r); r&=r-1; nb|=adj[v];} nb&=~S;
    while(nb){unsigned b=nb&-nb; nb^=b; reach[S|b]|=b;} }
  return reach[full]!=0;
}
int main(int argc,char**argv){
  int k=atoi(argv[1]),m=atoi(argv[2]); char line[256]; long tot=0,nontr=0,hyp=0,bad=0; static long tab[40][2];
  while(fgets(line,sizeof line,stdin)){
    int n=line[0]-63; if(n!=k+m) continue; unsigned rows[16]={0}; int bit=0,i,j; const char*p=line+1;
    for(j=1;j<n;j++) for(i=0;i<j;i++){ int c=p[bit/6]-63; int b=(c>>(5-bit%6))&1; bit++; if(b && i<k && j>=k) rows[i]|=1u<<(j-k); }
    tot++;
    if(trace(rows,k,m,-1,-1)) continue; nontr++;
    int ok=1,x,y; for(x=0;x<m&&ok;x++) if(!trace(rows,k,m,x,-1)) ok=0;
    if(!ok) continue; hyp++;
    int good=0; for(x=0;x<m&&!good;x++) for(y=0;y<k&&!good;y++) if(trace(rows,k,m,x,y)) good=1;
    { int kap=99,t=0,a2,b2; for(j=0;j<m;j++){int c=0; for(i=0;i<k;i++) c+=rows[i]>>j&1; if(c<kap) kap=c;}
      for(a2=0;a2<k;a2++){ int r=1+__builtin_popcount(rows[a2]); if(r>t) t=r; for(b2=0;b2<a2;b2++){ r=2+__builtin_popcount(rows[a2]^rows[b2]); if(r>t) t=r; } }
      int ex=t-kap-2; if(ex<0) ex=0; if(ex>39) ex=39; tab[ex][good]++;
      if(!good && ex<=3){ printf("no good pair, tree = kappa+%d, kappa=%d: rows",ex+2,kap); for(i=0;i<k;i++) printf(" %x",rows[i]); printf("\n"); } }
  }
  printf("k=%d m=%d: %ld non-traceable graphs traceable after deleting any independent vertex; by e = tree - kappa - 2 [good pair exists / none]:",k,m,hyp); for(int e=0;e<40;e++) if(tab[e][0]+tab[e][1]) printf(" e=%d: %ld/%ld;",e,tab[e][1],tab[e][0]); printf("\n");
  return 0;
}
