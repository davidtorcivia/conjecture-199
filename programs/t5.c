#include <stdio.h>
#include <string.h>
static int n; static unsigned adj[32];
static int conn(unsigned mask){ unsigned s=mask&-mask, seen=s, fr=s; while(fr){ int v=__builtin_ctz(fr); fr&=fr-1; unsigned nb=adj[v]&mask&~seen; seen|=nb; fr|=nb;} return seen==mask; }
static int found;
static void rec(unsigned T,int size,unsigned forb){ if(found) return; if(size==6){ found=1; return; }
  /* extend by a vertex with exactly one neighbour in T, larger than excluded set */
  for(int v=0;v<n && !found;v++){ if((T>>v&1)||(forb>>v&1)) continue; if(__builtin_popcount(adj[v]&T)==1){ rec(T|1u<<v,size+1,forb); forb|=1u<<v; } } }
int main(){ char line[256]; long tot=0, ok=0; while(fgets(line,sizeof line,stdin)){ n=line[0]-63; memset(adj,0,sizeof adj); int k=0; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int b=line[1+k/6]-63; if(b>>(5-k%6)&1){adj[i]|=1u<<j; adj[j]|=1u<<i;} k++; }
  tot++; found=0; for(int s=0;s<n && !found;s++) rec(1u<<s,1,(1u<<s)-1);
  if(!found){ ok++; if(ok<=5){ line[strcspn(line,"\n")]=0; printf("tree<=5: %s\n",line);} } }
 printf("n=%d graphs=%ld with tree<=5: %ld\n",n,tot,ok); return 0; }
