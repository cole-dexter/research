#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int n; int d[32][32]; uint64_t R[32];
int isres(unsigned W){
  uint64_t h[32];
  for(int v=0;v<n;v++){uint64_t s=0; for(int w=0;w<n;w++) if(W>>w&1) s+=R[d[v][w]]; h[v]=s;}
  for(int u=0;u<n;u++) for(int v=u+1;v<n;v++) if(h[u]==h[v]) return 0;
  return 1;
}
int main(int argc,char**argv){
  n=atoi(argv[1]); char fn[64]; sprintf(fn,"trees%d.txt",n); FILE*f=fopen(fn,"r");
  srand(12345); for(int i=0;i<32;i++){R[i]=((uint64_t)rand()<<42)^((uint64_t)rand()<<21)^rand(); R[i]|=1;}
  int a,b; long tcount=0, finite=0, eqcount=0; int adj[32][32];
  char line[4096];
  while(fgets(line,sizeof line,f)){
    memset(adj,0,sizeof adj); char*p=line; int off;
    while(sscanf(p,"%d %d%n",&a,&b,&off)==2){adj[a][b]=adj[b][a]=1;p+=off;}
    // BFS distances
    for(int s=0;s<n;s++){for(int v=0;v<n;v++) d[s][v]=-1; int q[32],qh=0,qt=0; q[qt++]=s; d[s][s]=0;
      while(qh<qt){int u=q[qh++]; for(int v=0;v<n;v++) if(adj[u][v]&&d[s][v]<0){d[s][v]=d[s][u]+1;q[qt++]=v;}}}
    int diam=0; for(int u=0;u<n;u++)for(int v=0;v<n;v++) if(d[u][v]>diam) diam=d[u][v];
    int bound=n-diam+1; tcount++;
    // find min size m-resolving set
    int md=-1;
    for(int k=0;k<=n && md<0;k++){
      // iterate subsets of size k via Gosper
      if(k==0){ if(isres(0)) md=0; continue;}
      unsigned W=(1u<<k)-1; unsigned lim=1u<<n;
      while(W<lim){ if(isres(W)){md=k;break;} unsigned c=W&-W, r=W+c; W=(((r^W)>>2)/c)|r; }
    }
    if(md>=0){finite++; if(md>bound){printf("COUNTEREXAMPLE n=%d md=%d diam=%d bound=%d edges: %s",n,md,diam,bound,line);} if(md==bound) eqcount++;}
  }
  printf("n=%d trees=%ld finite=%ld equality=%ld\n",n,tcount,finite,eqcount);
}
