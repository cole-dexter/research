#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n; int adj[8][8]; int eid[8][8]; int ne; int fv[8], fe[64]; int done_at[8]; int last[8];
long nodes;
int phi(int x){int s=fv[x]; for(int y=0;y<n;y++) if(adj[x][y]) s+=fe[eid[x][y]]+fv[y]; return s;}
// process vertex v: assign fv[v], then edges to earlier vertices one by one
int checkupto(int v){ // check all edges xy with last[x]<=v and last[y]<=v and (max(last) == v)
  for(int x=0;x<n;x++) for(int y=x+1;y<n;y++) if(adj[x][y]){
    int lx=last[x], ly=last[y]; int m=lx>ly?lx:ly; if(m==v){ if(phi(x)==phi(y)) return 0; }
  }
  return 1;
}
int rec(int v, int ei){ // ei: index among earlier neighbours of v
  nodes++;
  if(v==n) return 1;
  if(ei==-1){ for(int c=1;c<=3;c++){fv[v]=c; if(rec(v,0)) return 1;} return 0; }
  // find ei-th earlier neighbour
  int cnt=0, u=-1;
  for(int w=0;w<v;w++) if(adj[v][w]){ if(cnt==ei){u=w;break;} cnt++; }
  if(u<0){ if(!checkupto(v)) return 0; return rec(v+1,-1); }
  for(int c=1;c<=3;c++){ fe[eid[v][u]]=c; if(rec(v,ei+1)) return 1; }
  return 0;
}
int connected(){int seen=1, frontier=1; while(frontier){int nf=0; for(int x=0;x<n;x++) if(frontier>>x&1) for(int y=0;y<n;y++) if(adj[x][y] && !(seen>>y&1)){seen|=1<<y; nf|=1<<y;} frontier=nf;} return seen==(1<<n)-1;}
int main(int argc,char**argv){ n=atoi(argv[1]); int pairs[64][2]; int np=0; for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){pairs[np][0]=i;pairs[np][1]=j;np++;}
  long tested=0, fails=0;
  for(long mask=0; mask < (1L<<np); mask++){
    memset(adj,0,sizeof adj); ne=0;
    for(int k=0;k<np;k++) if(mask>>k&1){int a=pairs[k][0],b=pairs[k][1]; adj[a][b]=adj[b][a]=1; eid[a][b]=eid[b][a]=ne++;}
    if(!connected()) continue;
    for(int x=0;x<n;x++){ last[x]=x; for(int y=0;y<n;y++) if(adj[x][y] && y>last[x]) last[x]=y; }
    tested++;
    if(!rec(0,-1)){ fails++; printf("FAIL mask=%ld\n",mask); }
  }
  printf("n=%d connected labeled graphs=%ld fails=%ld nodes=%ld\n",n,tested,fails,nodes);
}
