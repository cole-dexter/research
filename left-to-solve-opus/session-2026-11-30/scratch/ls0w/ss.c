#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
int n,L,target; int N2; long nodes=0; int found=0;
int seq[32];
u128 shift(u128 S,int x){ // S + x in Z_n^2 ; elements indexed a*n+b
  u128 R=0; int xa=x/n, xb=x%n;
  for(int e=0;e<N2;e++) if((S>>e)&1){int a=(e/n+xa)%n,b=(e%n+xb)%n; R|=((u128)1)<<(a*n+b);}
  return R;
}
int pc(u128 S){return __builtin_popcountll((unsigned long long)S)+__builtin_popcountll((unsigned long long)(S>>64));}
void dfs(int idx,int start,u128 S){
  nodes++;
  if(pc(S)>=target) return;
  if(idx==L){found++; if(found<=5){printf("FOUND n=%d L=%d size=%d target=%d:",n,L,pc(S),target); for(int i=0;i<L;i++) printf(" (%d,%d)",seq[i]/n,seq[i]%n); printf("\n");} return;}
  for(int x=start;x<N2;x++){
    u128 S2 = S | shift(S,x) | (((u128)1)<<x);
    if(S2&1) continue; // zero
    seq[idx]=x; dfs(idx+1,x,S2);
  }
}
int main(int argc,char**argv){ n=atoi(argv[1]); N2=n*n;
  for(int t=0;t<=n-1;t++){ L=n-1+t; target=n*(t+1)-1; found=0; nodes=0;
    // WLOG first element can be fixed up to automorphism? skip; start x from 1
    dfs(0,1,0);
    printf("n=%d t=%d L=%d target=%d found_smaller=%d nodes=%ld\n",n,t,L,target,found,nodes); fflush(stdout);}
}
