#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int k,l; int A[64]; long cnt=0; int best=1<<30;
int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
void check(){
  int g=l; for(int i=1;i<k-1;i++) g=gcd(g,A[i]); if(g!=1) return;
  static char seen[256]; memset(seen,0,2*l+1); int c=0;
  for(int i=0;i<k;i++) for(int j=i+1;j<k;j++){int s=A[i]+A[j]; if(!seen[s]){seen[s]=1;c++;}}
  int bound = (l+5<=2*k)? l+k-2 : 3*k-7;
  cnt++;
  if(c<bound){ printf("COUNTEREXAMPLE k=%d l=%d c=%d bound=%d :",k,l,c,bound); for(int i=0;i<k;i++) printf(" %d",A[i]); printf("\n"); }
  if(c-bound<best){best=c-bound;}
}
void rec(int idx,int start){
  if(idx==k-1){check();return;}
  for(int x=start;x<=l-1-(k-2-idx);x++){A[idx]=x;rec(idx+1,x+1);}
}
int main(int argc,char**argv){k=atoi(argv[1]); int lmin=atoi(argv[2]), lmax=atoi(argv[3]);
 for(l=lmin;l<=lmax;l++){A[0]=0;A[k-1]=l;best=1<<30;cnt=0; rec(1,1); printf("k=%d l=%d sets=%ld minslack=%d\n",k,l,cnt,best); fflush(stdout);} }
