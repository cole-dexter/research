#include <stdio.h>
#include <stdlib.h>
typedef __int128 i128;
typedef unsigned __int128 u128;
// formal c(x^e) for integer x: 1 + sum_{3i<e} (x^{e-3i} - x^{e-3i-1})
i128 pw(i128 x,int e){i128 r=1;while(e--)r*=x;return r;}
i128 cf(i128 x,int e){i128 t=1;for(int i=0;3*i<e;i++){int m=e-3*i;t+=pw(x,m)-pw(x,m-1);}return t;}
int main(int argc,char**argv){
  int a=atoi(argv[1]),b=atoi(argv[2]); long N=atol(argv[3]);
  long cnt=0;
  for(long p=2;p<=N;p++){
    i128 P=pw(p,a), cP=cf(p,a);
    for(long q=p+1;q<=N;q++){
      i128 R=pw(q,b), cR=cf(q,b);
      i128 Q=P*R; i128 d=Q-cP*cR;
      if(d<=0) continue;
      i128 num=2*(Q-1);
      if(num%d==0){ long k=(long)(num/d); printf("p=%ld q=%ld k=%ld\n",p,q,k); cnt++; if(cnt>40) return 0;}
    }
  }
  return 0;
}
