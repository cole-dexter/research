#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef __int128 i128;
static int issq(i128 n, i128 *r){
  if(n<0) return 0;
  long double x=sqrtl((long double)n);
  i128 y=(i128)x;
  while(y*y>n) y--;
  while((y+1)*(y+1)<=n) y++;
  *r=y; return y*y==n;
}
int main(int argc,char**argv){
  long N=atol(argv[1]);
  long cnt=0;
  for(long p=2;p<=N;p++){
    i128 g=(i128)p*p-p+1;
    for(long X=1;X<=2*p+2;X++){
      i128 A=(i128)2*p*p-(i128)X*(p-1);
      if(A<=0) break;
      i128 B=(i128)X*g, C=(i128)X*g-2;
      i128 disc=B*B-4*A*C, r;
      if(!issq(disc,&r)) continue;
      for(int sg=-1;sg<=1;sg+=2){
        i128 num=B+sg*r;
        if(num%(2*A)) continue;
        i128 q=num/(2*A);
        if(q>p){
          cnt++;
          printf("p=%ld q=%lld X=%ld\n",p,(long long)q,X);
        }
      }
    }
  }
  printf("total %ld\n",cnt);
}
