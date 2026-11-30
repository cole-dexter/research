#include <stdio.h>
#include <stdlib.h>
typedef __int128 i128;
int main(int argc,char**argv){
  long N=atol(argv[1]);
  long cnt=0;
  for(long p=2;p<=N;p++){
    i128 g1=(i128)p*p-p+1;
    for(long q=p+1;q<=N;q++){
      i128 g2=(i128)q*q-q+1;
      i128 Q=(i128)p*p*q*q;
      i128 c=g1*g2;
      i128 d=Q-c;
      i128 num=2*(Q-1);
      if(num%d==0){
        long X=(long)(num/d);
        cnt++;
        if(cnt<200) printf("p=%ld q=%ld X=%ld %s\n",p,q,X,(X%2)?"ODD":"");
      }
    }
  }
  printf("total %ld\n",cnt);
}
