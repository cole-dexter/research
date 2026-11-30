#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
typedef __int128 i128;
// c(p^e) formula for integer base
static i128 cpe(i128 p,int e){ i128 s=1; for(int i=0;3*i<e;i++){int k=e-3*i; i128 pk=1; for(int t=0;t<k-1;t++) pk*=p; s+= pk*p - pk;} return s;}
static i128 pw(i128 p,int e){i128 r=1; while(e--) r*=p; return r;}
int main(int argc,char**argv){
  int a=atoi(argv[1]), b=atoi(argv[2]); long P=atol(argv[3]); double qexp=atof(argv[4]); double qc=atof(argv[5]);
  long cnt=0;
  for(long p=2;p<=P;p++){
    i128 Cp=cpe(p,a), pa=pw(p,a);
    double qmaxd = qc*__builtin_pow((double)p,qexp);
    long qmax=(long)qmaxd+2;
    for(long q=p+1;q<=qmax;q++){
      i128 Cq=cpe(q,b), qb=pw(q,b);
      i128 Q=pa*qb, c=Cp*Cq, d=Q-c;
      if(d>0 && (2*(c-1))%d==0){ long s=(long)((2*(c-1))/d); printf("a=%d b=%d p=%ld q=%ld s=%ld\n",a,b,p,q,s); cnt++;}
    }
  }
  fprintf(stderr,"done %d %d cnt=%ld\n",a,b,cnt);
}
