#include <stdio.h>
#include <stdlib.h>
typedef __int128 i128;
static i128 cpe(i128 p,int e){ i128 s=1; for(int i=0;3*i<e;i++){int k=e-3*i; i128 pk=1; for(int t=0;t<k-1;t++) pk*=p; s+= pk*p - pk;} return s;}
static i128 pw(i128 p,int e){i128 r=1; while(e--) r*=p; return r;}
int main(int argc,char**argv){
  int a=atoi(argv[1]), b=atoi(argv[2]), c3=atoi(argv[3]); long N=atol(argv[4]); int oddonly=atoi(argv[5]);
  long cnt=0;
  for(long p=2;p<=N;p++){ if(oddonly && p%2==0) continue;
   i128 Cp=cpe(p,a), pa=pw(p,a);
   for(long q=p+1;q<=N;q++){ if(oddonly && q%2==0) continue;
    i128 Cq=cpe(q,b), qb=pw(q,b);
    for(long r=q+1;r<=N;r++){ if(oddonly && r%2==0) continue;
      i128 Cr=cpe(r,c3), rc=pw(r,c3);
      i128 Q=pa*qb*rc, c=Cp*Cq*Cr, d=Q-c;
      if(d>0 && (2*(Q-1))%d==0){ long x=(long)((2*(Q-1))/d); printf("%d %d %d : %ld %ld %ld x=%ld\n",a,b,c3,p,q,r,x); cnt++;}
    }}}
  fprintf(stderr,"done cnt=%ld\n",cnt);
}
