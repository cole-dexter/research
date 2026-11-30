#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(int argc,char**argv){ long T=atol(argv[1]);
  // r2+[t] = #{i,j>=1: i^2+j^2=t}
  int *r=calloc(T+1,sizeof(int));
  for(long i=1;i*i<T;i++) for(long j=1;i*i+j*j<=T;j++) r[i*i+j*j]++;
  long ND=0; long worst_margin=1L<<40; long wt=0;
  for(long t=1;t<=T;t++){ ND+=r[t]; if(!r[t]) continue;
    long m=(long)floor(sqrt((double)t)); while(m*m>t)m--; while((m+1)*(m+1)<=t)m++;
    long lhs=2*m; long rhs=(long)floor(4*sqrt((double)ND/M_PI));
    if(lhs-rhs<worst_margin){worst_margin=lhs-rhs;wt=t;}
    if(rhs>lhs) {printf("VIOLATION t=%ld ND=%ld m=%ld rhs=%ld\n",t,ND,m,rhs);}
  }
  printf("worst margin %ld at t=%ld\n",worst_margin,wt);
}
