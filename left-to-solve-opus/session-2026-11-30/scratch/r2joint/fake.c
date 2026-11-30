// search integer bases 2<=p<q<=N (and also p>q via swapping exponents) for delta(Q) | 2(Q-1)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
typedef unsigned __int128 u128;
typedef unsigned long long u64;
static u64 M1=0xffffffffffffffc5ULL; // prime 2^64-59
static u64 mulm(u64 a,u64 b,u64 m){return (u64)((u128)a*b%m);}
static u64 powm(u64 a,int e,u64 m){u64 r=1%m;a%=m;while(e--) r=mulm(r,a,m);return r;}
static u64 cm(u64 p,int e,u64 m){ // c(p^e) mod m
  u64 s=1%m; int k=e;
  while(k>0){ u64 t=(u64)(((u128)powm(p,k,m)+m-powm(p,k-1,m))%m); s=(u64)(((u128)s+t)%m); k-=3;}
  return s;}
static double cr(double p,int e){ // c(p^e)/p^e
  double s=pow(p,-e); int k=e;
  while(k>0){ s+= pow(p,k-e)-pow(p,k-1-e); k-=3;} return s;}
int main(int argc,char**argv){
  int N=atoi(argv[1]); int a=atoi(argv[2]); int b=atoi(argv[3]);
  u64 mods[2]={M1, 0xffffffffffffff43ULL};
  long cnt=0;
  for(u64 p=2;p<=N;p++){
    double rp=cr(p,a);
    for(u64 q=2;q<=N;q++){ if(q==p) continue;
      double r=rp*cr(q,b); double dQ=1-r; // delta/Q
      double Qd=pow((double)p,a)*pow((double)q,b); double Xf=2.0*(1-1/Qd)/dQ;
      long X=lround(Xf);
      if(fabs(Xf-X)>1e-3) continue;
      int ok=1;
      for(int t=0;t<2;t++){u64 m=mods[t];
        u64 Q=mulm(powm(p,a,m),powm(q,b,m),m);
        u64 c=mulm(cm(p,a,m),cm(q,b,m),m);
        u64 d=(u64)(((u128)Q+m-c)%m);
        u64 lhs=mulm((u64)X%m,d,m); u64 rhs=mulm(2,(u64)(((u128)Q+m-1)%m),m);
        if(lhs!=rhs){ok=0;break;}
      }
      if(ok){ printf("%llu %d %llu %d X=%ld\n",p,a,q,b,X); cnt++;}
    }
  }
  fprintf(stderr,"done a=%d b=%d cnt=%ld\n",a,b,cnt);
}
