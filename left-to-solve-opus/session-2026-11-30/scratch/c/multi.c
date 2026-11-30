// Window search over odd squarefull Q' (>=2 prime powers, primes = 5 mod 6, exps != 1 mod 3), Q'<=B.
// For each prime s = 1 mod 6 with D=Xc'-sQ'>0, candidates q in (A/D-2,A/D+1), q>P+(Q'), q=2 mod 3, q | A-2.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef __int128 i128;
typedef unsigned long long u64;
static long *pr; static long npr; static long *S; static long ns;
static double B; static long pairs=0,cand=0,nq=0;
static void pr128(i128 x){ char b[64]; int n=0; if(x==0){printf("0");return;} if(x<0){putchar('-');x=-x;} while(x){b[n++]='0'+(int)(x%10);x/=10;} while(n--)putchar(b[n]); }
static i128 cpe(long p,int e){ i128 s=1; int k=e; while(k>0){ i128 t=1; for(int i=0;i<k-1;i++) t*=p; s+= t*p - t; k-=3;} return s; }
static int fe[64]; static long fp[64];
static void check(i128 Q,i128 c,int depth,long p1,long P){
  nq++;
  for(long i=0;i<ns;i++){
    long s=S[i]; if(s>=2*p1) break;
    i128 X=s+2, A=X*c, D=A-(i128)s*Q;
    if(D<=0) break;
    pairs++;
    if(D==2){ printf("QPRIME SOLUTION s=%ld Q=",s); pr128(Q); printf("\n"); continue; }
    i128 R=A/D;
    for(i128 q=R-2;q<=R+2;q++){
      if(q<=P) continue;
      if(!(q*D > A-2*D && q*D < A+D)) continue;
      if(q%3!=2) continue;
      if((A-2)%q!=0) continue;
      cand++;
      printf("CAND s=%ld q=",s); pr128(q); printf(" fac=");
      for(int j=0;j<depth;j++) printf("%ld^%d,",fp[j],fe[j]);
      printf("\n");
    }
  }
}
static void rec(long idx,i128 Q,i128 c,int depth,long p1,long P){
  if(depth>=2) check(Q,c,depth,p1,P);
  for(long j=idx;j<npr;j++){
    long p=pr[j];
    if((double)Q*(double)p*(double)p > B) break;
    i128 q=(i128)p*p; int e=2;
    while((double)Q*(double)q <= B){
      if(e%3!=1){
        fp[depth]=p; fe[depth]=e;
        rec(j+1,Q*q,c*cpe(p,e),depth+1,depth==0?p:p1,p);
      }
      q*=p; e++;
    }
  }
}
int main(int argc,char**argv){
  B=atof(argv[1]);
  long PM=(long)sqrt(B/25.0)+10;
  char *comp=calloc(PM+1,1);
  for(long i=2;i*i<=PM;i++) if(!comp[i]) for(long j=i*i;j<=PM;j+=i) comp[j]=1;
  pr=malloc(sizeof(long)*(PM/2+10)); npr=0;
  for(long p=5;p<=PM;p++) if(!comp[p]&&p%3==2) pr[npr++]=p;
  long SM=2*(long)sqrt(B/121.0)+10; // p1 <= sqrt(B/p2^2) <= sqrt(B/121)
  char *c2=calloc(SM+1,1);
  for(long i=2;i*i<=SM;i++) if(!c2[i]) for(long j=i*i;j<=SM;j+=i) c2[j]=1;
  S=malloc(sizeof(long)*(SM/3+10)); ns=0;
  for(long s=7;s<=SM;s++) if(!c2[s]&&s%6==1) S[ns++]=s;
  rec(0,1,1,0,0,0);
  fprintf(stderr,"B=%g Qprimes=%ld pairs=%ld cand=%ld\n",B,nq,pairs,cand);
}
