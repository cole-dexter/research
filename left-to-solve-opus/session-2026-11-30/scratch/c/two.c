// Two-prime-power search for s>=7: Q = p^e * q^f, p<q primes = 2 mod 3, s prime = 1 mod 6.
// Necessary: D=X c(p^e)-s p^e >0, q in (A/D-2, A/D+1) with A=X c(p^e), q | A-2.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 i128;
static char *comp;
static void pr128(i128 x){ char b[64]; int n=0; if(x==0){printf("0");return;} if(x<0){putchar('-');x=-x;} while(x){b[n++]='0'+(int)(x%10);x/=10;} while(n--)putchar(b[n]); }
static i128 cpe(long p,int e){ i128 s=1; int k=e; while(k>0){ i128 t=1; for(int i=0;i<k-1;i++) t*=p; s+= t*p - t; k-=3;} return s; }
int main(int argc,char**argv){
  long N=atol(argv[1]); int e=atoi(argv[2]);
  long SM=2*N+10;
  comp=calloc(SM+1,1);
  for(long i=2;i*i<=SM;i++) if(!comp[i]) for(long j=i*i;j<=SM;j+=i) comp[j]=1;
  long *S=malloc(sizeof(long)*(SM/3+10)); long ns=0;
  for(long s=7;s<=SM;s++) if(!comp[s] && s%6==1) S[ns++]=s;
  long pairs=0,cand=0;
  for(long p=5;p<=N;p++){
    if(comp[p]||p%3!=2) continue;
    i128 pe=1; for(int i=0;i<e;i++) pe*=p;
    i128 c=cpe(p,e);
    for(long i=0;i<ns;i++){
      long s=S[i]; if(s>=2*p) break;
      i128 X=s+2, A=X*c, D=A-(i128)s*pe;
      if(D<=0) break;
      pairs++;
      if(D==2){ printf("PRIMEPOWER SOLUTION p=%ld e=%d s=%ld\n",p,e,s); continue; }
      i128 R=A/D;
      for(i128 q=R-2;q<=R+2;q++){
        if(q<=p) continue;
        if(!(q*D > A-2*D && q*D < A+D)) continue;
        if(q%3!=2) continue;
        if((A-2)%q!=0) continue;
        cand++;
        printf("CAND p=%ld e=%d s=%ld q=",p,e,s); pr128(q); printf("\n");
      }
    }
  }
  fprintf(stderr,"e=%d N=%ld pairs=%ld cand=%ld\n",e,N,pairs,cand);
}
