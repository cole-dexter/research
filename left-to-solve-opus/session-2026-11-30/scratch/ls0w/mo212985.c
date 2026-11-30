#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
// sieve up to N; prime sums P_k; check triangular; then check nonprime sum
int main(int argc,char**argv){
  long N=atol(argv[1]); char*comp=calloc(N+1,1); comp[0]=comp[1]=1;
  for(long i=2;i*i<=N;i++) if(!comp[i]) for(long j=i*i;j<=N;j+=i) comp[j]=1;
  // prefix prime sums array for nonprime check: Q(n) = n(n+1)/2 - primesum(n)
  // we need for candidate S: is there nonprime n with Q(n)=S. Q nondecreasing; binary search over n in [1,N]
  // precompute primesum prefix as uint64 (N up to 2e8 => 1.6GB too big) -> instead store only for n up to M=sqrt(2*Smax)*2
  unsigned __int128 P=0; long cnt=0;
  long M = N; // Q needs n ~ sqrt(2S) * ~1 ; S up to ~N^2/(2 ln N) -> n ~ N/sqrt(ln N) < N
  uint64_t *ps = malloc((M+1)*sizeof(uint64_t)); uint64_t s=0; for(long i=0;i<=M;i++){ if(!comp[i]) s+=i; ps[i]=s; }
  for(long p=2;p<=N;p++){ if(comp[p]) continue; P+=p; 
    uint64_t S=(uint64_t)P; long double r = sqrtl(8.0L*S+1); uint64_t q=(uint64_t)r; while(q*q> 8*S+1) q--; while((q+1)*(q+1)<=8*S+1) q++;
    if(q*q==8*S+1){ cnt++;
      // binary search n with Q(n)=S, Q(n)= n(n+1)/2 - ps[n]
      long lo=1, hi=M; while(lo<hi){ long mid=(lo+hi)/2; uint64_t Q=(uint64_t)mid*(mid+1)/2 - ps[mid]; if(Q<S) lo=mid+1; else hi=mid; }
      // Q(n) for nonprime n; Q constant across primes; check n=lo and neighbours where Q equals S and n nonprime
      int ok=0; for(long n=lo; n<=M && n<lo+1000; n++){ uint64_t Q=(uint64_t)n*(n+1)/2 - ps[n]; if(Q>S) break; if(Q==S && comp[n]) {ok=1; printf("COMMON S=%llu prime_end=%ld nonprime_end=%ld\n",(unsigned long long)S,p,n);} }
      if(cnt<30) printf("triangular prime-sum S=%llu (end prime %ld) nonprime-match=%d\n",(unsigned long long)S,p,ok);
    }
  }
  printf("done N=%ld triangular prime sums=%ld\n",N,cnt);
}
