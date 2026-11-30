// Segmented sieve for H(n): n = m*k with m <= k <= 2m (n has a middle divisor),
// equivalently Odd(A237271(n)) (Lean: T n (rowLen n) != 0).
// Records first occurrence of maximal runs of each exact length.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#define MAXL 128
#define SEG (1u<<20)
typedef uint64_t u64;
static u64 isqrt64(u64 x){ u64 r=(u64)sqrtl((long double)x); while(r*r>x) r--; while((r+1)*(r+1)<=x) r++; return r; }
typedef struct { u64 B0,B1; u64 first[MAXL+1]; u64 pre, suf; int all; u64 longcount; } Job;
static void sieve(u64 lo, u64 hi, unsigned char *a){
  // independent criterion: T(n) = #{odd d|n, d<sqrt(2n)} - #{odd d|n, d>sqrt(2n)}  (Lean T n (rowLen n))
  static __thread short *t=0; if(!t) t=malloc(sizeof(short)*SEG);
  memset(t,0,sizeof(short)*(hi-lo));
  u64 dmax = isqrt64(2*(hi-1));
  for(u64 d=1; d<=dmax; d+=2){ // n=d*e, e > d/2
    u64 e0 = d/2+1; u64 e1=(hi-1)/d; u64 el=(lo+d-1)/d; if(el>e0) e0=el; if(e0>e1) continue;
    for(u64 n=d*e0; n<hi; n+=d) t[n-lo]++;
  }
  u64 emax = isqrt64((hi-1)/2);
  for(u64 e=1; e<=emax; e++){ // n=d*e, d odd, d > 2e
    u64 d0 = 2*e+1; u64 dl=(lo+e-1)/e; if(dl>d0){ d0=dl; if(d0%2==0) d0++; }
    for(u64 n=d0*e; n<hi; n+=2*e) t[n-lo]--;
  }
  for(u64 i=0;i<hi-lo;i++) a[i] = (t[i]!=0);
}
static void *work(void *arg){
  Job *J=(Job*)arg; unsigned char *a=malloc(SEG);
  for(int i=0;i<=MAXL;i++) J->first[i]=0;
  J->pre=0; J->suf=0; J->all=1; J->longcount=0;
  int inpre=1; u64 runstart=0; int inrun=0;
  for(u64 lo=J->B0; lo<J->B1; lo+=SEG){
    u64 hi=lo+SEG; if(hi>J->B1) hi=J->B1;
    sieve(lo,hi,a);
    for(u64 i=0;i<hi-lo;i++){
      u64 n=lo+i;
      if(a[i]){ if(!inrun){inrun=1; runstart=n;} }
      else {
        J->all=0;
        if(inrun){
          inrun=0; u64 L=n-runstart;
          if(inpre && runstart==J->B0){ J->pre=L; }
          else { if(L>MAXL){ fprintf(stderr,"long run %llu at %llu\n",(unsigned long long)L,(unsigned long long)runstart); L=MAXL;}
                 if(J->first[L]==0) J->first[L]=runstart; if(L>=12) fprintf(stdout,"RUN start=%llu len=%llu\n",(unsigned long long)runstart,(unsigned long long)L); }
        }
        inpre=0;
      }
    }
  }
  if(inrun){ J->suf = J->B1 - runstart; if(runstart==J->B0) {J->pre=J->suf;} }
  free(a); return NULL;
}
int main(int argc,char**argv){
  u64 N=strtoull(argv[1],0,10); int T=atoi(argv[2]); u64 BS=strtoull(argv[3],0,10);
  u64 first[MAXL+1]; memset(first,0,sizeof first);
  u64 carry_start=0, carry_len=0; // run continuing into the next block
  u64 B=1;
  Job *jobs=malloc(sizeof(Job)*T); pthread_t *th=malloc(sizeof(pthread_t)*T);
  while(B<N){
    int nt=0;
    for(;nt<T && B<N;nt++){ jobs[nt].B0=B; jobs[nt].B1=(B+BS<N)?B+BS:N; B=jobs[nt].B1; pthread_create(&th[nt],0,work,&jobs[nt]); }
    for(int t=0;t<nt;t++){
      pthread_join(th[t],0); Job*J=&jobs[t];
      for(int L=1;L<=MAXL;L++) if(J->first[L] && (!first[L] || J->first[L]<first[L])) first[L]=J->first[L];
      if(J->all){ if(carry_len==0) carry_start=J->B0; carry_len += J->B1-J->B0; continue; }
      // close the carry combined with the prefix
      u64 L = carry_len + J->pre;
      if(L>0){ u64 s = carry_len? carry_start : J->B0; if(L>MAXL)L=MAXL; if(!first[L]||s<first[L]) first[L]=s; }
      carry_len = J->suf; carry_start = J->B1 - J->suf;
    }
    fprintf(stderr,"done up to %llu\n",(unsigned long long)B);
    printf("# up to %llu:",(unsigned long long)B);
    for(int L=1;L<=MAXL;L++) if(first[L]) printf(" a(%d)=%llu",L,(unsigned long long)first[L]);
    printf("\n"); fflush(stdout);
  }
  // final carry: run reaching N is not known to be maximal; report separately
  if(carry_len) printf("# unterminated run at end: start %llu len>=%llu\n",(unsigned long long)carry_start,(unsigned long long)carry_len);
  return 0;
}
