#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64; typedef __int128 i128; typedef unsigned __int128 u128;
static u64 X; static u64 *pr; static int np;
static long long cnt=0, hits=0, multihits=0;
static u64 cpe(u64 p,int e){ // c(p^e) exact, fits since p^e<=X
  u128 s=1; int i=0;
  while(3*i<e){ int k=e-3*i; u128 pk=1; for(int j=0;j<k-1;j++) pk*=p; s+= pk*(p-1); i++; }
  return (u64)s;
}
static void dfs(int idx,u64 Q,u128 cQ,int nf){
  if(Q>1){ cnt++; u128 d=(u128)Q-cQ; u128 num=2*((u128)Q-1);
    if(num%d==0){ hits++; if(nf>1){ multihits++; printf("MULTI Q=%llu N=%llu\n",Q,(u64)(num/d)); }
      else { u64 N=(u64)(num/d); if(N%2==1) printf("ODD-N single Q=%llu N=%llu\n",Q,N);} }
  }
  for(int i=idx;i<np;i++){ u64 p=pr[i]; if((u128)Q*p*p>X) break;
    u128 pe=(u128)p*p; int e=2;
    while((u128)Q*pe<=X){ dfs(i+1,(u64)(Q*pe),cQ*cpe(p,e),nf+1); pe*=p; e++; }
  }
}
int main(int argc,char**argv){
  X=(u64)strtod(argv[1],0); u64 L=1; while((L+1)*(L+1)<=X) L++;
  char*s=calloc(L+2,1); pr=malloc(sizeof(u64)*(L/2+10)); np=0;
  for(u64 i=2;i<=L;i++){ if(!s[i]){ if(i%3==2) pr[np++]=i; for(u64 j=i*i;j<=L;j+=i) s[j]=1; } }
  dfs(0,1,1,0);
  printf("X=%llu count=%lld hits=%lld multihits=%lld\n",X,cnt,hits,multihits);
}
