#include <stdio.h>
#include <stdlib.h>
typedef long long ll; typedef __int128 i128;
ll gcdll(ll a,ll b){while(b){ll t=a%b;a=b;b=t;}return a;}
int main(int argc,char**argv){
  ll PM=atoll(argv[1]); ll QM=(ll)(1.4143*PM*__builtin_sqrt((double)PM))+10;
  char*s=calloc(QM+1,1); for(ll i=2;i*i<=QM;i++) if(!s[i]) for(ll j=i*i;j<=QM;j+=i) s[j]=1;
  ll *pr=malloc(sizeof(ll)*(QM/4+100)); ll np=0; for(ll i=5;i<=QM;i++) if(!s[i]&&i%3==2) pr[np++]=i;
  ll hits=0, pairs=0;
  for(ll ip=0;ip<np && pr[ip]<=PM;ip++){ ll p=pr[ip]; ll cp=p*p-p+1; i128 R=2*((i128)p*p*p);
    for(ll iq=ip+1;iq<np;iq++){ ll q=pr[iq]; if((i128)q*q>=R) break; pairs++;
      ll g=gcdll(p-1,q-1);
      i128 T=((i128)(p-1)*q*q+(i128)(q-1)*cp)/g;
      if((2*((i128)p*p*p-q))%T==0){ hits++; printf("HIT p=%lld q=%lld\n",p,q);} }
  }
  printf("PM=%lld pairs=%lld hits=%lld\n",PM,pairs,hits);
}
