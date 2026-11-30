#include <stdio.h>
#include <stdlib.h>
typedef long long ll; typedef __int128 i128;
ll gcdll(ll a,ll b){while(b){ll t=a%b;a=b;b=t;}return a;}
int main(int argc,char**argv){
  ll PM=atoll(argv[1]); ll c1=0,c2=0;
  for(ll p=2;p<=PM;p++){ ll cp=p*p-p+1;
    for(ll q=p+1;q<p*p*p;q++){
      ll g=gcdll(p-1,q-1);
      i128 T=((i128)(p-1)*q*q+(i128)(q-1)*cp)/g;
      if((i128)q*q>2*(i128)p*p*p) break;
      if((2*((i128)p*p*p-q))%T==0){ c1++; 
        int both = (2*((i128)q*q*q-p))%T==0;
        if(both) c2++;
        if(c1<=40) printf("p=%lld q=%lld g=%lld t=%lld both=%d\n",p,q,g,(ll)(2*((i128)p*p*p-q)/T),both);
      }
    }
  }
  printf("T|2(p^3-q): %lld ; both: %lld\n",c1,c2);
}
