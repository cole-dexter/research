#include <stdio.h>
#include <stdlib.h>
typedef long long ll; typedef __int128 i128;
ll gcdll(ll a,ll b){while(b){ll t=a%b;a=b;b=t;}return a;}
int main(int argc,char**argv){
  ll G=atoll(argv[1]), SM=atoll(argv[2]);
  ll cnt=0;
  for(ll g=1;g<=G;g++) for(ll S=2;S<=SM;S++) for(ll P=1;4*P<S*S;P++){
    if(gcdll(S,P)!=1) continue;
    i128 num=2*(3*(i128)g*P*P+5*(i128)S*P-(i128)S*S*S);
    if(num<=0) continue;
    i128 den=(i128)g*g*P*S+3*(i128)g*P+S;
    if(num%den==0){
      ll K=(ll)(num/den);
      i128 disc=(i128)S*S-4*P; ll r=(ll)__builtin_sqrtl((long double)disc); while((i128)r*r>disc) r--; while((i128)(r+1)*(r+1)<=disc) r++;
      int sq = ((i128)r*r==disc);
      int yint = ((K+2*(i128)S*S-4*P)%P)==0;
      if(cnt<60) printf("g=%lld S=%lld P=%lld K=%lld square=%d yint=%d\n",g,S,P,K,sq,yint);
      cnt++;
    }
  }
  printf("total %lld\n",cnt);
}
