#include <stdio.h>
#include <stdlib.h>
typedef long long ll; typedef __int128 i128;
ll gcdll(ll a,ll b){while(b){ll t=a%b;a=b;b=t;}return a;}
int main(int argc,char**argv){
  ll G=atoll(argv[1]), A=atoll(argv[2]);
  ll cnt=0;
  for(ll g=1;g<=G;g++) for(ll a=1;a<=A;a++) for(ll b=a+1;b<=A*20 && b<= 50*A;b++){
    if(gcdll(a,b)!=1) continue;
    i128 S=a+b,P=(i128)a*b;
    i128 num=2*(3*(i128)g*P*P+5*S*P-S*S*S);
    if(num<=0) continue;
    i128 den=(i128)g*g*P*S+3*(i128)g*P+S;
    if(num%den==0){
      ll K=(ll)(num/den);
      i128 yn=K+2*S*S-4*P; int yint=(yn%P==0);
      ll y = yint? (ll)(yn/P):-999;
      ll w = a*y-2*b;
      int tint = yint && w>0 && ((i128)g*w)%S==0;
      ll t = tint? (ll)(((i128)g*w)/S):-1;
      ll p=g*a+1,q=g*b+1;
      printf("g=%lld a=%lld b=%lld K=%lld y=%lld w=%lld t=%lld p=%lld q=%lld\n",g,a,b,K,y,w,t,p,q);
      cnt++;
    }
  }
  printf("total %lld\n",cnt);
}
