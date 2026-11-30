#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using U = uint64_t;
using W = __uint128_t;
U mul(U a,U b,U m){return (W)a*b%m;}
U power(U a,U b,U m){U s=1;while(b){if(b&1)s=mul(s,a,m);a=mul(a,a,m);b>>=1;}return s;}
bool prime(U n){if(n<2)return false; for(unsigned p:{2,3,5,7,11,13,17,19,23,29,31,37})if(n%p==0)return n==p;
 U d=n-1;int s=0;while(d%2==0){d/=2;s++;}
 for(U b:{2ULL,325ULL,9375ULL,28178ULL,450775ULL,9780504ULL,1795265022ULL}){if(b%n==0)continue;U a=power(b%n,d,n);if(a==1||a==n-1)continue;bool pass=false;for(int j=1;j<s;j++){a=mul(a,a,n);if(a==n-1){pass=true;break;}}if(!pass)return false;}return true;}
U inv(U a,U m){if(m==1)return 0;int64_t x=1,y=0;U b=m;a%=m;while(b){U q=a/b,r=a%b;int64_t t=x-(int64_t)q*y;x=y;y=t;a=b;b=r;}return (x%(int64_t)m+m)%m;}
int main(int argc,char**argv){int N=atoi(argv[1]);U G=strtoull(argv[2],0,10), lower=strtoull(argv[3],0,10);
 std::vector<int> sp(N+301);std::vector<int> primes;
 for(int i=2;i<(int)sp.size();i++){if(!sp[i]){sp[i]=i;primes.push_back(i);}for(int p:primes){if(p>sp[i]||1LL*i*p>=(int)sp.size())break;sp[i*p]=p;}}
 std::vector<unsigned char> gap(N+1);for(size_t j=0;j+1<primes.size()&&primes[j]<=N;j++){int g=primes[j+1]-primes[j];if(g>255)abort();gap[primes[j]]=g;}
 U pairs=0, terms=0,nonsq=0,eligible=0;
 for(int b=1;b<=N;b++){if(b%4==0||b%9==0)continue;U r=1;int t=b,prev=0;bool rep=false;while(t>1){int p=sp[t];rep|=p==prev;prev=p;r*=p+gap[p];t/=p;}
 if(r>=2ULL*b)continue;U D=2ULL*b-r;if((W)r*G*b <= (W)lower*D)continue;if(std::gcd(D,r)>1)continue;
 U start=inv(r,D);if(start==0)start=D;eligible++;
 for(U g=start;g<=G;g+=D){if(g%2)continue;U p=(r*g-1)/D;if(p<3||(p&1)==0||(W)p*b<=lower)continue;if(!prime(p)||!prime(p+g))continue;pairs++;bool consecutive=true;for(U j=2;j<g;j+=2){if(prime(p+j)){consecutive=false;break;}}if(!consecutive)continue;terms++;
 if(rep|| b%p==0){nonsq++; std::cout<<"WITNESS b="<<b<<" p="<<p<<" g="<<g<<" r="<<r<<std::endl;} else if(terms<25)std::cout<<"squarefree b="<<b<<" p="<<p<<" g="<<g<<std::endl;}}
 std::cout<<"cores "<<N<<" gap "<<G<<" threshold "<<lower<<" eligible "<<eligible<<" consecutive "<<terms<<" prime_pairs "<<pairs<<" nonsquarefree "<<nonsq<<std::endl;}
