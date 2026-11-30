#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <algorithm>
using U = std::uint64_t;
using W = unsigned __int128;
using I = __int128;
constexpr W cutoff = W(10'000'000'000ULL) * 1'000'000'000'000'000ULL;
constexpr U gap_limit = 4096;
constexpr W table_end = 7'239'182'861'878ULL;
constexpr std::array<U, 26> primes {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101};
U cores=0, multiples=0, integrals=0, untested=0, prime_ends=0, terms=0, witnesses=0;
std::string show(W n) { std::string s; do { s += '0'+static_cast<int>(n%10); n/=10; } while(n); std::reverse(s.begin(),s.end()); return s; }
U powmod(U a,U d,U n){U x=1;for(;d;d>>=1, a=(W)a*a%n)if(d&1)x=(W)x*a%n;return x;}
bool prime(U n) {
    for(U p : {2,3,5,7,11,13,17,19,23,29,31,37}) if(n%p==0) return n==p;
    if(n<2)return false;
    U d=n-1; int s=0; while(d%2==0){d/=2;++s;}
    for(U base:{2ULL,325ULL,9375ULL,28178ULL,450775ULL,9780504ULL,1795265022ULL}){
        if(base%n==0)continue;
        U x=powmod(base%n,d,n); if(x==1 || x==n-1)continue;
        bool pass=false;
        for(int j=1;j<s;++j){x=(W)x*x%n;if(x==n-1){pass=true;break;}}
        if(!pass)return false;
    }
    return true;
}
W inverse(W a,W m) {
    if(m==1)return 0;
    I x=0,y=1; W old=m,rem=a%m;
    while(rem){W q=old/rem,r=old%rem;I z=x-(I)q*y;old=rem;rem=r;x=y;y=z;}
    if(old!=1)return m;
    return x<0 ? (W)(x+(I)m) : (W)x;
}
void check_core(W b,W shifted,U last,bool repeated) {
    ++cores; if(repeated)++multiples;
    W den=2*b-shifted;
    W g0=inverse(shifted,den);
    if(den>1 && g0==den)return;
    if(g0==0)g0=den;
    for(W g=g0;g<=gap_limit;g+=den){
        if(g%2!=0)continue;
        W p=(shifted*g-1)/den;
        if(p<last || p<3 || (!repeated && p!=last) || p<=table_end/b)continue;
        ++integrals;
        if(p+g>UINT64_MAX){++untested; continue;}
        if(!prime((U)p)||!prime((U)(p+g)))continue;
        ++prime_ends;
        bool gap=true;
        for(U j=2;j<g;j+=2)if(prime((U)p+j)){gap=false;break;}
        if(!gap)continue;
        ++terms;
        if(den*p!=shifted*g-1)std::abort();
        ++witnesses;
        std::cout<<"WITNESS b="<<show(b)<<" p="<<show(p)<<" g="<<show(g)<<std::endl;
    }
}
void enumerate(unsigned start,W b,W shifted,U last,bool repeated) {
    check_core(b,shifted,last,repeated);
    for(unsigned i=start;i+1<primes.size();++i) {
        W bp=b,sp=shifted;
        for(unsigned e=1;bp<=cutoff/primes[i];++e) {
            bp*=primes[i];sp*=primes[i+1];
            if(sp>=2*bp)break;
            enumerate(i+2,bp,sp,primes[i],repeated || e>=2);
        }
    }
}
int main(){
    enumerate(0,1,1,1,false);
    std::cout<<"b_bound "<<show(cutoff)<<" largest_core_prime 97 gap_cap "<<gap_limit<<" k_lower "<<show(table_end)
             <<" cores "<<cores<<" repeated_cores "<<multiples<<" integral_nonsquare_candidates "<<integrals
             <<" p_plus_g_above_uint64 "<<untested<<" prime_ends "<<prime_ends<<" terms "<<terms<<" witnesses "<<witnesses<<'\n';
}
