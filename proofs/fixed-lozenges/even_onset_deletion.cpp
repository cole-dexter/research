// Independent small-order check through 20 using rooted ratios on the actual honeycomb.
// It extracts only the two top-span contributions at each side threshold.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <string>

using Z=__int128_t;
using Row=std::array<Z,21>;
int side;
bool taken[2][16][16];
long long states;
Row branch(bool down, int a, int b, int c,int depth){
    ++states;
    Row ans{},sum{}; ans[0]=1;
    if(depth==0)return ans;
    taken[down][a][b]=true;
    for(int ax=0;ax<3;++ax){
        std::array<int,3> pos{a,b,c};
        pos[ax]+=down?1:-1;
        if(pos[ax]<0||taken[!down][pos[0]][pos[1]])continue;
        auto child=branch(!down,pos[0],pos[1],pos[2],depth-1);
        for(int j=0;j<depth;++j)sum[j]+=child[j];
    }
    for(int j=1;j<=depth;++j)
        for(int p=0;p<j;++p)ans[j]+=sum[p]*ans[j-p-1];
    taken[down][a][b]=false;
    return ans;
}
std::string dec(Z x){
    if(x<0)return "-"+dec(-x);
    if(x<10)return std::to_string(static_cast<int>(x));
    return dec(x/10)+std::to_string(static_cast<int>(x%10));
}
int main(){
    std::array<Row,13> vals{};
    for(side=0;side<=12;++side){
        int deg=std::min(20,2*(side+1));
        std::map<std::array<int,3>,int> groups;
        for(int a=0;a<side-1;++a)for(int b=0;b<side-1-a;++b){
            std::array<int,3> t={a,b,side-2-a-b};
            std::sort(t.begin(),t.end());++groups[t];
        }
        for(auto [t,m]:groups){
            auto q=branch(true,t[0],t[1],t[2],deg);
            for(int j=0;j<=deg;++j)vals[side][j]+=m*q[j];
        }
    }
    for(int r=1;r<=10;++r){
        auto span=[&](int k){return 3*vals[r][k]-3*vals[r+1][k]+vals[r+2][k]-vals[r-1][k];};
        const Z A=span(2*r-1),B=span(2*r);
        const Z edges=r>=2?3*(r-1)*(r-2)/2:0;
        Z num=2*r*edges*A-(2*r-1)*B,den=2*r*(2*r-1);
        assert(num%den==0);
        std::cout << r << ' ' << dec(A) << ' ' << dec(B) << ' ' << dec(num/den) << '\n';
    }
    std::cerr << "path states " << states << '\n';
}
