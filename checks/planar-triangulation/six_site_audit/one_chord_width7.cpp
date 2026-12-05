#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <vector>
#include <numeric>
#include <cassert>
using std::array;
using std::vector;
using std::set;
using Integer=long long;
using Form=array<Integer,4>;
using Matrix=array<Form,3>;
using Triple=array<Integer,3>;
Form normal(Form a) {
    Integer g=0;
    for(auto v:a) g=std::gcd(g,v);
    if(!g) return a;
    for(auto v:a) if(v){if(v<0)g=-g;break;}
    for(auto& v:a)v/=g;
    return a;
}
Integer determinant(const Matrix& m){
    return m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])
        -m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])
        +m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]);
}
Form point(const Matrix& m){
    Form u{}; u[3]=determinant(m);
    for(int j=0;j<3;++j){
        auto v=m;
        for(int i=0;i<3;++i)v[i][j]=-v[i][3];
        u[j]=determinant(v);
    }
    return u;
}
Integer evaluate(const Form& a,const Form& x){return std::inner_product(a.begin(),a.end(),x.begin(),0LL);}
void test(Matrix m,int rank,const vector<Form>& slopes, set<Form>& accepted) {
    // Complete to independent coordinates. The RHS can then parameterize the free directions.
    int dim=3-rank;
    for(unsigned mask=0;mask<8;++mask){
        if(__builtin_popcount(mask)!=dim) continue;
        int z=rank;
        for(int j=0;j<3;++j)if(mask&(1U<<j)){ m[z]={}; m[z++][j]=1;}
        if(!determinant(m))continue;
        array<Form,4> samples{}; samples[0]=point(m);
        for(int k=1;k<=dim;++k){
            auto v=m;v[rank+k-1][3]=1;samples[k]=point(v);
        }
        array<Form,14> record{};
        for(int i=0;i<14;++i)for(int j=0;j<=dim;++j)record[i][j]=evaluate(slopes[i],samples[j]);
        std::sort(record.begin(),record.end());
        for(auto i=record.begin();i<record.end();){
            auto j=std::upper_bound(i,record.end(),*i); if(j==i+1)return; i=j;
        }
        // Any affine family of positive dimension gives a failing independent audit.
        assert(dim==0);
        accepted.insert(normal(samples[0]));
        return;
    }
    // The selected hyperplanes have dependent linear parts, so some smaller subset already covers them.
}
int main(){
    int total=0;
    for(unsigned mask=1;mask<256;mask+=2){
        if(__builtin_popcount(mask)!=5)continue;
        vector<int> levels;
        for(int j=0;j<=7;++j)if((mask>>j)&1U)levels.push_back(j);
        for(auto repeated:levels){
            vector<int> y={repeated,repeated};for(auto j:levels)if(j!=repeated)y.push_back(j);
            array<Form,6> x{};x[1][3]=x[3][0]=x[4][1]=x[5][2]=1;
            vector<Form> slopes;
            for(int i=0;i<6;++i)for(int j=0;j<i;++j){
                if(y[i]==y[j])continue;
                Form a{};
                for(int k=0;k<4;++k)a[k]=420*(x[i][k]-x[j][k])/(y[i]-y[j]);
                slopes.push_back(a);
            }
            set<Form> uniq;
            for(auto a:slopes)for(auto b:slopes){
                Form d{};for(int k=0;k<4;++k)d[k]=a[k]-b[k];
                if(d[0]||d[1]||d[2])uniq.insert(normal(d));
            }
            vector<Form> equations(uniq.begin(),uniq.end());int n=equations.size();
            Matrix m{};set<Form> ok;
            test(m,0,slopes,ok);
            for(int i=0;i<n;++i){
                m[0]=equations[i];test(m,1,slopes,ok);
                for(int j=0;j<i;++j){
                    m[1]=equations[j];test(m,2,slopes,ok);
                    for(int k=0;k<j;++k){m[2]=equations[k];test(m,3,slopes,ok);}
                }
            }
            for(auto u:ok){
                std::cout<<"levels ";for(auto c:levels)std::cout<<c;std::cout<<" repeated "<<repeated<<" coordinates ";
                for(auto c:u)std::cout<<c<<' ';
                std::cout<<'\n'; ++total;
            }
        }
    }
    std::cout<<"points "<<total<<" positive-dimensional flats 0\n";
}
