#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
struct Point { int x,y; };
using Sites = array<Point,6>;
using Triple = array<Point,3>;
struct Entry { Sites points; unsigned long long count=0; };
int det(Point a,Point b,Point c) {
    return (b.x-a.x)*(c.y-a.y)-(b.y-a.y)*(c.x-a.x);
}
// Input is strictly lexicographically ordered. Return the extreme vertices, counterclockwise.
vector<Point> convex_hull(const Sites& points) {
    vector<Point> hull(12);
    int k=0;
    for (auto p:points) {
        while (k>=2 && det(hull[k-2],hull[k-1],p)<=0) --k;
        hull[k++]=p;
    }
    const int first = k;
    for (int i=4; i>=0; --i) {
        auto p=points[i];
        while (k>first && det(hull[k-2],hull[k-1],p)<=0) --k;
        hull[k++]=p;
    }
    hull.resize(k-1);
    return hull;
}
bool is_wide(const Sites& points, bool& four) {
    bool wide=false;
    for (int i=0;i<6;++i) for (int j=i+1;j<6;++j) {
        array<int,6> vals;
        for(int k=0;k<6;++k) vals[k]=det(points[i],points[j],points[k]);
        if (count(vals.begin(),vals.end(),0)>=4) four = true;
        sort(vals.begin(),vals.end());
        const int n=unique(vals.begin(),vals.end())-vals.begin();
        if(n==5) {
            int g=0;
            for(int z=1;z<n;++z) g=gcd(g,vals[z]-vals[0]);
            if (vals[n-1]-vals[0]>7*g) wide=true;
        }
    }
    return wide;
}
array<int,10> affine_key(const vector<Point>& v, const vector<Point>& inside) {
    int D=det(v[0],v[1],v[2]);
    array<array<int,3>,3> coeff;
    int gcd_all=D;
    for(int i=0;i<3;++i) for(int j=0;j<3;++j) {
        coeff[i][j]=det(v[(j+1)%3],v[(j+2)%3],inside[i]);
        gcd_all=gcd(gcd_all,coeff[i][j]);
    }
    array<int,10> best;
    best.fill(10000);
    array<int,3> perm={0,1,2};
    do {
        array<array<int,3>,3> current;
        for(int i=0;i<3;i++) for(int j=0;j<3;j++)
             current[i][j]=coeff[i][perm[j]]/gcd_all;
        sort(current.begin(),current.end());
        array<int,10> key;
        key[0]=D/gcd_all;
        for(int i=0;i<3;++i)for(int j=0;j<3;++j)key[1+3*i+j]=current[i][j];
        best=min(best,key);
    } while(next_permutation(perm.begin(),perm.end()));
    return best;
}
int main(){
    // All five sorted occupied heights in eight slots with minimum zero,
    // each possible doubled height producing a six-element multiset.
    vector<array<int,6>> multisets;
    for(int a=1;a<8;++a) for(int b=a+1;b<8;++b)
    for(int c=b+1;c<8;++c) for(int d=c+1;d<8;++d) {
        array<int,5> bins={0,a,b,c,d};
        for(auto repeated:bins) {
            array<int,6> bag;
            copy(bins.begin(),bins.end(),bag.begin());bag[5]=repeated;
            sort(bag.begin(),bag.end()); multisets.push_back(bag);
        }
    }
    unsigned long long valid=0,bad=0,four_total=0,four_bad=0;
    map<array<int,10>,Entry> types;
    for(const auto& xs:multisets)for(auto ys:multisets) do {
        bool sorted=true;
        Sites points;
        for(int i=0;i<6;++i) {
            points[i]={xs[i],ys[i]};
            if(i && xs[i]==xs[i-1] && ys[i]<=ys[i-1]) {sorted=false;break;}
        }
        if(!sorted) continue;
        auto hull=convex_hull(points);
        if(hull.size()!=3) continue;
        vector<Point> inner;
        for(auto p:points) {
            if(det(hull[0],hull[1],p)>0 && det(hull[1],hull[2],p)>0 &&
                det(hull[2],hull[0],p)>0) inner.push_back(p);
        }
        if(inner.size()!=3) continue;
        bool four=false;
        bool wide=is_wide(points,four);
        if(four)++four_total;
        ++valid;
        if(wide)continue;
        ++bad; if(four)++four_bad;
        auto key=affine_key(hull,inner);
        auto &obj=types[key];
        if(obj.count++==0)obj.points=points;
    }while(next_permutation(ys.begin(),ys.end()));
    cout<<"axis multisets "<<multisets.size()<<", qualifying sets "<<valid<<", narrow "<<bad<<", affine classes "<<types.size()<<", four-collinear total "<<four_total<<", four-collinear narrow "<<four_bad<<"\n";
    for(auto& [key,entry]:types){
        cout<<"key";
        for(int x:key)cout<<" "<<x;
        cout<<" count "<<entry.count<<" points";
        for(auto [x,y]:entry.points)cout<<" ("<<x<<","<<y<<")";
        cout<<"\n";
    }
}
