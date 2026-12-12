// Numerical checks for Long domino-respecting paths with few uncovered cells.
// Fixed seed. Cells have index x+n*y. The output columns are documented in the note.
#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <iostream>
#include <random>
#include <utility>
#include <vector>
using namespace std;
mt19937 gen(793462);
int R(int x){return gen()%x;}
struct Board{
 int n; vector<int> mate;
 // Mode zero starts from aligned dominoes. Modes one and two give staggered columns.
 Board(int n,int mode):n(n),mate(n*n,-1){
   for(int x=0;x<n;x++)for(int y=(mode==0?0:((x+mode-1)&1));y+1<n;y+=2)
      join(x+n*y,x+n*(y+1));
   if(mode==0&&n%2)for(int x=0;x+1<n;x+=2)join(x+n*(n-1),x+1+n*(n-1));
 }
 void join(int a,int b){mate[a]=b; mate[b]=a;}
 void shuffle(){
  for(int it=0;it<5*n*n;it++){
    int a=R(n-1)+n*R(n-1), b=a+1,c=a+n,d=c+1;
    if(mate[a]==b&&mate[c]==d){join(a,c);join(b,d);}
    else if(mate[a]==c&&mate[b]==d){join(a,b);join(c,d);}
  }
 }
 void unmatch(){
   int a;do a=R(n*n);while(mate[a]<0);
   int b=mate[a];mate[b]=mate[a]=-1;
 }
 void moveHoles(){
  vector<int> holes;
  for(int i=0;i<n*n;i++)if(mate[i]<0)holes.push_back(i);
  for(int &h:holes)for(int t=0;t<3*n*n;t++){
    int s=R(4),j=h+(s==0?1:s==1?-1:s==2?n:-n);
    if(j<0||j>=n*n||abs(h%n-j%n)>1||mate[j]<0)continue;
    int k=mate[j];mate[k]=-1;join(h,j);h=k;
  }
 }
 pair<int,int> test(){
  int m=n-1,E=m*m,C=(m-1)/2+((m-1)/2)*m;
  vector<vector<pair<int,int>>> g(E+1);
  auto face=[&](int x,int y){return (x<0||y<0||x>=m||y>=m)?E:x+y*m;};
  vector<int> div(n*n,0);
  auto edge=[&](int x,int y,bool horizontal){
    int a=x+n*y,b=a+(horizontal?1:n);
    int mult=1+(horizontal?((y==0||y==n-1)&&x%2==0):((x==0||x==n-1)&&y%2==0));
    bool match=mate[a]==b;
    bool forward=(((x+y)%2==0)==match);
    int cap=match?4-mult:mult;
    div[a]+=forward?cap:-cap;div[b]+=forward?-cap:cap;
    int l=horizontal?face(x,y):face(x-1,y),r=horizontal?face(x,y-1):face(x,y);
    if(!forward)swap(l,r);
    g[l].push_back({r,cap});g[r].push_back({l,0});
  };
  for(int x=0;x<n;x++)for(int y=0;y<n;y++){if(x<m)edge(x,y,1);if(y<m)edge(x,y,0);}
  int sum=0;for(int a:div)sum+=abs(a);
  assert(sum<=4*count(mate.begin(),mate.end(),-1)+4*(n%2));
  // Dial buckets for the dual, where the largest crossing cost is three.
  auto dist=[&](int s,int t){
    vector<int> d(E+1,INT_MAX);d[s]=0;
    array<vector<int>,4> buckets;buckets[0].push_back(s);
    for(int l=0;;l++){
     auto& q=buckets[l%4];
     while(q.size()){
       int u=q.back();q.pop_back();
       if(d[u]!=l)continue;
       if(u==t)return l;
       for(auto [v,w]:g[u])if(d[v]>l+w){d[v]=l+w;buckets[d[v]%4].push_back(v);}
     }
    }
  };
  int d=dist(C,E), e=dist(E,C);
  assert(n-2<=24*(d+e)+14*sum);
  return {d,e};
 }
};
struct Stats{int lo=INT_MAX,hi=0,cnt=0,below=0,x=0,y=0;
 void add(Board& b){auto [d,e]=b.test();int m=max(d,e);if(m<lo){lo=m;x=d;y=e;}hi=max(hi,m);cnt++;if(50*m<b.n)below++;}
};
int main(){
 for(int n:{4,5,6,7,8,9,10,11,16,17,20,21,32,33,50,51,64,65,100,101,128,129,200,201,256,257}){
  Stats s[7];int runs=n<=33?150:n<=65?80:n<=129?40:10;
  for(int run=0;run<runs;run++){
   Board b(n,0);b.shuffle();if(n%2)b.moveHoles();
   s[0].add(b);
   for(int i=1;i<=2;i++){
     b.unmatch();s[i].add(b); Board z=b;z.moveHoles();s[i+2].add(z);
   }
  }
  for(int i=1;i<=2;i++){Board b(n,i);s[4+i].add(b);}
  cout<<n<<" runs "<<runs<<" min-max [d,e] below ";
  for(int i=0; i<7; ++i){
    auto a=s[i];
    if(i<5 && n>=10) assert(a.below==0);
    if(i>=5) assert(a.hi==0);
    if(i!=0) cout<<" ";
    cout<<a.lo<<"-"<<a.hi<<"["<<a.x<<","<<a.y<<"]/"<<a.below;
  }
  cout<<endl;
 }
}
