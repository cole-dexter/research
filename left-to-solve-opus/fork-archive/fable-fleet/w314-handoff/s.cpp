// DPLL for vdW(3,K): red=1 no 3-AP, blue=0 no K-AP on [0,N)
#include <bits/stdc++.h>
using namespace std;
int N,K=14; int col[400]; // -1 unk, 1 red, 0 blue
vector<int> trail; long long nodes=0,leaves=0; int heur=0;
vector<int> cert; // output stream
long long limit=200000000;
// returns conflict code: 0 none, else N+d (red) or N+100+d (blue)
int redConf(int p){ // p just set red
  for(int d=1; p+2*d<N; d++) if(col[p+d]==1&&col[p+2*d]==1) return d;
  for(int d=1; p-2*d>=0; d++) if(col[p-d]==1&&col[p-2*d]==1) return d;
  for(int d=1; p-d>=0&&p+d<N; d++) if(col[p-d]==1&&col[p+d]==1) return d;
  return 0;}
int blueConf(int p){
  for(int d=1; (K-1)*d<N; d++) for(int j=0;j<K;j++){ int a=p-j*d; if(a<0) break; if(a+(K-1)*d>=N) continue;
    bool ok=true; for(int t=0;t<K;t++) if(col[a+t*d]!=0){ok=false;break;} if(ok) return d;}
  return 0;}
// find a forced literal: returns (pos, color, d) or pos=-1
bool findForced(int &pos,int &c,int &dd){
  // forced blue: unknown q completing a red pair. scan red pairs.
  static vector<int> reds; reds.clear(); for(int i=0;i<N;i++) if(col[i]==1) reds.push_back(i);
  for(size_t i=0;i<reds.size();i++) for(size_t j=i+1;j<reds.size();j++){ int x=reds[i],y=reds[j],d=y-x;
    if(x-d>=0&&col[x-d]==-1){pos=x-d;c=0;dd=d;return true;}
    if(y+d<N&&col[y+d]==-1){pos=y+d;c=0;dd=d;return true;}
    if(d%2==0&&col[x+d/2]==-1){pos=x+d/2;c=0;dd=d/2;return true;} }
  for(int d=1;(K-1)*d<N;d++) for(int a=0;a+(K-1)*d<N;a++){ int unk=-1,cnt=0; bool bad=false;
    for(int t=0;t<K;t++){int v=col[a+t*d]; if(v==1){bad=true;break;} if(v==-1){cnt++;unk=a+t*d; if(cnt>1)break;}}
    if(!bad&&cnt==1){pos=unk;c=1;dd=d;return true;} }
  return false;}
int score(int p){ // heuristic
  if(heur==0) return -abs(2*p-(N-1));
  // count red neighbors effect: number of unknown points that would be forced blue if p red + blue-run potential
  int s=0; for(int i=0;i<N;i++) if(col[i]==1){int d=abs(p-i); int a=min(p,i),b=max(p,i);
     if(a-d>=0&&col[a-d]==-1)s++; if(b+d<N&&col[b+d]==-1)s++; if(d%2==0&&col[a+d/2]==-1)s++;}
  int t=0; for(int d=1;(K-1)*d<N&&d<=3;d++) for(int j=0;j<K;j++){int a=p-j*d; if(a<0)break; if(a+(K-1)*d>=N)continue; int cb=0;bool bad=false; for(int u=0;u<K;u++){int v=col[a+u*d]; if(v==1){bad=true;break;} if(v==0)cb++;} if(!bad) t+=cb*cb;}
  if(heur==1) return s*8+t;
  if(heur==2) return s*s+t;
  return s+4*t;}
bool solve(){ // returns true if refuted; false if found model
  nodes++; if(nodes>limit) {fprintf(stderr,"limit\n"); exit(3);}
  int pos,c,dd;
  if(findForced(pos,c,dd)){
    cert.push_back(pos);
    if(c==0){ // red side is immediate conflict leaf
      cert.push_back(N+dd); leaves++;
      col[pos]=0; int b=blueConf(pos); bool r;
      if(b){cert.push_back(N+100+b);leaves++;r=true;} else r=solve();
      col[pos]=-1; return r;
    } else {
      col[pos]=1; int rc=redConf(pos); bool r;
      if(rc){cert.push_back(N+rc);leaves++;r=true;} else r=solve();
      col[pos]=-1; if(!r) return false;
      cert.push_back(N+100+dd); leaves++; return true;
    }
  }
  int best=-1,bs=INT_MIN; for(int p=0;p<N;p++) if(col[p]==-1){int s=score(p); if(s>bs){bs=s;best=p;}}
  if(best<0) return false;
  cert.push_back(best);
  col[best]=1; bool r=solve(); col[best]=-1; if(!r) return false;   // no forced => red no conflict
  col[best]=0; r=solve(); col[best]=-1; return r;
}
int main(int argc,char**argv){ N=atoi(argv[1]); heur=atoi(argv[2]); for(int i=0;i<N;i++)col[i]=-1;
  for(int i=3;i<argc;i++){ string s=argv[i]; if(s=="out") continue; int v=atoi(s.c_str()+1); col[v]= s[0]=='r'?1:0; }
  bool r=solve(); fprintf(stderr,"refuted=%d nodes=%lld certlen=%zu leaves=%lld\n",r,nodes,cert.size(),leaves);
  if(string(argv[argc-1])=="out"){ for(int v:cert) printf("%d\n",v);} }
