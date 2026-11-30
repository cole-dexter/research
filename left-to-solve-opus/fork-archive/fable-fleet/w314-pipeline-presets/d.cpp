// DPLL matching the merged W314 verifier semantics: state = candidate set + red set.
#include <bits/stdc++.h>
using namespace std;
typedef bitset<192> B;
int N,K=14,heur=0; long long splits=0,limitS=5000000,nodes=0;
vector<B> rows; vector<int> ra,rd;
vector<vector<int>> rowsOf; // rows containing p
B bit[192];
struct S{B cand,red;};
vector<int> tape; bool rec=false;
inline void choose(S&s,int p){
  // remove q forming 3-AP with p and a red r
  for(int r=s.red._Find_first(); r<192; r=s.red._Find_next(r)){
    int q=2*p-r; if(q>=0&&q<N) s.cand.reset(q);
    q=2*r-p; if(q>=0&&q<N) s.cand.reset(q);
    if(((p+r)&1)==0) s.cand.reset((p+r)/2);
  }
  s.cand.set(p); s.red.set(p);
}
int gain(const S&s,int p){ // number of candidates removed if p red
  int g=0; 
  for(int r=s.red._Find_first(); r<192; r=s.red._Find_next(r)){
    int q=2*p-r; if(q>=0&&q<N&&s.cand[q]&&!s.red[q]) g++;
    q=2*r-p; if(q>=0&&q<N&&s.cand[q]&&!s.red[q]) g++;
    if(((p+r)&1)==0){q=(p+r)/2; if(s.cand[q]&&!s.red[q]) g++;}
  }
  return g;}
bool solve(S s){ // true if refuted
  nodes++;
  int best=-1,bc=1000;
  while(true){
    best=-1;bc=1000; bool again=false;
    for(size_t i=0;i<rows.size();i++){
      if((rows[i]&s.red).any()) continue;
      int c=(rows[i]&s.cand).count();
      if(c==0) return true;
      if(c==1){ int p=(rows[i]&s.cand)._Find_first(); choose(s,p); again=true; break; }
      if(c<bc){bc=c;best=i;}
    }
    if(!again) break;
  }
  if(best<0) return false; // all rows satisfied: model (no blue run); red triples impossible
  if(splits>=limitS){ fprintf(stderr,"limit\n"); exit(3);}
  // pick split point
  int bp=-1; long bs=LONG_MIN;
  B pool = (heur&1)? (s.cand&~s.red) : (rows[best]&s.cand);
  for(int p=pool._Find_first(); p<192; p=pool._Find_next(p)){
    long sc=0;
    int g=gain(s,p);
    // count unsatisfied rows through p weighted by shortness
    long w=0; for(int i:rowsOf[p]){ if((rows[i]&s.red).any()) continue; int c=(rows[i]&s.cand).count(); w+= (heur&4)? (1L<<(max(0,14-c))) : (c<=bc+1?4:1); }
    if(heur&2) sc=(long)g*64+w; else if(heur&8) sc=w*64+g; else sc=(long)g*1000-abs(2*p-(N-1));
    if(heur&16) sc=(long)g*w;
    if(sc>bs){bs=sc;bp=p;}
  }
  splits++; if(rec) tape.push_back(bp);
  S t=s; choose(t,bp); if(!solve(t)) return false;
  s.cand.reset(bp); return solve(s);
}
int main(int argc,char**argv){ N=atoi(argv[1]); heur=atoi(argv[2]); int r1=atoi(argv[3]), r2=atoi(argv[4]); if(argc>5) limitS=atoll(argv[5]);
  for(int d=1;(K-1)*d<N;d++) for(int a=0;a+(K-1)*d<N;a++){B b; for(int t=0;t<K;t++) b.set(a+t*d); rows.push_back(b);}
  rowsOf.assign(N,{}); for(size_t i=0;i<rows.size();i++) for(int p=0;p<N;p++) if(rows[i][p]) rowsOf[p].push_back(i);
  S s; for(int p=0;p<N;p++) if(p<=r1||p>=r2) s.cand.set(p);
  choose(s,r1); choose(s,r2);
  bool r=solve(s); printf("N=%d heur=%d refuted=%d splits=%lld nodes=%lld\n",N,heur,r,splits,nodes); }
