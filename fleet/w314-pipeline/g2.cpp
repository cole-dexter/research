// Certificate generator simulating the W314 verifier exactly.
#include <bits/stdc++.h>
using namespace std;
typedef bitset<192> B;
int N,K=14,heur=6,GF=64,SMAX=800;
vector<B> rows; vector<vector<int>> rowsOf;
struct S{B cand,red;};
struct Node{int type,p,l,r,splits,height,entry; S s;};
vector<Node> nodes; vector<int> tape;
inline void choose(S&s,int p){
  for(int r=s.red._Find_first(); r<192; r=s.red._Find_next(r)){
    int q=2*p-r; if(q>=0&&q<N) s.cand.reset(q);
    q=2*r-p; if(q>=0&&q<N) s.cand.reset(q);
    if(((p+r)&1)==0) s.cand.reset((p+r)/2);
  }
  s.cand.set(p); s.red.set(p);
}
int gain(const S&s,int p){ int g=0;
  for(int r=s.red._Find_first(); r<192; r=s.red._Find_next(r)){
    int q=2*p-r; if(q>=0&&q<N&&s.cand[q]&&!s.red[q]) g++;
    q=2*r-p; if(q>=0&&q<N&&s.cand[q]&&!s.red[q]) g++;
    if(((p+r)&1)==0){q=(p+r)/2; if(s.cand[q]&&!s.red[q]) g++;}
  } return g;}
int build(const S&s){
  int id=nodes.size(); nodes.push_back(Node()); nodes[id].s=s; nodes[id].entry=tape.size();
  int zero=-1,one=-1,best=-1,bc=1000;
  for(size_t i=0;i<rows.size();i++){
    if((rows[i]&s.red).any()) continue;
    int c=(rows[i]&s.cand).count();
    if(c==0){zero=i;break;}
    if(c==1){ if(one<0) one=i; }
    else if(c<bc){bc=c;best=i;}
  }
  if(zero>=0){ nodes[id].type=0; nodes[id].splits=0; nodes[id].height=1; return id; }
  if(one>=0){ int p=(rows[one]&s.cand)._Find_first(); S t=s; choose(t,p);
    int c=build(t); nodes[id].type=1; nodes[id].p=p; nodes[id].l=c; nodes[id].splits=nodes[c].splits; nodes[id].height=1+nodes[c].height; return id; }
  if(best<0){ fprintf(stderr,"MODEL FOUND\n"); exit(2); }
  int bp=-1; long bs=LONG_MIN;
  B pool = rows[best]&s.cand;
  for(int p=pool._Find_first(); p<192; p=pool._Find_next(p)){
    int g=gain(s,p); long w=0;
    for(int i:rowsOf[p]){ if((rows[i]&s.red).any()) continue; int c=(rows[i]&s.cand).count(); w+= (heur&4)? (1L<<(max(0,14-c))) : (c<=bc+1?4:1); }
    long sc = (heur&8)? w*64+g : (long)g*64+w;
    if(sc>bs){bs=sc;bp=p;}
  }
  tape.push_back(bp);
  S t=s; choose(t,bp); int l=build(t);
  S u=s; u.cand.reset(bp); int r=build(u);
  nodes[id].type=2; nodes[id].p=bp; nodes[id].l=l; nodes[id].r=r;
  nodes[id].splits=1+nodes[l].splits+nodes[r].splits; nodes[id].height=1+max(nodes[l].height,nodes[r].height);
  return id;
}
string hexof(const B&b){ // plain bitmask
  string h; for(int i=188;i>=0;i-=4){int v=0; for(int j=0;j<4;j++) if(b[i+j]) v|=1<<j; h+="0123456789abcdef"[v];}
  size_t k=h.find_first_not_of('0'); return k==string::npos? "0" : h.substr(k);}
int maxTop=0, maxGate=0, ngates=0;
void emit(int id,int depth){
  Node&n=nodes[id]; maxTop=max(maxTop,depth);
  if(n.splits>=1 && n.height<=GF && n.splits<=SMAX){
    printf("G %d %d %s %s", n.entry, n.entry+n.splits+1, hexof(n.s.cand).c_str(), hexof(n.s.red).c_str());
    for(int i=0;i<n.splits;i++) printf(" %d",tape[n.entry+i]); printf("\n"); ngates++; maxGate=max(maxGate,n.height); return; }
  if(n.type==0) return;
  if(n.type==1){ emit(n.l,depth+1); return; }
  printf("T %d %d\n", n.entry, n.p); emit(n.l,depth+1); emit(n.r,depth+1);
}
int main(int argc,char**argv){ N=atoi(argv[1]); heur=atoi(argv[2]); int r1=atoi(argv[3]), r2=atoi(argv[4]); GF=atoi(argv[5]); SMAX=atoi(argv[6]);
  for(int d=1;(K-1)*d<N;d++) for(int a=0;a+(K-1)*d<N;a++){B b; for(int t=0;t<K;t++) b.set(a+t*d); rows.push_back(b);}
  rowsOf.assign(N,{}); for(size_t i=0;i<rows.size();i++) for(int p=0;p<N;p++) if(rows[i][p]) rowsOf[p].push_back(i);
  S s; for(int p=0;p<N;p++) if(p<=r1||p>=r2) s.cand.set(p);
  choose(s,r1); choose(s,r2);
  nodes.reserve(2000000);
  for(int i=7;i<argc;i++){ string e=argv[i]; int v=atoi(e.c_str()+1); if(e[0]=='r') choose(s,v); else s.cand.reset(v);}
  int root=build(s);
  {int id=root; while(nodes[id].type==1) id=nodes[id].l; if(nodes[id].type==2){ int l=nodes[id].l,r=nodes[id].r; fprintf(stderr,"rootsplit p=%d red=%d blue=%d\n",nodes[id].p,nodes[l].splits,nodes[r].splits); int a=l; while(nodes[a].type==1) a=nodes[a].l; if(nodes[a].type==2) fprintf(stderr," red-> p=%d red=%d blue=%d\n",nodes[a].p,nodes[nodes[a].l].splits,nodes[nodes[a].r].splits); a=r; while(nodes[a].type==1) a=nodes[a].l; if(nodes[a].type==2) fprintf(stderr," blue-> p=%d red=%d blue=%d\n",nodes[a].p,nodes[nodes[a].l].splits,nodes[nodes[a].r].splits);} }
  emit(root,1);
  printf("L %zu\n", tape.size());
  fprintf(stderr,"splits=%zu height=%d gates=%d maxTopDepth=%d maxGateHeight=%d\n",tape.size(),nodes[root].height,ngates,maxTop,maxGate);
}
