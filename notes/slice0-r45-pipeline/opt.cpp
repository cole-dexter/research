// min-cost RUP re-derivation. usage: opt in out
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int nv,norig,nlem;
vector<vector<int>> cl; // literals (nonzero ints)
vector<vector<int>> occ; // occ[litidx] -> clause ids containing literal
static inline int li(int l){ return l>0? 2*l : 2*(-l)+1; }
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); 
  if(fscanf(f,"%d %d %d",&nv,&norig,&nlem)!=3) return 1;
  int total=norig+nlem; cl.resize(total+1);
  for(int i=1;i<=total;i++){ int x; while(fscanf(f,"%d",&x)==1 && x!=0) cl[i].push_back(x); }
  fclose(f);
  occ.assign(2*nv+4,{});
  vector<int> val(nv+1,0); vector<ll> cost(nv+1,0); vector<int> reason(nv+1,0), tpos(nv+1,0);
  vector<int> nfalse(total+1,0); vector<ll> csum(total+1,0);
  vector<char> live(total+1,0);
  auto addc=[&](int i){ live[i]=1; for(int l:cl[i]) occ[li(l)].push_back(i); };
  for(int i=1;i<=norig;i++) addc(i);
  FILE*o=fopen(argv[2],"w");
  vector<int> user(nlem+2,0); vector<vector<int>> pend(nlem+2);
  if(argc>3){ FILE*g=fopen(argv[3],"r"); for(int k=1;k<=nlem;k++){ if(fscanf(g,"%d",&user[k])!=1) user[k]=0; if(user[k]>k && user[k]<=nlem) pend[user[k]].push_back(k); else user[k]=0; } fclose(g); }
  vector<string> outl(nlem+2); vector<char> skipped(nlem+2,0);
  vector<int> trail;
  for(int k=1;k<=nlem;k++){
    int id=norig+k; bool retried=false;
    retry:
    // reset
    for(int v:trail){ val[v]=0; }
    trail.clear();
    for(int i=1;i<id;i++){ nfalse[i]=0; csum[i]=0; }
    typedef pair<ll,int> ev;
    priority_queue<ev,vector<ev>,greater<ev>> pq;
    auto assign=[&](int lit,ll c,int r){ // make lit true
      int v=abs(lit); val[v]= lit>0?1:-1; cost[v]=c; reason[v]=r; tpos[v]=trail.size(); trail.push_back(v);
      for(int ci: occ[li(-lit)]){ nfalse[ci]++; csum[ci]+=c; int rem=(int)cl[ci].size()-nfalse[ci]; if(rem<=1) pq.push({csum[ci]+1,ci}); }
    };
    bool trivial=false;
    for(int l:cl[id]){ int v=abs(l); int want= l>0?-1:1; if(val[v]==0) assign(-l,0,0); else if(val[v]!=want) trivial=true; }
    for(int i=1;i<id;i++) if(live[i] && cl[i].size()<=1 && nfalse[i]==0) pq.push({1,i});
    int conflict=0;
    while(!pq.empty()){
      auto [c,ci]=pq.top(); pq.pop();
      int rem=(int)cl[ci].size()-nfalse[ci];
      if(rem==0){ conflict=ci; break; }
      if(c!=csum[ci]+1) continue;
      int ul=0; for(int l:cl[ci]){ int v=abs(l); int fv= l>0?-1:1; if(val[v]!=fv){ ul=l; break; } }
      int v=abs(ul); if(val[v]!=0) continue; // satisfied
      assign(ul,c,ci);
    }
    if(!conflict){
      if(!retried && !pend[k].empty()){ for(int j:pend[k]){ skipped[j]=0; addc(norig+j); } retried=true; goto retry; }
      fprintf(stderr,"lemma %d not RUP\n",k); outl[k]="X"; continue; }
    if(!retried) for(int j:pend[k]) outl[j]="S";
    // cone
    vector<char> inq(trail.size(),0); vector<int> chain; chain.push_back(conflict);
    set<int> lits; // derived clause lits
    auto mark=[&](int ci){ for(int l:cl[ci]){ int v=abs(l); int fv= l>0?-1:1; if(val[v]==fv){ if(reason[v]) inq[tpos[v]]=1; else lits.insert(l);} } };
    mark(conflict);
    for(int p=(int)trail.size()-1;p>=0;p--) if(inq[p]){ int v=trail[p]; chain.push_back(reason[v]); mark(reason[v]); }
    // strengthen stored clause
    cl[id].assign(lits.begin(),lits.end());
    if(user[k]) skipped[k]=1; else addc(id);
    { string t; for(int c:chain){ t+=to_string(c); t+=" "; } t+="0"; for(int l:cl[id]){ t+=" "; t+=to_string(l);} t+=" 0"; outl[k]=t; }
    if(cl[id].empty()){ nlem=k; break; }
  }
  for(int k=1;k<=nlem;k++) fprintf(o,"%s\n",outl[k].empty()?"X":outl[k].c_str());
  fclose(o); return 0;
}
