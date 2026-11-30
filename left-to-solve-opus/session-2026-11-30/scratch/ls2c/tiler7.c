#include <stdint.h>
#include <string.h>
#define MAXS 256
static int S, NP; static int K[64]; static int used[64];
static int H[MAXS];
static long long nodes, LIMIT;
static int words;
static uint64_t *outsets; static int maxout, nout;
static uint64_t curmask;
static uint64_t rs; static int randomize;
static inline uint64_t rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static int mustmask_ok(void);
static uint64_t forbid; /* pieces that must not be used */
static int feasible_wells(void){
  static uint64_t R[(MAXS/64)+2], T[(MAXS/64)+2];
  memset(R,0,sizeof(uint64_t)*(words+1)); R[0]=1;
  int mind=1<<30;
  for(int i=0;i<NP;i++) if(!used[i]){ int k=K[i]; if(k<mind) mind=k;
    memcpy(T,R,sizeof(uint64_t)*(words+1));
    for(int sh=k; sh<=k+1; sh++){ int ws=sh/64, bs=sh%64;
      for(int q=words-1; q>=0; q--){ uint64_t v=0;
        if(q-ws>=0){ v = R[q-ws]<<bs; if(bs && q-ws-1>=0) v |= R[q-ws-1]>>(64-bs);} T[q]|=v; } }
    memcpy(R,T,sizeof(uint64_t)*(words+1));
  }
  int x=0;
  while(x<S){ int y=H[x]; int e=x; while(e<S && H[e]==y) e++;
    int lh=(x==0)||H[x-1]>y, rh=(e==S)||H[e]>y;
    if(y<S && lh && rh){ int w=e-x; if(w<mind) return 0; if(!((R[w/64]>>(w%64))&1ULL)) return 0; }
    x=e; }
  return 1;
}
static int rec(void){
  if(++nodes>LIMIT) return -1;
  int minh=1<<30, x0=-1;
  for(int x=0;x<S;x++) if(H[x]<minh){minh=H[x];x0=x;}
  if(minh==S){
    /* record */
    for(int i=0;i<nout;i++) if(outsets[i]==curmask) return 0;
    outsets[nout++]=curmask; if(nout>=maxout) return -1; return 0;
  }
  int run=0; while(x0+run<S && H[x0+run]==minh) run++;
  if(!feasible_wells()) return 0;
  int ord[64]; int n=0;
  for(int i=0;i<NP;i++) if(!used[i]) ord[n++]=i;
  if(randomize) for(int i=n-1;i>0;i--){ int j=rnd()%(i+1); int t=ord[i]; ord[i]=ord[j]; ord[j]=t; }
  for(int q=0;q<n;q++){ int i=ord[q]; int k=K[i];
    for(int o=0;o<2;o++){ int w= o? k+1:k, h= o? k:k+1;
      if(w>run || minh+h>S) continue;
      for(int j=0;j<w;j++) H[x0+j]+=h;
      used[i]=1; curmask|=(1ULL<<i);
      int r=rec();
      used[i]=0; curmask&=~(1ULL<<i); for(int j=0;j<w;j++) H[x0+j]-=h;
      if(r==-1) return -1;
    }
  }
  return 0;
}
/* enumerate distinct used-sets (bitmask over pool index) of tilings of s-square */
int enumpool(int s, int np, const int* ks, long long limit, unsigned long long seed, int rnd_, uint64_t* out, int maxo){
  S=s; NP=np; words=s/64+1; for(int i=0;i<np;i++){K[i]=ks[i]; used[i]=0;}
  for(int x=0;x<s;x++) H[x]=0; nodes=0; LIMIT=limit; rs=seed?seed:88172645463325252ULL; randomize=rnd_;
  outsets=out; maxout=maxo; nout=0; curmask=0;
  rec();
  return nout;
}
long long lastnodes(void){return nodes;}
