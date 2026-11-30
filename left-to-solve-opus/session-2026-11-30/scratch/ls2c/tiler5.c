#include <stdint.h>
#include <string.h>
#define MAXS 512
static int S, NP; static int K[256]; static int used[256];
static int H[MAXS];
static long long nodes, LIMIT;
static int PX[256],PY[256],PW[256],PH[256];
static uint64_t rs;
static inline uint64_t rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static int words;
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
static long long remarea;
static int rec(void){
  if(++nodes>LIMIT) return -1;
  int minh=1<<30, x0=-1;
  for(int x=0;x<S;x++) if(H[x]<minh){minh=H[x];x0=x;}
  if(minh==S) return 1;
  int run=0; while(x0+run<S && H[x0+run]==minh) run++;
  if(!feasible_wells()) return 0;
  int ord[256]; int n=0;
  for(int i=0;i<NP;i++) if(!used[i]) ord[n++]=i;
  for(int i=n-1;i>0;i--){ int j=rnd()%(i+1); int t=ord[i]; ord[i]=ord[j]; ord[j]=t; }
  for(int q=0;q<n;q++){ int i=ord[q]; int k=K[i];
    int o0=rnd()&1;
    for(int oo=0;oo<2;oo++){ int o=o0^oo; int w= o? k+1:k, h= o? k:k+1;
      if(w>run || minh+h>S) continue;
      for(int j=0;j<w;j++) H[x0+j]+=h;
      used[i]=1; PX[i]=x0;PY[i]=minh;PW[i]=w;PH[i]=h;
      int r=rec();
      if(r==1) return 1;
      used[i]=0; for(int j=0;j<w;j++) H[x0+j]-=h;
      if(r==-1) return -1;
    }
  }
  return 0;
}
/* tile s-square using a subset of pool; out: used flags + placements */
int tilepool(int s, int np, const int* ks, long long limit, unsigned long long seed, int* usedout, int* out){
  S=s; NP=np; words=s/64+1; for(int i=0;i<np;i++){K[i]=ks[i]; used[i]=0;}
  for(int x=0;x<s;x++) H[x]=0; nodes=0; LIMIT=limit; rs=seed?seed:88172645463325252ULL;
  int r=rec();
  if(r==1) for(int i=0;i<np;i++){usedout[i]=used[i]; if(used[i]){out[4*i]=PX[i];out[4*i+1]=PY[i];out[4*i+2]=PW[i];out[4*i+3]=PH[i];}}
  return r;
}
long long lastnodes(void){return nodes;}
