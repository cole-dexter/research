#include <stdint.h>
#include <string.h>
#define MAXS 512
static int S, NP; static int K[256]; static int used[256];
static int H[MAXS];
static long long nodes, LIMIT;
static int PX[256],PY[256],PW[256],PH[256];
static int words;
/* subset sums with height cap: piece k can contribute width k if k+1<=cap, width k+1 if k<=cap */
static int reach_ok(int w, int cap){
  static uint64_t R[(MAXS/64)+2], T[(MAXS/64)+2];
  memset(R,0,sizeof(uint64_t)*(words+1)); R[0]=1;
  for(int i=0;i<NP;i++) if(!used[i]){ int k=K[i];
    memcpy(T,R,sizeof(uint64_t)*(words+1));
    for(int t=0;t<2;t++){ int sh = t? k+1 : k; int hh = t? k : k+1; if(hh>cap) continue; if(sh>w) continue;
      int ws=sh/64, bs=sh%64;
      for(int q=words-1; q>=0; q--){ uint64_t v=0;
        if(q-ws>=0){ v = R[q-ws]<<bs; if(bs && q-ws-1>=0) v |= R[q-ws-1]>>(64-bs);} T[q]|=v; }
    }
    memcpy(R,T,sizeof(uint64_t)*(words+1));
    if((R[w/64]>>(w%64))&1ULL) return 1;
  }
  return (R[w/64]>>(w%64))&1ULL;
}
static int feasible_wells(void){
  int mind=1<<30; int maxd=0;
  for(int i=0;i<NP;i++) if(!used[i]){ if(K[i]<mind) mind=K[i]; if(K[i]+1>maxd) maxd=K[i]+1; }
  int x=0;
  while(x<S){ int y=H[x]; int e=x; while(e<S && H[e]==y) e++;
    int lh=(x==0)||H[x-1]>y, rh=(e==S)||H[e]>y;
    if(y<S && lh && rh){ int w=e-x; if(w<mind) return 0;
      /* left wall height and right wall height bound: pieces sit on y; cap = S-y */
      if(!reach_ok(w, S-y)) return 0; }
    x=e; }
  return 1;
}
static int rec(void){
  if(++nodes>LIMIT) return -1;
  int minh=1<<30, x0=-1;
  for(int x=0;x<S;x++) if(H[x]<minh){minh=H[x];x0=x;}
  if(minh==S) return 1;
  int run=0; while(x0+run<S && H[x0+run]==minh) run++;
  if(!feasible_wells()) return 0;
  for(int i=0;i<NP;i++){ if(used[i]) continue; int k=K[i];
    for(int o=0;o<2;o++){ int w= o? k+1:k, h= o? k:k+1;
      if(w>run || minh+h>S) continue;
      /* if piece doesn't fill the run, the leftover run part must be >= min dim: checked by wells next level */
      for(int j=0;j<w;j++) H[x0+j]+=h;
      used[i]=1; PX[i]=x0;PY[i]=minh;PW[i]=w;PH[i]=h;
      int r=rec();
      used[i]=0; for(int j=0;j<w;j++) H[x0+j]-=h;
      if(r==1){used[i]=1; return 1;}
      if(r==-1) return -1;
    }
  }
  return 0;
}
int tile(int s, int np, const int* ks, long long limit, int* out){
  if(s>MAXS-1||np>255) return -2;
  S=s; NP=np; words=s/64+1; for(int i=0;i<np;i++){K[i]=ks[i]; used[i]=0;}
  for(int x=0;x<s;x++) H[x]=0; nodes=0; LIMIT=limit;
  int r=rec();
  if(r==1) for(int i=0;i<np;i++){out[4*i]=PX[i];out[4*i+1]=PY[i];out[4*i+2]=PW[i];out[4*i+3]=PH[i];}
  return r;
}
long long lastnodes(void){return nodes;}
