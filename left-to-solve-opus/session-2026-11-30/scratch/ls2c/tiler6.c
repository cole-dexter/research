#include <stdint.h>
#include <string.h>
#define MAXS 256
static int S, NP; static int K[256]; static int used[256];
static int H[MAXS];
static long long nodes, LIMIT;
static int PX[256],PY[256],PW[256],PH[256];
static int words;
static uint64_t R[(MAXS/64)+2];
static int mind;
static inline int inR(int w){ return (R[w/64]>>(w%64))&1ULL; }
static void build(void){
  static uint64_t T[(MAXS/64)+2];
  memset(R,0,sizeof(uint64_t)*(words+1)); R[0]=1; mind=1<<30;
  for(int i=0;i<NP;i++) if(!used[i]){ int k=K[i]; if(k<mind) mind=k;
    memcpy(T,R,sizeof(uint64_t)*(words+1));
    for(int sh=k; sh<=k+1; sh++){ int ws=sh/64, bs=sh%64;
      for(int q=words-1; q>=0; q--){ uint64_t v=0;
        if(q-ws>=0){ v = R[q-ws]<<bs; if(bs && q-ws-1>=0) v |= R[q-ws-1]>>(64-bs);} T[q]|=v; } }
    memcpy(R,T,sizeof(uint64_t)*(words+1));
  }
}
static int feasible(void){
  build();
  /* columns */
  for(int x=0;x<S;x++){ int f=S-H[x]; if(f>0 && (f<mind || !inR(f))) return 0; }
  /* rows: for each y, maximal runs of columns with H[x]<=y */
  int maxH=0, minH=1<<30; for(int x=0;x<S;x++){ if(H[x]>maxH) maxH=H[x]; if(H[x]<minH) minH=H[x]; }
  for(int y=minH; y<S; y++){
    int x=0;
    while(x<S){
      while(x<S && H[x]>y) x++;
      if(x>=S) break;
      int e=x; while(e<S && H[e]<=y) e++;
      int w=e-x; if(w<mind || !inR(w)) return 0;
      x=e;
    }
    if(y>=maxH) break; /* above maxH all rows full width S: same check, S itself */
  }
  return 1;
}
static int rec(void){
  if(++nodes>LIMIT) return -1;
  int minh=1<<30, x0=-1;
  for(int x=0;x<S;x++) if(H[x]<minh){minh=H[x];x0=x;}
  if(minh==S) return 1;
  int run=0; while(x0+run<S && H[x0+run]==minh) run++;
  if(!feasible()) return 0;
  for(int i=0;i<NP;i++){ if(used[i]) continue; int k=K[i];
    for(int o=0;o<2;o++){ int w= o? k+1:k, h= o? k:k+1;
      if(w>run || minh+h>S) continue;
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
