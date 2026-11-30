#include <stdint.h>
#include <string.h>
#define MAXS 512
static int S, NP; static int PWd[256], PHt[256]; static int used[256];
static int H[MAXS];
static long long nodes, LIMIT;
static int PX[256],PY[256],OW[256],OH[256];
static int feasible_wells(void){
  static uint64_t R[(MAXS/64)+2], T[(MAXS/64)+2]; int words=S/64+1;
  memset(R,0,sizeof(uint64_t)*(words+1)); R[0]=1;
  int mind=1<<30;
  for(int i=0;i<NP;i++) if(!used[i]){ int a=PWd[i], b=PHt[i]; int m=a<b?a:b; if(m<mind) mind=m;
    memcpy(T,R,sizeof(uint64_t)*(words+1));
    for(int t=0;t<2;t++){ int sh= t? b:a; if(t && a==b) break;
      int ws=sh/64, bs=sh%64;
      for(int w=words-1; w>=0; w--){ uint64_t v=0;
        if(w-ws>=0){ v = R[w-ws]<<bs; if(bs && w-ws-1>=0) v |= R[w-ws-1]>>(64-bs);} T[w]|=v; }
    }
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
  if(minh==S) return 1;
  int run=0; while(x0+run<S && H[x0+run]==minh) run++;
  if(!feasible_wells()) return 0;
  for(int i=0;i<NP;i++){ if(used[i]) continue;
    for(int o=0;o<2;o++){ int w= o? PHt[i]:PWd[i], h= o? PWd[i]:PHt[i];
      if(o && PWd[i]==PHt[i]) break;
      if(w>run || minh+h>S) continue;
      for(int j=0;j<w;j++) H[x0+j]+=h;
      used[i]=1; PX[i]=x0;PY[i]=minh;OW[i]=w;OH[i]=h;
      int r=rec();
      used[i]=0; for(int j=0;j<w;j++) H[x0+j]-=h;
      if(r==1){used[i]=1; return 1;}
      if(r==-1) return -1;
    }
  }
  return 0;
}
/* pieces: arrays w[], h[] ; returns placements */
int tileg(int s, int np, const int* w, const int* h, long long limit, int* out){
  if(s>MAXS-1||np>255) return -2;
  S=s; NP=np; for(int i=0;i<np;i++){PWd[i]=w[i];PHt[i]=h[i];used[i]=0;}
  for(int x=0;x<s;x++) H[x]=0; nodes=0; LIMIT=limit;
  int r=rec();
  if(r==1) for(int i=0;i<np;i++){out[4*i]=PX[i];out[4*i+1]=PY[i];out[4*i+2]=OW[i];out[4*i+3]=OH[i];}
  return r;
}
long long lastnodes(void){return nodes;}
