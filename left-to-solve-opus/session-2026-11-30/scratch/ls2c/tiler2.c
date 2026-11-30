#include <stdint.h>
#include <string.h>
#define MAXS 256
static int S, NP; static int K[128]; static int used[128];
static int H[MAXS];
static long long nodes, LIMIT;
static int PX[128],PY[128],PW[128],PH[128];
/* subset-sum reachable widths using unused pieces, each piece contributes 0,k,or k+1 */
static int feasible_wells(void){
  /* compute reachable sums up to S using bitset */
  uint64_t R[(MAXS/64)+2]; int words=S/64+1;
  memset(R,0,sizeof(R)); R[0]=1;
  int mind=1<<30;
  for(int i=0;i<NP;i++) if(!used[i]){ int k=K[i]; if(k<mind) mind=k;
    uint64_t T[(MAXS/64)+2]; memcpy(T,R,sizeof(T));
    for(int sh=k; sh<=k+1; sh++){
      int ws=sh/64, bs=sh%64;
      for(int w=words-1; w>=0; w--){
        uint64_t v=0;
        if(w-ws>=0){ v = R[w-ws]<<bs; if(bs && w-ws-1>=0) v |= R[w-ws-1]>>(64-bs);} 
        T[w]|=v;
      }
    }
    memcpy(R,T,sizeof(T));
  }
  /* scan wells */
  int x=0;
  while(x<S){
    int y=H[x]; int e=x; while(e<S && H[e]==y) e++;
    int leftHigher = (x==0) || H[x-1]>y;
    int rightHigher = (e==S) || H[e]>y;
    if(y<S && leftHigher && rightHigher){
      int w=e-x;
      if(w<mind) return 0;
      if(!((R[w/64]>>(w%64))&1ULL)) return 0;
    }
    x=e;
  }
  return 1;
}
static int rec(void){
  if(++nodes>LIMIT) return -1;
  /* lowest-leftmost segment */
  int minh=1<<30, x0=-1;
  for(int x=0;x<S;x++) if(H[x]<minh){minh=H[x];x0=x;}
  if(minh==S) return 1;
  int run=0; while(x0+run<S && H[x0+run]==minh) run++;
  if(!feasible_wells()) return 0;
  for(int i=0;i<NP;i++){ if(used[i]) continue; int k=K[i];
    for(int o=0;o<2;o++){ int w= o? k+1:k, h= o? k:k+1;
      if(w>run || minh+h>S) continue;
      /* avoid leaving a gap narrower than... handled by wells check */
      for(int j=0;j<w;j++) H[x0+j]+=h;
      used[i]=1; PX[i]=x0;PY[i]=minh;PW[i]=w;PH[i]=h;
      int r=rec();
      used[i]=0; for(int j=0;j<w;j++) H[x0+j]-=h;
      if(r==1) {used[i]=1; return 1;}
      if(r==-1) return -1;
    }
  }
  return 0;
}
int tile(int s, int np, const int* ks, long long limit, int* out){
  if(s>MAXS-1||np>127) return -2;
  S=s; NP=np; for(int i=0;i<np;i++){K[i]=ks[i]; used[i]=0;}
  for(int x=0;x<s;x++) H[x]=0; nodes=0; LIMIT=limit;
  int r=rec();
  if(r==1) for(int i=0;i<np;i++){out[4*i]=PX[i];out[4*i+1]=PY[i];out[4*i+2]=PW[i];out[4*i+3]=PH[i];}
  return r;
}
long long lastnodes(void){return nodes;}
