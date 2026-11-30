#include <stdint.h>
#include <string.h>
static int S, NP; static int K[64]; static int used[64];
static uint64_t grid[128]; static uint64_t FULL;
static long long nodes, LIMIT;
static int PX[64],PY[64],PW[64],PH[64];
static int rec(void){
  if(++nodes>LIMIT) return -1;
  int y=0; while(y<S && grid[y]==FULL) y++;
  if(y==S) return 1;
  uint64_t row=grid[y];
  int x=__builtin_ctzll(~row);
  int run=0; while(x+run<S && !((row>>(x+run))&1ULL)) run++;
  for(int i=0;i<NP;i++){ if(used[i]) continue; int k=K[i];
    for(int o=0;o<2;o++){ int w= o? k+1:k, h= o? k:k+1;
      if(w>run || y+h>S) continue;
      uint64_t mask=((w==64)?~0ULL:((1ULL<<w)-1))<<x; int ok=1;
      for(int j=0;j<h;j++) if(grid[y+j]&mask){ok=0;break;}
      if(!ok) continue;
      for(int j=0;j<h;j++) grid[y+j]|=mask;
      used[i]=1; PX[i]=x;PY[i]=y;PW[i]=w;PH[i]=h;
      int r=rec();
      if(r!=0){ if(r==1) return 1; used[i]=0; for(int j=0;j<h;j++) grid[y+j]&=~mask; return -1;}
      used[i]=0; for(int j=0;j<h;j++) grid[y+j]&=~mask;
    }
  }
  return 0;
}
/* returns 1 tiled, 0 impossible, -1 limit. out: 4*np ints */
int tile(int s, int np, const int* ks, long long limit, int* out){
  S=s; NP=np; for(int i=0;i<np;i++){K[i]=ks[i]; used[i]=0;}
  FULL=(s==64)?~0ULL:((1ULL<<s)-1); memset(grid,0,sizeof(grid)); nodes=0; LIMIT=limit;
  if(s>64) return -2;
  int r=rec();
  if(r==1) for(int i=0;i<np;i++){out[4*i]=PX[i];out[4*i+1]=PY[i];out[4*i+2]=PW[i];out[4*i+3]=PH[i];}
  return r;
}
