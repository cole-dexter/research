#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define MAXN 24
int n;
unsigned int adj[MAXN]; // adjacency bitmask
// cube vertices 0..7, neighbors via bit flips. order: 0,1 fixed (edge 0-1 is bit0). BFS order
int order[8] = {0,1,2,4,3,5,6,7};
int map_[8];
unsigned int used;
int ea, eb;
static inline int isadj(int u, int v){ if ((u==ea&&v==eb)||(u==eb&&v==ea)) return 1; return (adj[u]>>v)&1; }
int rec(int k){
  if (k==8) return 1;
  int x = order[k];
  // candidates: must be adjacent to all placed cube-neighbors of x
  unsigned int cand = ((1u<<n)-1) & ~used;
  for (int i=0;i<3;i++){ int y = x ^ (1<<i); int placed=0; for(int j=0;j<k;j++) if(order[j]==y) placed=1;
    if (placed){ int v = map_[y]; unsigned int nb = adj[v]; if (v==ea) nb |= 1u<<eb; if (v==eb) nb |= 1u<<ea; cand &= nb; } }
  while (cand){ int v = __builtin_ctz(cand); cand &= cand-1; map_[x]=v; used |= 1u<<v; if (rec(k+1)) return 1; used &= ~(1u<<v); }
  return 0;
}
int completes(int a, int b){ // does G + ab contain Q3 using ab
  ea=a; eb=b; map_[0]=a; map_[1]=b; used=(1u<<a)|(1u<<b);
  return rec(2);
}
int closure_full(unsigned int *g){ // modifies copy
  unsigned int save[MAXN]; memcpy(save, adj, sizeof(adj)); memcpy(adj, g, sizeof(adj));
  int changed=1;
  while(changed){ changed=0;
    for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) if(!((adj[a]>>b)&1)){
      if (completes(a,b)){ adj[a]|=1u<<b; adj[b]|=1u<<a; changed=1; }
    }
  }
  int full=1; for(int a=0;a<n;a++) if ((adj[a] | (1u<<a)) != ((1u<<n)-1)) full=0;
  memcpy(adj, save, sizeof(adj));
  return full;
}
int main(int argc, char**argv){
  n = atoi(argv[1]); int trials = atoi(argv[2]); srand(argc>3?atoi(argv[3]):time(0));
  int E = n*(n-1)/2; int ea_[300], eb_[300]; int k=0;
  for(int a=0;a<n;a++) for(int b=a+1;b<n;b++){ ea_[k]=a; eb_[k]=b; k++; }
  int best=1000;
  for(int t=0;t<trials;t++){
    unsigned int g[MAXN]; for(int a=0;a<n;a++) g[a] = ((1u<<n)-1) & ~(1u<<a);
    int perm[300]; for(int i=0;i<E;i++) perm[i]=i;
    for(int i=E-1;i>0;i--){ int j=rand()%(i+1); int tmp=perm[i]; perm[i]=perm[j]; perm[j]=tmp; }
    int cnt=E;
    for(int i=0;i<E;i++){ int e=perm[i]; int a=ea_[e], b=eb_[e];
      g[a]&=~(1u<<b); g[b]&=~(1u<<a);
      if (closure_full(g)) cnt--; else { g[a]|=1u<<b; g[b]|=1u<<a; }
    }
    if (cnt<best){ best=cnt; printf("n=%d trial %d edges %d :", n, t, cnt);
      for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) if((g[a]>>b)&1) printf(" %d-%d", a,b); printf("\n"); fflush(stdout);}
  }
  printf("n=%d best %d proposed %d\n", n, best, n<=7? n*(n-1)/2 : (n==8?15:(7*n+2)/4));
}
