// Count S3-invariant connected sets T in N^3 touching coordinate planes, by |T|=n,
// via chamber sets Q in {a>=b>=c>=0}: connected, touch a=b, b=c, c=0; weight = orbit size.
// Also tally by n1 = number of diagonal cells (a=b=c).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int N, M;
static int *W, *key, *nb; static int *nnb;
static char *mark, *inQ;
static long long cnt[256][64];
static long long nodes=0;
static int rootkey;
static int *A,*B,*C;
#define IDX(a,b,c) (((a)*M+(b))*M+(c))
static int dump=0; static int P=1, PID=0, SD=6; static long long splitc=0; static int curQ[256]; static int qn=0;
static void search(int *untried, int nu, int weight, int n1, int t1, int t2, int d1, int d2){
  int *newu = (int*)alloca(sizeof(int)*(nu+8));
  while(nu>0){
    int v = untried[--nu];
    int w2 = weight + W[v];
    if(w2 > N) continue;
    nodes++;
    int a=A[v],b=B[v],c=C[v];
    int nn1 = n1 + (a==c);
    int nt1 = t1 || (a==b), nt2 = t2 || (b==c);
    int nd1 = d1 < (a-b) ? d1 : (a-b);
    int nd2 = d2 < (b-c) ? d2 : (b-c);
    curQ[qn++]=v;
    if(qn==SD){ if((splitc++ % P)!=PID){ qn--; continue; } }
    else if(qn<SD && PID!=0){ goto skipcount; }
    if(nt1 && nt2){ cnt[w2][nn1]++;
      if(dump && w2==dump){ printf("Q"); for(int i=0;i<qn;i++) printf(" %d,%d,%d",A[curQ[i]],B[curQ[i]],C[curQ[i]]); printf("\n"); } }
    skipcount:;
    int lb = 1;
    if(!nt1){ int x = 3*(nd1-1)+1; if(x>lb) lb=x; }
    if(!nt2){ int x = 3*(nd2-1)+1; if(x>lb) lb=x; }
    if(w2 + lb <= N){
      memcpy(newu, untried, sizeof(int)*nu);
      int k = nu;
      int *added = (int*)alloca(sizeof(int)*8); int na=0;
      for(int j=0;j<nnb[v];j++){ int u = nb[v*6+j];
        if(!mark[u] && key[u] > rootkey){ mark[u]=1; added[na++]=u; newu[k++]=u; } }
      inQ[v]=1;
      search(newu, k, w2, nn1, nt1, nt2, nd1, nd2);
      inQ[v]=0;
      for(int j=0;j<na;j++) mark[added[j]]=0;
    }
    qn--;
  }
}
int main(int argc, char**argv){
  N = atoi(argv[1]); if(argc>3){P=atoi(argv[2]);PID=atoi(argv[3]);}
  M = 2*N+6;
  int tot = M*M*M;
  W = calloc(tot,sizeof(int)); key=calloc(tot,sizeof(int)); nb=calloc(tot*6,sizeof(int)); nnb=calloc(tot,sizeof(int));
  mark=calloc(tot,1); inQ=calloc(tot,1); A=calloc(tot,sizeof(int));B=calloc(tot,sizeof(int));C=calloc(tot,sizeof(int));
  for(int a=0;a<M;a++)for(int b=0;b<M;b++)for(int c=0;c<M;c++){ int v=IDX(a,b,c); A[v]=a;B[v]=b;C[v]=c;
    if(!(a>=b && b>=c)) { W[v]=0; continue; }
    W[v] = (a==c)?1:((a==b||b==c)?3:6);
    key[v] = (c*M + a)*M + b;
    int d[6][3]={{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}};
    for(int j=0;j<6;j++){ int x=a+d[j][0],y=b+d[j][1],z=c+d[j][2];
      if(x<0||y<0||z<0||x>=M||y>=M||z>=M) continue;
      if(!(x>=y && y>=z)) continue;
      nb[v*6+nnb[v]++] = IDX(x,y,z); }
  }
  // roots (a,b,0)
  for(int a=0;a<M;a++) for(int b=0;b<=a;b++){
    int v = IDX(a,b,0);
    int d1=a-b, d2=b;
    int lb=0; if(d1>0){int x=3*(d1-1)+1; if(x>lb) lb=x;} if(d2>0){int x=3*(d2-1)+1; if(x>lb) lb=x;}
    if(W[v] + lb > N) continue;
    if(a > M - N - 3) { fprintf(stderr,"box too small\n"); return 1; }
    rootkey = key[v];
    mark[v]=1;
    int u[1]={v};
    search(u,1,0,0,0,0,1<<29,1<<29);
    mark[v]=0;
  }
  if(dump) return 0;
  fprintf(stderr,"nodes %lld\n",nodes);
  for(int n=1;n<=N;n++){ long long s=0; for(int j=0;j<64;j++) s+=cnt[n][j];
    printf("%d %lld :", n, s); for(int j=0;j<64;j++) if(cnt[n][j]) printf(" n1=%d:%lld",j,cnt[n][j]); printf("\n"); }
  return 0;
}
