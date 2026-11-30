#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 i128;
typedef long long ll;
static int n;
static int e[16];
static int adj[16][16];
static ll dp[1<<14][14];
static ll H[1<<14];
i128 det_sub(int mask){ // det of L restricted to mask, Bareiss
  int idx[16],m=0;
  for(int i=0;i<n;i++) if(mask>>i&1) idx[m++]=i;
  if(m==0) return 1;
  i128 A[16][16];
  for(int i=0;i<m;i++)for(int j=0;j<m;j++){
    int u=idx[i],w=idx[j];
    A[i][j]= (i==j)? (n-2) : (adj[u][w]? -1:0);
  }
  i128 prev=1; int sign=1;
  for(int k=0;k<m-1;k++){
    if(A[k][k]==0){
      int p=-1; for(int i=k+1;i<m;i++) if(A[i][k]!=0){p=i;break;}
      if(p<0) return 0;
      for(int j=0;j<m;j++){i128 t=A[k][j];A[k][j]=A[p][j];A[p][j]=t;} sign=-sign;
    }
    for(int i=k+1;i<m;i++){
      for(int j=k+1;j<m;j++){
        A[i][j]=(A[i][j]*A[k][k]-A[i][k]*A[k][j])/prev;
      }
    }
    prev=A[k][k];
  }
  return sign*A[m-1][m-1];
}
i128 countN(){
  for(int u=0;u<n;u++)for(int w=0;w<n;w++) adj[u][w]=(u!=w && w!=e[u]);
  int full=1<<n;
  memset(H,0,sizeof(ll)*full);
  for(int s=0;s<n;s++){
    // masks whose lowest bit is s
    // dp over masks containing s with all other bits > s
    int rest = (full-1) & ~((1<<(s+1))-1);
    // iterate submasks of rest in increasing order
    // simple: iterate all masks with lowbit s
    for(int mask=(1<<s); mask<full; mask+=(1<<(s+1))) { // masks with bit s set and bits below s clear
      // mask has bit s set, bits < s are 0 only if we step by 2^(s+1) starting from 2^s
      for(int v=0;v<n;v++) dp[mask][v]=0;
    }
    dp[1<<s][s]=1;
    for(int mask=(1<<s); mask<full; mask+=(1<<(s+1))){
      for(int v=s;v<n;v++){
        ll val=dp[mask][v]; if(!val) continue;
        if(!(mask>>v&1)) continue;
        for(int w=s+1;w<n;w++) if(!(mask>>w&1) && adj[v][w]) dp[mask|(1<<w)][w]+=val;
      }
      if(mask!=(1<<s)){
        ll h=0; for(int v=s+1;v<n;v++) if((mask>>v&1) && adj[v][s]) h+=dp[mask][v];
        H[mask]=h;
      }
    }
    (void)rest;
  }
  i128 tot=0;
  for(int U=1;U<full;U++){ if(H[U]==0) continue; tot += (i128)H[U]*det_sub((full-1)&~U); }
  return tot;
}
// brute force
static int par[16];
int fnd(int x){while(par[x]!=x){par[x]=par[par[x]];x=par[x];}return x;}
ll brute(){
  int f[16]; int opts[16][16], no[16];
  for(int u=0;u<n;u++){no[u]=0; for(int w=0;w<n;w++) if(w!=u&&w!=e[u]) opts[u][no[u]++]=w;}
  int c[16]; for(int i=0;i<n;i++)c[i]=0;
  ll cnt=0;
  while(1){
    for(int i=0;i<n;i++){par[i]=i;}
    int comps=n;
    for(int i=0;i<n;i++){int a=fnd(i),b=fnd(opts[i][c[i]]); if(a!=b){par[a]=b;comps--;}}
    if(comps==1)cnt++;
    int i=0; while(i<n){c[i]++; if(c[i]<no[i])break; c[i]=0;i++;}
    if(i==n)break;
  }
  return cnt;
}
void pr(i128 x){char buf[64];int l=0; if(x==0){printf("0");return;} while(x>0){buf[l++]='0'+(int)(x%10);x/=10;} while(l--)putchar(buf[l]);}
int main_old(int argc,char**argv){
  n=atoi(argv[1]); int dobrute=argc>2?atoi(argv[2]):0;
  while(1){
    for(int i=0;i<n;i++) if(scanf("%d",&e[i])!=1) return 0;
    i128 N=countN();
    for(int i=0;i<n;i++) printf("%d ",e[i]);
    printf(": "); pr(N);
    if(dobrute){ ll b=brute(); printf(" brute %lld %s", b, ((i128)b==N)?"OK":"MISMATCH"); }
    printf("\n");
  }
}
int main(int argc,char**argv){
  n=atoi(argv[1]);
  int e0[16];
  while(1){
    for(int i=0;i<n;i++) if(scanf("%d",&e0[i])!=1) return 0;
    for(int i=0;i<n;i++) e[i]=e0[i];
    i128 N0=countN();
    for(int i=0;i<n;i++) printf("%d ",e0[i]); printf(": "); pr(N0); printf(" :");
    for(int v=0;v<n;v++){
      for(int x=0;x<n;x++){
        if(x==v){printf(" -");continue;}
        for(int i=0;i<n;i++) e[i]=e0[i]; e[v]=x;
        i128 N1=countN(); printf(" "); if(N1<N0){printf("-");pr(N0-N1);} else pr(N1-N0);
      }
      printf(" ;");
    }
    printf("\n");
  }
}
