#define main main_verify
#include "verify2.cpp"
#undef main
int main(int argc,char**argv){
  CHART=atoi(argv[1]); double c[3]={atof(argv[2]),atof(argv[3]),atof(argv[4])};
  for (double w: {1e-1,5e-2,2e-2,1e-2,3e-3,1e-3}){
    Box b; for(int i=0;i<3;i++){b.lo[i]=c[i]-w/2;b.hi[i]=c[i]+w/2;}
    I p[3]; for(int i=0;i<3;i++) p[i]=I(b.lo[i],b.hi[i]);
    Out o; eval(p,o); int rep = o.kn2[0].c0 > o.kn2[1].c0 ? 0 : 1;
    I gg=o.gradG2.range(), ch=o.chat[rep].range(), q=o.q[rep].range(), P=o.P[rep].range(), N=o.N.range();
    printf("w=%g test=%d lam=(%.4f,%.4f,%.4f) N=[%.3g,%.3g] gradG2=[%.3g,%.3g] chat=[%.3g,%.3g] q=[%.3g,%.3g] P=[%.3g,%.3g]\n", w, test(b,nullptr),
      o.lam[0].c0,o.lam[1].c0,o.lam[2].c0, N.lo,N.hi, gg.lo,gg.hi, ch.lo,ch.hi,q.lo,q.hi,P.lo,P.hi);
  }
}
