#define main main_verify
#include "verify.cpp"
#undef main
int main(int argc,char**argv){
  CHART=atoi(argv[1]); double c[3]={atof(argv[2]),atof(argv[3]),atof(argv[4])};
  for (double w: {3e-2,1e-2,3e-3,1e-3,1e-4}){
    Box b; for(int i=0;i<3;i++){b.lo[i]=c[i]-w/2;b.hi[i]=c[i]+w/2;}
    I p[3]; double rad[3]; for(int i=0;i<3;i++){p[i]=I(b.lo[i],b.hi[i]); rad[i]=p[i].rad();}
    Out ob; eval(p,true,ob); I pm[3]; for(int i=0;i<3;i++) pm[i]=I(p[i].mid()); Out om; eval(pm,false,om);
    int rep = om.kn2[0].v.lo > om.kn2[1].v.lo ? 0 : 1;
    I gg=mv(ob.gradG2,om.gradG2,rad), ch=mv(ob.chat[rep],om.chat[rep],rad), q=mv(ob.q[rep],om.q[rep],rad), P=mv(ob.P[rep],om.P[rep],rad);
    printf("w=%g test=%d lam=(%.4f,%.4f,%.4f) s=(%.3f,%.3f,%.3f) N=[%.3g,%.3g] gradG2=[%.3g,%.3g] chat=[%.3g,%.3g] q=[%.3g,%.3g] P=[%.3g,%.3g]\n", w, test(b,nullptr),
      om.lam[0].v.lo,om.lam[1].v.lo,om.lam[2].v.lo, om.s[0].v.lo,om.s[1].v.lo,om.s[2].v.lo, ob.N.v.lo,ob.N.v.hi, gg.lo,gg.hi, ch.lo,ch.hi,q.lo,q.hi,P.lo,P.hi);
  }
}
