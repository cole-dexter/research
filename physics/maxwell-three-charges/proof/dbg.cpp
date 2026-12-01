#define main main_verify
#include "verify.cpp"
#undef main
int main(int argc,char**argv){
  double g1=atof(argv[1]), g2=atof(argv[2]), be=atof(argv[3]);
  for (double w: {1e-1,3e-2,1e-2,3e-3,1e-3,1e-4}){
    Box b; double c[3]={g1,g2,be}; for(int i=0;i<3;i++){b.lo[i]=c[i]-w/2;b.hi[i]=c[i]+w/2;}
    I p[3]; double rad[3]; for(int i=0;i<3;i++){p[i]=I(b.lo[i],b.hi[i]); rad[i]=p[i].rad();}
    Out ob; eval(p,true,ob); I pm[3]; for(int i=0;i<3;i++) pm[i]=I(p[i].mid()); Out om; eval(pm,false,om);
    I gg=mv(ob.gradG2,om.gradG2,rad), ch=mv(ob.chat[0],om.chat[0],rad), q=mv(ob.q[0],om.q[0],rad), dq=mv(ob.dq[0],om.dq[0],rad), l0=mv(ob.lam[0],om.lam[0],rad), kn=mv(ob.kn2[0],om.kn2[0],rad);
    printf("w=%g test=%d lam0=[%.3g,%.3g] N=[%.3g,%.3g] gradG2=[%.3g,%.3g] (direct [%.3g,%.3g], mid [%.6g,%.6g]) kn2=[%.3g,%.3g] chat=[%.3g,%.3g] q=[%.3g,%.3g] dq=[%.3g,%.3g]\n", w, test(b,nullptr), l0.lo,l0.hi, ob.N.v.lo,ob.N.v.hi, gg.lo,gg.hi, ob.gradG2.v.lo,ob.gradG2.v.hi, om.gradG2.v.lo, om.gradG2.v.hi, kn.lo,kn.hi, ch.lo,ch.hi,q.lo,q.hi,dq.lo,dq.hi);
  }
}
