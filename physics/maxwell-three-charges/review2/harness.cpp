#define main verify_main
#include "../proof/verify2.cpp"
#undef main
int main(){
  int ch; Box b;
  while (scanf("%d %lf %lf %lf %lf %lf %lf", &ch, &b.lo[0], &b.hi[0], &b.lo[1], &b.hi[1], &b.lo[2], &b.hi[2]) == 7){
    CHART = ch; I p[3]; for (int i=0;i<3;i++) p[i]=I(b.lo[i], b.hi[i]);
    Out o; eval(p, o);
    const D* all[] = {&o.lam[0],&o.lam[1],&o.lam[2],&o.s[0],&o.s[1],&o.s[2],&o.N,&o.gradG2,&o.q[0],&o.q[1],&o.dq[0],&o.dq[1],&o.chat[0],&o.chat[1],&o.kn2[0],&o.kn2[1],&o.P[0],&o.P[1]};
    for (auto d: all){ I r = d->range(); printf("%.17g %.17g ", r.lo, r.hi); }
    printf("%d\n", test(b, nullptr));
  }
}
