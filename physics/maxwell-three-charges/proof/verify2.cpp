// Rigorous verification of the pointwise conditions (i), (ii), (iii) of notes/proof-outline.md
// on the compact domain K, in two coordinate charts.
//  * Interval arithmetic: IEEE-754 double operations +,-,*,/,sqrt in round-to-nearest are correctly
//    rounded; every result is widened by one ulp on each side (nextafter).  No other libm function is
//    used for values (sin/cos come from interval Taylor series).
//  * Dependence on the three box parameters: first-order Taylor models (affine forms with a rigorous
//    remainder), struct D.
//  * Dependence on the displacement (x, y) of the point in the fixed triangle: second-order jets, struct J.
// Build: g++ -O2 -fopenmp -o verify2 verify2.cpp
// Usage: verify2 chart nb minw failfile g1lo g1hi      (see main)
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
#include <limits>
#include <algorithm>
#include <omp.h>
static const double INF = std::numeric_limits<double>::infinity();
static inline double dn(double x){ return std::nextafter(x, -INF); }
static inline double up(double x){ return std::nextafter(x, INF); }
struct I {
  double lo, hi;
  I(): lo(0), hi(0) {}
  I(double a): lo(a), hi(a) {}
  I(double a, double b): lo(a), hi(b) {}
  bool bad() const { return !(lo <= hi) || std::isinf(lo) || std::isinf(hi); }
  bool pos() const { return lo > 0; }
  bool neg() const { return hi < 0; }
  bool nz() const { return lo > 0 || hi < 0; }
  double mid() const { return 0.5*(lo+hi); }
  double rad() const { return up(0.5*(hi-lo)); }
};
static inline I BAD(){ return I(std::nan(""), std::nan("")); }
static inline I operator+(const I&a, const I&b){ return I(dn(a.lo+b.lo), up(a.hi+b.hi)); }
static inline I operator-(const I&a, const I&b){ return I(dn(a.lo-b.hi), up(a.hi-b.lo)); }
static inline I operator-(const I&a){ return I(-a.hi, -a.lo); }
static inline I operator*(const I&a, const I&b){
  double p1=a.lo*b.lo, p2=a.lo*b.hi, p3=a.hi*b.lo, p4=a.hi*b.hi;
  return I(dn(std::min(std::min(p1,p2),std::min(p3,p4))), up(std::max(std::max(p1,p2),std::max(p3,p4))));
}
static inline I operator/(const I&a, const I&b){
  if (!(b.lo > 0 || b.hi < 0)) return BAD();
  double p1=a.lo/b.lo, p2=a.lo/b.hi, p3=a.hi/b.lo, p4=a.hi/b.hi;
  return I(dn(std::min(std::min(p1,p2),std::min(p3,p4))), up(std::max(std::max(p1,p2),std::max(p3,p4))));
}
static inline I isqrt(const I&a){ if (!(a.lo > 0)) return BAD(); return I(dn(std::sqrt(a.lo)), up(std::sqrt(a.hi))); }
static inline I hull(const I&a, const I&b){ return I(std::min(a.lo,b.lo), std::max(a.hi,b.hi)); }
static inline I meet(const I&a, const I&b){ return I(std::max(a.lo,b.lo), std::min(a.hi,b.hi)); }
// rigorous sin, cos of a point t with |t| <= 8 by Taylor series (interval arithmetic) + remainder
static void sincos_point(double t, I &s, I &c){
  I x(t), x2 = x*x, term(1.0); s = I(0.0); c = I(1.0); I st = x; s = st; 
  // cos = sum (-1)^k x^{2k}/(2k)!, sin = sum (-1)^k x^{2k+1}/(2k+1)!
  I ct(1.0);
  for (int k = 1; k <= 30; k++){
    ct = -(ct*x2)/I((double)((2*k-1)*(2*k)));
    st = -(st*x2)/I((double)((2*k)*(2*k+1)));
    c = c + ct; s = s + st;
  }
  // remainder: next terms bounded by |x|^{62}/62! and |x|^{63}/63! (alternating, decreasing for |x|<=8): < 1e-28
  I rem(-1e-25, 1e-25); s = s + rem; c = c + rem;
}
// sin, cos of an interval [a,b] (narrow): value at midpoint +- radius (Lipschitz constant 1)
static void sincos_box(const I&t, I&s, I&c){
  double m = t.mid(); I sm, cm; sincos_point(m, sm, cm);
  double r = up(std::max(up(t.hi-m), up(m-t.lo)));
  I e(-r, r); s = meet(sm + e, I(-1,1)); c = meet(cm + e, I(-1,1));
}
// ---------- first-order Taylor models (affine forms) in the 3 box parameters ----------
// A value f(p) for p in the box is represented as  c0 + c[0] t_0 + c[1] t_1 + c[2] t_2 + [-err, err],
// t_i in [-1, 1] the normalised box coordinates.  All coefficient arithmetic is done in interval
// arithmetic; the midpoint is kept as the coefficient and the radius is added (rounded up) to err.
static inline double splitI(const I &x, double &err){
  double m = x.mid(); double r = std::max(up(x.hi-m), up(m-x.lo)); err = up(err + r); return m;
}
struct D {
  double c0, c[3], err; bool bad;
  D(): c0(0), err(0), bad(false) { c[0]=c[1]=c[2]=0; }
  D(double a): c0(a), err(0), bad(false) { c[0]=c[1]=c[2]=0; }
  D(const I&a): err(0), bad(a.bad()) { c[0]=c[1]=c[2]=0; if (bad) { c0=0; } else c0 = splitI(a, err); }
  double l1() const { return up(up(std::fabs(c[0])+std::fabs(c[1]))+std::fabs(c[2])); }
  double r() const { return up(l1()+err); }            // radius of the range about c0
  I range() const { if (bad) return BAD(); double rr=r(); if (!std::isfinite(rr) || !std::isfinite(c0)) return BAD(); return I(dn(c0-rr), up(c0+rr)); }
  void chk(){ if (!(std::isfinite(c0) && std::isfinite(c[0]) && std::isfinite(c[1]) && std::isfinite(c[2]) && std::isfinite(err) && err >= 0)) bad = true; }
};
static inline D DBAD(){ D r; r.bad=true; return r; }
static inline D operator+(const D&a, const D&b){
  D r; r.bad=a.bad||b.bad; if (r.bad) return r; double e = up(a.err+b.err);
  r.c0 = splitI(I(a.c0)+I(b.c0), e); for(int i=0;i<3;i++) r.c[i]=splitI(I(a.c[i])+I(b.c[i]), e); r.err=e; r.chk(); return r; }
static inline D operator-(const D&a){ D r=a; r.c0=-a.c0; for(int i=0;i<3;i++) r.c[i]=-a.c[i]; return r; }
static inline D operator-(const D&a, const D&b){ return a+(-b); }
static inline D operator*(const D&a, const D&b){
  D r; r.bad=a.bad||b.bad; if (r.bad) return r;
  double e = 0;
  r.c0 = splitI(I(a.c0)*I(b.c0), e);
  for(int i=0;i<3;i++) r.c[i]=splitI(I(a.c0)*I(b.c[i])+I(b.c0)*I(a.c[i]), e);
  // remainder: |a0| eb + |b0| ea + (|a|_1 + ea)(|b|_1 + eb)
  I rem = I(std::fabs(a.c0))*I(b.err) + I(std::fabs(b.c0))*I(a.err) + I(a.r())*I(b.r());
  r.err = up(e + rem.hi); r.chk(); return r; }
// unary function h with h(b0) in H0, h'(b0) in H1, and |h''| <= M2 on the range of b:  h(b) = h0 + h1 d + [-M2 r^2/2, M2 r^2/2]
static inline D unary(const D&b, const I&H0, const I&H1, double M2){
  D r; double e = 0; r.c0 = splitI(H0, e);
  for(int i=0;i<3;i++) r.c[i]=splitI(H1*I(b.c[i]), e);
  I rem = I(std::max(std::fabs(H1.lo),std::fabs(H1.hi)))*I(b.err) + I(0.5)*I(M2)*I(b.r())*I(b.r());
  r.err = up(e + rem.hi); r.chk(); return r; }
static inline D dinv(const D&b){
  if (b.bad) return DBAD(); I rg = b.range(); if (!(rg.lo > 0 || rg.hi < 0)) return DBAD();
  I b0(b.c0); I h0 = I(1.0)/b0; I h1 = -(h0*h0);
  double am = std::min(std::fabs(rg.lo), std::fabs(rg.hi)); I m2 = I(2.0)/(I(am)*I(am)*I(am));
  return unary(b, h0, h1, m2.hi); }
static inline D operator/(const D&a, const D&b){ return a*dinv(b); }
static inline D dsqrt(const D&b){
  if (b.bad) return DBAD(); I rg = b.range(); if (!(rg.lo > 0)) return DBAD();
  I b0(b.c0); I h0 = isqrt(b0); I h1 = I(0.5)/h0;
  I m2 = I(0.25)/(I(rg.lo)*isqrt(I(rg.lo)));
  return unary(b, h0, h1, m2.hi); }
// parameter: mid + rad * t_i
static inline D dparam(const I&p, int i){ D r; double m=p.mid(); r.c0=m; r.c[i]=std::max(up(p.hi-m), up(m-p.lo)); return r; }
// sin, cos of a parameter
static inline void dsincos(const I&p, int i, D&s, D&c){
  double m=p.mid(); double rad=std::max(up(p.hi-m), up(m-p.lo)); I sm, cm; sincos_point(m, sm, cm);
  double e1=0, e2=0; s.c0=splitI(sm,e1); c.c0=splitI(cm,e2);
  for(int j=0;j<3;j++){ s.c[j]=0; c.c[j]=0; }
  s.c[i]=splitI(cm*I(rad), e1); c.c[i]=splitI(-(sm*I(rad)), e2);
  double q=up(0.5*up(rad*rad)); s.err=up(e1+q); c.err=up(e2+q); s.bad=c.bad=false; s.chk(); c.chk(); }
// ---------- second-order jets in (x,y) over D ----------
struct J {
  D c[6]; // f, fx, fy, fxx, fxy, fyy
  J(){ for(int i=0;i<6;i++) c[i]=D(0.0); }
  J(const D&a){ c[0]=a; for(int i=1;i<6;i++) c[i]=D(0.0); }
};
static inline J operator+(const J&a, const J&b){ J r; for(int i=0;i<6;i++) r.c[i]=a.c[i]+b.c[i]; return r; }
static inline J operator-(const J&a, const J&b){ J r; for(int i=0;i<6;i++) r.c[i]=a.c[i]-b.c[i]; return r; }
static inline J operator-(const J&a){ J r; for(int i=0;i<6;i++) r.c[i]=-a.c[i]; return r; }
static inline J operator*(const J&a, const J&b){
  J r; const D *f=a.c, *g=b.c; D two(2.0);
  r.c[0]=f[0]*g[0]; r.c[1]=f[1]*g[0]+f[0]*g[1]; r.c[2]=f[2]*g[0]+f[0]*g[2];
  r.c[3]=f[3]*g[0]+two*f[1]*g[1]+f[0]*g[3];
  r.c[4]=f[4]*g[0]+f[1]*g[2]+f[2]*g[1]+f[0]*g[4];
  r.c[5]=f[5]*g[0]+two*f[2]*g[2]+f[0]*g[5]; return r;
}
static inline J compose(const J&a, const D&d0, const D&d1, const D&d2){
  J r; const D*f=a.c; r.c[0]=d0; r.c[1]=d1*f[1]; r.c[2]=d1*f[2];
  r.c[3]=d2*f[1]*f[1]+d1*f[3]; r.c[4]=d2*f[1]*f[2]+d1*f[4]; r.c[5]=d2*f[2]*f[2]+d1*f[5]; return r;
}
static inline J jinv(const J&a){ D i = D(1.0)/a.c[0]; return compose(a, i, -(i*i), D(2.0)*i*i*i); }
static inline J operator/(const J&a, const J&b){ return a*jinv(b); }
static inline J jsqrt(const J&a){ D r = dsqrt(a.c[0]); return compose(a, r, D(0.5)/r, -(D(0.25)/(r*a.c[0]))); }
static inline J operator*(const D&a, const J&b){ J r; for(int i=0;i<6;i++) r.c[i]=a*b.c[i]; return r; }
// ---------- the quantities ----------
struct Out { D lam[3]; D s[3]; D N; D gradG2; D q[2], dq[2], chat[2], kn2[2], P[2]; };
// barycentric coordinates of mu in the triangle e_i = u_i^2 (chart A)
static void lambda_from_mu(const D cu[3], const D su[3], const D &mux, const D &muy, D lam[3]){
  D ex[3], ey[3];
  for (int i=0;i<3;i++){ ex[i]=cu[i]*cu[i]-su[i]*su[i]; ey[i]=D(2.0)*cu[i]*su[i]; }
  auto area=[&](const D&px,const D&py,const D&qx,const D&qy,const D&rx,const D&ry){ return (qx-px)*(ry-py)-(qy-py)*(rx-px); };
  D A = area(ex[0],ey[0],ex[1],ey[1],ex[2],ey[2]);
  lam[0]=area(mux,muy,ex[1],ey[1],ex[2],ey[2])/A; lam[1]=area(ex[0],ey[0],mux,muy,ex[2],ey[2])/A; lam[2]=area(ex[0],ey[0],ex[1],ey[1],mux,muy)/A;
}
// input: unit vectors u_i = (cu_i, su_i) and o.lam (already set)
static void quantities(const D cu[3], const D su[3], Out &o){
  auto cr=[&](int i,int j){ return cu[i]*su[j]-su[i]*cu[j]; };
  o.s[0]=cr(1,2); o.s[1]=cr(2,0); o.s[2]=cr(0,1);
  const D *lam=o.lam, *s=o.s;
  o.N = lam[0]*s[1]*s[2]+lam[1]*s[2]*s[0]+lam[2]*s[0]*s[1];
  D kap[3] = { lam[0]*s[1]*s[2]/o.N, lam[1]*s[2]*s[0]/o.N, lam[2]*s[0]*s[1]/o.N };
  J x, y; x.c[1]=D(1.0); y.c[2]=D(1.0);
  J mr, mi, dx[3], dy[3], rho[3];
  for (int i=0;i<3;i++){
    int j=(i+1)%3, k=(i+2)%3;
    D ox=(lam[k]*s[j]*cu[j]-lam[j]*s[k]*cu[k])/o.N, oy=(lam[k]*s[j]*su[j]-lam[j]*s[k]*su[k])/o.N;
    J li = lam[i]*(J(D(1.0)) + ox*y - oy*x);
    dx[i] = J(cu[i]) + kap[i]*x; dy[i] = J(su[i]) + kap[i]*y;
    rho[i] = dx[i]*dx[i]+dy[i]*dy[i];
    J ir = jinv(rho[i]);
    mr = mr + li*(dx[i]*dx[i]-dy[i]*dy[i])*ir; mi = mi + li*(D(2.0)*(dx[i]*dy[i]))*ir;
  }
  J m2 = mr*mr+mi*mi;
  J G = m2 - J(D(I(1.0)/I(9.0)));
  D Gx=G.c[1], Gy=G.c[2]; o.gradG2 = Gx*Gx+Gy*Gy;
  D tx=-Gy, ty=Gx;
  D dtx = -(G.c[4]*tx+G.c[5]*ty), dty = G.c[3]*tx+G.c[4]*ty;
  J absm = jsqrt(m2);
  J kx[2] = { -mi, absm - mr }, ky[2] = { mr + absm, -mi };
  D l4[3], s5[3];
  for (int i=0;i<3;i++){ D l2=lam[i]*lam[i]; l4[i]=l2*l2; D s2=s[i]*s[i]; s5[i]=s2*s2*s[i]; }
  for (int rep=0; rep<2; rep++){
    const J &KX=kx[rep], &KY=ky[rep];
    D k0x=KX.c[0], k0y=KY.c[0];
    D dkx=KX.c[1]*tx+KX.c[2]*ty, dky=KY.c[1]*tx+KY.c[2]*ty;
    o.kn2[rep]=k0x*k0x+k0y*k0y;
    o.q[rep]=k0x*ty-k0y*tx;
    o.dq[rep]=dkx*ty-dky*tx+k0x*dty-k0y*dtx;
    o.P[rep]=o.dq[rep]*(k0x*tx+k0y*ty);   // sign of d(angle(k,tau))/ds where q = 0
    D L0[3], L1[3];
    for (int i=0;i<3;i++){
      J Lj = (KX*dx[i]+KY*dy[i])/(rho[i]*jsqrt(rho[i]));
      L0[i]=Lj.c[0]; L1[i]=Lj.c[1]*tx+Lj.c[2]*ty;
    }
    D ch(0.0);
    for (int i=0;i<3;i++){ int j=(i+1)%3,k=(i+2)%3; ch = ch + s5[i]*l4[j]*l4[k]*(L0[j]*L1[k]-L0[k]*L1[j]); }
    o.chat[rep]=ch;
  }
}
static const double PI_LO = 3.141592653589793, PI_HI = 3.1415926535897936;
struct Box { double lo[3], hi[3]; };
// evaluate on a box.
// chart 0 (A): parameters (g1, g2, beta): u_2 = e^{i g1}, u_3 = e^{i (g1+g2)}, mu = e^{i beta}/3, lambda from mu.
// chart 1 (B): parameters (g1, a, beta): u_2 = e^{i g1}; e12 = a e_1 + (1-a) e_2; e_3 = second intersection of the
//   ray from e12 through mu with the unit circle; lambda_3 = |mu-e12|/|e_3-e12|, lambda_1 = a (1-lambda_3),
//   lambda_2 = (1-a)(1-lambda_3); u_3 = square root of e_3 with sin(phi_3) < 0.  Regular up to g1 = pi.
static int CHART = 0;
static int MUT = 0;   // mutation tests (must make the run FAIL): 1 = require chat > 0, 3 = require P < 0
static void eval(const I p[3], Out &o){
  D cu[3], su[3];
  cu[0]=D(1.0); su[0]=D(0.0);
  D C1, S1, CB, SB; dsincos(p[0], 0, S1, C1); dsincos(p[2], 2, SB, CB);
  cu[1]=C1; su[1]=S1;
  D third = D(I(1.0)/I(3.0));
  D mux = CB*third, muy = SB*third;
  if (CHART == 0){
    D C2, S2; dsincos(p[1], 1, S2, C2);
    cu[2]=C1*C2-S1*S2; su[2]=S1*C2+C1*S2;
    lambda_from_mu(cu, su, mux, muy, o.lam);
  } else {
    D a = dparam(p[1], 1);
    D e2x = C1*C1-S1*S1, e2y = D(2.0)*C1*S1;
    D bx = a + (D(1.0)-a)*e2x, by = (D(1.0)-a)*e2y;        // e12
    D dx = mux-bx, dy = muy-by;
    D qa = dx*dx+dy*dy, qb = bx*dx+by*dy, qc = bx*bx+by*by-D(1.0);
    D t = (dsqrt(qb*qb-qa*qc)-qb)/qa;                        // |e12 + t d| = 1, t > 0
    D e3x = bx+t*dx, e3y = by+t*dy;
    D l3 = D(1.0)/t;
    o.lam[2]=l3; o.lam[0]=a*(D(1.0)-l3); o.lam[1]=(D(1.0)-a)*(D(1.0)-l3);
    D sn = -dsqrt((D(1.0)-e3x)*D(0.5));                      // sin(phi_3) < 0
    su[2]=sn; cu[2]=e3y/(D(2.0)*sn);
  }
  quantities(cu, su, o);
}
// returns 0 = outside K (or outside the fundamental domain), 1 = all conditions proved, -1 = undecided
static int test(const Box &b, double *margins){
  I p[3]; double rad[3];
  for (int i=0;i<3;i++){ p[i]=I(b.lo[i], b.hi[i]); rad[i]=p[i].rad(); }
  I PI(PI_LO, PI_HI);
  if (CHART == 0){
    I g3 = I(2.0)*PI - p[0] - p[1];
    if ((p[0]-PI).pos() || (g3-PI).pos() || (p[1]-p[0]).pos() || (g3-p[1]).pos()) return 0;
  } else {
    if ((p[0]-PI).pos()) return 0;
  }
  Out ob; eval(p, ob);
  for (int i=0;i<3;i++){ I l = ob.lam[i].range(); if (!l.bad() && l.neg()) return 0; }
  if (CHART == 1){ // gaps g2, g3 must lie in (0, pi): s_1 = sin g2 > 0, s_2 = sin g3 > 0
    for (int i=0;i<2;i++){ I l = ob.s[i].range(); if (!l.bad() && l.neg()) return 0; }
  }
  I Nn = ob.N.range(); if (Nn.bad() || !Nn.pos()) return -1;
  I gg = ob.gradG2.range(); if (gg.bad() || !gg.pos()) return -1;
  for (int rep=0; rep<2; rep++){
    I kn = ob.kn2[rep].range(); if (kn.bad() || !kn.pos()) continue;
    I ch = ob.chat[rep].range(); if (ch.bad() || !(MUT==1 ? ch.pos() : ch.neg())) continue;
    I q = ob.q[rep].range(), P = ob.P[rep].range();
    bool okq = (!q.bad() && q.nz()) || (!P.bad() && (MUT==3 ? P.neg() : P.pos()));
    if (!okq) continue;
    if (margins){ margins[0]=gg.lo; margins[1]=-ch.hi; }
    return 1;
  }
  return -1;
}
int main(int argc, char **argv){
  // usage: verify chart nb minw failfile g1lo g1hi
  CHART = argc > 1 ? atoi(argv[1]) : 0;
  if (getenv("MUT")) MUT = atoi(getenv("MUT"));
  FILE *dump = getenv("DUMP") ? fopen(getenv("DUMP"), "w") : nullptr;
  int nb = argc > 2 ? atoi(argv[2]) : 8; double minw = argc > 3 ? atof(argv[3]) : 1e-4;
  const char *failfile = argc > 4 ? argv[4] : "failed_boxes.txt";
  double g1lo = argc > 5 ? atof(argv[5]) : 2.0943951023931953-1e-9, g1hi = argc > 6 ? atof(argv[6]) : 3.1415926535897936;
  // chart 0: g1 in [g1lo, g1hi], g2 in [pi/2, pi], beta in [0, 2pi];  chart 1: g1 in [g1lo, g1hi], a in [0, 1], beta in [0, 2pi]
  double a0[3] = {g1lo, CHART==0 ? 1.5707963267948966-1e-9 : 0.0, 0.0}, a1[3] = {g1hi, CHART==0 ? 3.1415926535897936 : 1.0, 6.2831853071795872};
  printf("chart %d  g1 in [%.17g, %.17g]  nb %d  minw %g\n", CHART, g1lo, g1hi, nb, minw);
  std::vector<Box> cells;
  for (int i=0;i<nb;i++) for (int j=0;j<nb;j++) for (int k=0;k<4*nb;k++){
    Box b; int idx[3]={i,j,k}; int n[3]={nb,nb,4*nb};
    for (int d=0;d<3;d++){ b.lo[d]=a0[d]+(a1[d]-a0[d])*idx[d]/n[d]; b.hi[d]=a0[d]+(a1[d]-a0[d])*(idx[d]+1)/n[d]; }
    cells.push_back(b);
  }
  long long nout=0, nok=0, nfail=0; double vol=0, minG=1e300, minC=1e300, minwidth=1e300;
  std::vector<Box> failed;
  #pragma omp parallel for schedule(dynamic,1) reduction(+:nout,nok,nfail,vol) reduction(min:minG,minC,minwidth)
  for (size_t c=0;c<cells.size();c++){
    std::vector<Box> st; st.push_back(cells[c]);
    while(!st.empty()){
      Box b=st.back(); st.pop_back(); double mg[2];
      int r=test(b, mg);
      if (r==0){ nout++;
        if (dump){
          #pragma omp critical
          fprintf(dump,"0 %.17g %.17g %.17g %.17g %.17g %.17g\n", b.lo[0],b.hi[0],b.lo[1],b.hi[1],b.lo[2],b.hi[2]); }
        continue; }
      if (r==1){ nok++;
        if (dump){
          #pragma omp critical
          fprintf(dump,"1 %.17g %.17g %.17g %.17g %.17g %.17g\n", b.lo[0],b.hi[0],b.lo[1],b.hi[1],b.lo[2],b.hi[2]); } vol+=(b.hi[0]-b.lo[0])*(b.hi[1]-b.lo[1])*(b.hi[2]-b.lo[2]); minG=std::min(minG,mg[0]); minC=std::min(minC,mg[1]);
                 minwidth=std::min(minwidth, std::min(b.hi[0]-b.lo[0], std::min(b.hi[1]-b.lo[1], b.hi[2]-b.lo[2]))); continue; }
      int d=0; double w=0; for(int i=0;i<3;i++){ double wi=(b.hi[i]-b.lo[i])*(i==2?0.5:1.0); if(wi>w){w=wi;d=i;} }
      if (b.hi[d]-b.lo[d] < minw){ nfail++;
        #pragma omp critical
        failed.push_back(b);
        continue; }
      double m=0.5*(b.lo[d]+b.hi[d]); Box b1=b,b2=b; b1.hi[d]=m; b2.lo[d]=m; st.push_back(b1); st.push_back(b2);
    }
    #pragma omp critical
    { static size_t done=0; done++; if (done % 64 == 0){ fprintf(stderr, "cells done %zu / %zu\n", done, cells.size()); fflush(stderr);} }
  }
  printf("cells %zu  boxes: outside %lld  proved %lld  FAILED %lld\n", cells.size(), nout, nok, nfail);
  printf("proved volume %.6f  smallest proved box width %.3e  min lower bound gradG2 %.3e  min lower bound -chat %.3e\n", vol, minwidth, minG, minC);
  if (dump) fclose(dump);
  FILE *f=fopen(failfile,"w"); for (auto &b: failed) fprintf(f,"%.17g %.17g %.17g %.17g %.17g %.17g\n", b.lo[0],b.hi[0],b.lo[1],b.hi[1],b.lo[2],b.hi[2]); fclose(f);
  return nfail ? 1 : 0;
}
