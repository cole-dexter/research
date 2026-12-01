// Independent rigorous verifier for the Claim in notes/verification-spec.md.
// Written from the specification only.  No external crates.
//
// Rigor model (see README.md):
//   * IEEE-754 binary64, round-to-nearest; +,-,*,/,sqrt and fma correctly rounded.
//   * `Iv`  : intervals, widened by one ulp outward after every operation.
//   * `TM`  : first-order Taylor models c0 + sum c_i t_i + [-e,e], t in [-1,1]^3, in the three
//             chart parameters, every rounding error and every nonlinear remainder added to e.
//   * `Jet` : second-order jets in v=(x,y) with TM coefficients (exact differentiation rules).
//   * sin/cos enclosed by our own Taylor series in interval arithmetic.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

// ---------------------------------------------------------------- directed rounding helpers
fn up(x: f64) -> f64 {
    if x.is_nan() || x == f64::INFINITY {
        return x;
    }
    if x == 0.0 {
        return f64::from_bits(1);
    }
    let b = x.to_bits();
    if x > 0.0 {
        f64::from_bits(b + 1)
    } else {
        f64::from_bits(b - 1)
    }
}
fn dn(x: f64) -> f64 {
    -up(-x)
}
/// NaN-propagating max.
fn fmax(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        f64::NAN
    } else if a > b {
        a
    } else {
        b
    }
}
fn fmin(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        f64::NAN
    } else if a < b {
        a
    } else {
        b
    }
}

// ---------------------------------------------------------------- intervals
#[derive(Copy, Clone, Debug)]
struct Iv {
    lo: f64,
    hi: f64,
}
const WHOLE: Iv = Iv { lo: f64::NEG_INFINITY, hi: f64::INFINITY };
impl Iv {
    fn pt(x: f64) -> Iv {
        Iv { lo: x, hi: x }
    }
    fn ok(&self) -> bool {
        self.lo.is_finite() && self.hi.is_finite() && self.lo <= self.hi
    }
    fn add(self, o: Iv) -> Iv {
        Iv { lo: dn(self.lo + o.lo), hi: up(self.hi + o.hi) }
    }
    fn sub(self, o: Iv) -> Iv {
        Iv { lo: dn(self.lo - o.hi), hi: up(self.hi - o.lo) }
    }
    fn neg(self) -> Iv {
        Iv { lo: -self.hi, hi: -self.lo }
    }
    fn mul(self, o: Iv) -> Iv {
        if !self.ok() || !o.ok() {
            return WHOLE;
        }
        let p = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi];
        let mut lo = p[0];
        let mut hi = p[0];
        for &q in &p[1..] {
            lo = fmin(lo, q);
            hi = fmax(hi, q);
        }
        Iv { lo: dn(lo), hi: up(hi) }
    }
    fn sqr(self) -> Iv {
        if !self.ok() {
            return WHOLE;
        }
        if self.lo >= 0.0 {
            Iv { lo: fmax(0.0, dn(self.lo * self.lo)), hi: up(self.hi * self.hi) }
        } else if self.hi <= 0.0 {
            Iv { lo: fmax(0.0, dn(self.hi * self.hi)), hi: up(self.lo * self.lo) }
        } else {
            Iv { lo: 0.0, hi: up(fmax(self.lo * self.lo, self.hi * self.hi)) }
        }
    }
    fn recip(self) -> Iv {
        if !self.ok() {
            return WHOLE;
        }
        if self.lo > 0.0 || self.hi < 0.0 {
            Iv { lo: dn(1.0 / self.hi), hi: up(1.0 / self.lo) }
        } else {
            WHOLE
        }
    }
    fn sqrt(self) -> Iv {
        if !self.ok() || !(self.lo >= 0.0) {
            return WHOLE;
        }
        Iv { lo: fmax(0.0, dn(self.lo.sqrt())), hi: up(self.hi.sqrt()) }
    }
    fn mag(self) -> f64 {
        fmax(self.lo.abs(), self.hi.abs())
    }
}

// pi/2 = PIO2_HI + delta,  delta in [PIO2_LO_A, PIO2_LO_B]
// (pi/2 - fl(pi/2) = 6.123233995736766035868820147292e-17)
const PIO2_HI: f64 = std::f64::consts::FRAC_PI_2;
const PIO2_LO_A: f64 = 6.1232339957367e-17;
const PIO2_LO_B: f64 = 6.1232339957368e-17;

/// Rigorous enclosures of (sin x, cos x) for a double x.
fn sincos_point(x: f64) -> (Iv, Iv) {
    let unit = Iv { lo: -1.0, hi: 1.0 };
    if !x.is_finite() {
        return (WHOLE, WHOLE);
    }
    let k = (x * std::f64::consts::FRAC_2_PI).round();
    if !(k.abs() <= 64.0) {
        return (unit, unit);
    }
    // k*PIO2_HI = p + e exactly (fma)
    let p = k * PIO2_HI;
    let e = k.mul_add(PIO2_HI, -p);
    let r = Iv::pt(x)
        .sub(Iv::pt(p))
        .sub(Iv::pt(e))
        .sub(Iv::pt(k).mul(Iv { lo: PIO2_LO_A, hi: PIO2_LO_B }));
    if !(r.ok() && r.mag() <= 1.0) {
        return (unit, unit);
    }
    let r2 = r.sqr();
    let one = Iv::pt(1.0);
    const NT: i32 = 12;
    // sin r = r * sum_{n=0}^{NT} (-1)^n r^{2n}/(2n+1)!  + R,  |R| <= |r|^27/27! < 1e-27
    let mut acc = one;
    let mut n = NT;
    while n >= 1 {
        let d = ((2 * n) * (2 * n + 1)) as f64; // exact small integer
        acc = one.sub(r2.mul(acc).mul(Iv::pt(d).recip()));
        n -= 1;
    }
    let s = r.mul(acc).add(Iv { lo: -1e-27, hi: 1e-27 });
    // cos r = sum_{n=0}^{NT} (-1)^n r^{2n}/(2n)! + R, |R| <= |r|^26/26! < 1e-26
    let mut acc = one;
    let mut n = NT;
    while n >= 1 {
        let d = ((2 * n - 1) * (2 * n)) as f64;
        acc = one.sub(r2.mul(acc).mul(Iv::pt(d).recip()));
        n -= 1;
    }
    let c = acc.add(Iv { lo: -1e-26, hi: 1e-26 });
    let kk = (k as i64).rem_euclid(4);
    match kk {
        0 => (s, c),
        1 => (c, s.neg()),
        2 => (s.neg(), c.neg()),
        _ => (c.neg(), s),
    }
}

// ---------------------------------------------------------------- scalar abstraction
trait Sc: Copy {
    fn cst(x: f64) -> Self;
    fn add(self, o: Self) -> Self;
    fn sub(self, o: Self) -> Self;
    fn mul(self, o: Self) -> Self;
    fn neg(self) -> Self;
    fn scale(self, s: f64) -> Self;
    fn div_f(self, d: f64) -> Self;
    fn recip(self) -> Self;
    fn sqrt(self) -> Self;
    fn sin(self) -> Self;
    fn cos(self) -> Self;
    fn pow4(self) -> Self;
    fn pow5(self) -> Self;
}

impl Sc for f64 {
    fn cst(x: f64) -> f64 {
        x
    }
    fn add(self, o: f64) -> f64 {
        self + o
    }
    fn sub(self, o: f64) -> f64 {
        self - o
    }
    fn mul(self, o: f64) -> f64 {
        self * o
    }
    fn neg(self) -> f64 {
        -self
    }
    fn scale(self, s: f64) -> f64 {
        self * s
    }
    fn div_f(self, d: f64) -> f64 {
        self / d
    }
    fn recip(self) -> f64 {
        1.0 / self
    }
    fn sqrt(self) -> f64 {
        f64::sqrt(self)
    }
    fn sin(self) -> f64 {
        f64::sin(self)
    }
    fn cos(self) -> f64 {
        f64::cos(self)
    }
    fn pow4(self) -> f64 {
        let a = self * self;
        a * a
    }
    fn pow5(self) -> f64 {
        let a = self * self;
        a * a * self
    }
}

// ---------------------------------------------------------------- Taylor models
/// Represents a function f(t), t in [-1,1]^3, with |f(t) - (c0 + c1 t1 + c2 t2 + c3 t3)| <= e.
#[derive(Copy, Clone, Debug)]
struct TM {
    c: [f64; 4],
    e: f64,
}
/// 2^-48 = 32 * (unit roundoff 2^-53): bound for the accumulated rounding of the few operations
/// producing one coefficient, relative to the sum of magnitudes of the exact terms.
const ROUND: f64 = 3.552713678800501e-15;
/// Inflation covering round-to-nearest evaluation of the (nonnegative) error expressions.
const INFL: f64 = 1.0 + 9.313225746154785e-10; // 1 + 2^-30
/// Absolute slack covering underflow in any of the operations.
const TINY: f64 = 1e-300;

impl TM {
    fn invalid() -> TM {
        TM { c: [f64::NAN; 4], e: f64::INFINITY }
    }
    fn ra(&self) -> f64 {
        self.c[1].abs() + self.c[2].abs() + self.c[3].abs()
    }
    /// upper bound for sup |f - c0|
    fn rad(&self) -> f64 {
        (self.ra() + self.e) * INFL + TINY
    }
    fn range(&self) -> Iv {
        let r = self.rad();
        if !(r.is_finite() && self.c[0].is_finite() && r >= 0.0) {
            return WHOLE;
        }
        let iv = Iv { lo: dn(self.c[0] - r), hi: up(self.c[0] + r) };
        if iv.ok() {
            iv
        } else {
            WHOLE
        }
    }
    /// f(a) for a C^2 function f:  f0 encloses f(a0), f1 encloses f'(a0), and
    /// f''(xi)/2 in [blo, bhi] for all xi in the range of a.
    fn unary(&self, f0: Iv, f1: Iv, blo: f64, bhi: f64) -> TM {
        let rad = self.rad();
        let rad2 = up(rad * rad);
        let rlo = dn(fmin(blo, 0.0) * rad2);
        let rhi = up(fmax(bhi, 0.0) * rad2);
        let rc = 0.5 * (rlo + rhi);
        let re = fmax(rhi - rc, rc - rlo);
        let m0 = 0.5 * (f0.lo + f0.hi);
        let r0 = fmax(f0.hi - m0, m0 - f0.lo);
        let m1 = 0.5 * (f1.lo + f1.hi);
        let r1 = fmax(f1.hi - m1, m1 - f1.lo);
        let ra = self.ra();
        let c = [m0 + rc, m1 * self.c[1], m1 * self.c[2], m1 * self.c[3]];
        let e = (r0 + r1 * ra + f1.mag() * self.e + re
            + ROUND * (m0.abs() + rc.abs() + m1.abs() * ra))
            * INFL
            + TINY;
        if !(e.is_finite() && e >= 0.0 && c.iter().all(|x| x.is_finite())) {
            return TM::invalid();
        }
        TM { c, e }
    }
}

impl Sc for TM {
    fn cst(x: f64) -> TM {
        TM { c: [x, 0.0, 0.0, 0.0], e: 0.0 }
    }
    fn add(self, o: TM) -> TM {
        let c = [self.c[0] + o.c[0], self.c[1] + o.c[1], self.c[2] + o.c[2], self.c[3] + o.c[3]];
        let m = c[0].abs() + c[1].abs() + c[2].abs() + c[3].abs();
        TM { c, e: (self.e + o.e + ROUND * m) * INFL + TINY }
    }
    fn sub(self, o: TM) -> TM {
        let c = [self.c[0] - o.c[0], self.c[1] - o.c[1], self.c[2] - o.c[2], self.c[3] - o.c[3]];
        let m = c[0].abs() + c[1].abs() + c[2].abs() + c[3].abs();
        TM { c, e: (self.e + o.e + ROUND * m) * INFL + TINY }
    }
    fn neg(self) -> TM {
        TM { c: [-self.c[0], -self.c[1], -self.c[2], -self.c[3]], e: self.e }
    }
    fn scale(self, s: f64) -> TM {
        let c = [s * self.c[0], s * self.c[1], s * self.c[2], s * self.c[3]];
        let m = c[0].abs() + c[1].abs() + c[2].abs() + c[3].abs();
        TM { c, e: (s.abs() * self.e + ROUND * m) * INFL + TINY }
    }
    fn div_f(self, d: f64) -> TM {
        let c = [self.c[0] / d, self.c[1] / d, self.c[2] / d, self.c[3] / d];
        let m = c[0].abs() + c[1].abs() + c[2].abs() + c[3].abs();
        TM { c, e: (self.e / d.abs() + ROUND * m) * INFL + TINY }
    }
    fn mul(self, o: TM) -> TM {
        let a = &self.c;
        let b = &o.c;
        let ra = self.ra();
        let rb = o.ra();
        // t_i^2 = 1/2 + (2 t_i^2 - 1)/2 with |2 t_i^2 - 1| <= 1
        let d1 = a[1] * b[1];
        let d2 = a[2] * b[2];
        let d3 = a[3] * b[3];
        let c0 = a[0] * b[0] + 0.5 * (d1 + d2 + d3);
        let c1 = a[0] * b[1] + b[0] * a[1];
        let c2 = a[0] * b[2] + b[0] * a[2];
        let c3 = a[0] * b[3] + b[0] * a[3];
        let q = 0.5 * (d1.abs() + d2.abs() + d3.abs())
            + (a[1] * b[2] + a[2] * b[1]).abs()
            + (a[1] * b[3] + a[3] * b[1]).abs()
            + (a[2] * b[3] + a[3] * b[2]).abs();
        let a0 = a[0].abs();
        let b0 = b[0].abs();
        let ee = q + self.e * (b0 + rb + o.e) + o.e * (a0 + ra);
        let m = a0 * b0 + a0 * rb + b0 * ra + ra * rb;
        TM { c: [c0, c1, c2, c3], e: (ee + ROUND * m) * INFL + TINY }
    }
    fn recip(self) -> TM {
        let x = self.range();
        if !x.ok() {
            return TM::invalid();
        }
        if x.hi < 0.0 {
            return self.neg().recip().neg();
        }
        if !(x.lo > 0.0) {
            return TM::invalid();
        }
        let f0 = Iv::pt(self.c[0]).recip();
        let f1 = f0.sqr().neg();
        // f''/2 = 1/x^3 in (0, 1/lo^3]
        let l = Iv::pt(x.lo);
        let bhi = l.mul(l).mul(l).recip().hi;
        self.unary(f0, f1, 0.0, bhi)
    }
    fn sqrt(self) -> TM {
        let x = self.range();
        if !(x.ok() && x.lo > 0.0) {
            return TM::invalid();
        }
        let s = Iv::pt(self.c[0]).sqrt();
        let f1 = s.add(s).recip();
        // f''/2 = -1/(8 x^{3/2}) in [-1/(8 lo^{3/2}), 0)
        let l = Iv::pt(x.lo);
        let b = l.mul(l.sqrt()).mul(Iv::pt(8.0)).recip().hi;
        self.unary(s, f1, -b, 0.0)
    }
    fn sin(self) -> TM {
        let (s, c) = sincos_point(self.c[0]);
        self.unary(s, c, -0.5, 0.5)
    }
    fn cos(self) -> TM {
        let (s, c) = sincos_point(self.c[0]);
        self.unary(c, s.neg(), -0.5, 0.5)
    }
    fn pow4(self) -> TM {
        let x = self.range();
        if !x.ok() {
            return TM::invalid();
        }
        let a = Iv::pt(self.c[0]);
        let a2 = a.sqr();
        let f0 = a2.sqr();
        let f1 = a2.mul(a).mul(Iv::pt(4.0));
        // f''/2 = 6 x^2
        let b = x.sqr().mul(Iv::pt(6.0));
        self.unary(f0, f1, b.lo, b.hi)
    }
    fn pow5(self) -> TM {
        let x = self.range();
        if !x.ok() {
            return TM::invalid();
        }
        let a = Iv::pt(self.c[0]);
        let a2 = a.sqr();
        let a4 = a2.sqr();
        let f0 = a4.mul(a);
        let f1 = a4.mul(Iv::pt(5.0));
        // f''/2 = 10 x^3 (monotone)
        let l = Iv::pt(x.lo);
        let h = Iv::pt(x.hi);
        let blo = l.mul(l).mul(l).mul(Iv::pt(10.0)).lo;
        let bhi = h.mul(h).mul(h).mul(Iv::pt(10.0)).hi;
        self.unary(f0, f1, blo, bhi)
    }
}

// ---------------------------------------------------------------- second-order jets in (x,y)
/// [f, f_x, f_y, f_xx, f_xy, f_yy] at v = 0
#[derive(Copy, Clone)]
struct Jet<T: Sc> {
    v: [T; 6],
}
impl<T: Sc> Jet<T> {
    fn new(f: T, fx: T, fy: T) -> Self {
        let z = T::cst(0.0);
        Jet { v: [f, fx, fy, z, z, z] }
    }
    fn add(self, o: Self) -> Self {
        let a = &self.v;
        let b = &o.v;
        Jet { v: [a[0].add(b[0]), a[1].add(b[1]), a[2].add(b[2]), a[3].add(b[3]), a[4].add(b[4]), a[5].add(b[5])] }
    }
    fn sub(self, o: Self) -> Self {
        let a = &self.v;
        let b = &o.v;
        Jet { v: [a[0].sub(b[0]), a[1].sub(b[1]), a[2].sub(b[2]), a[3].sub(b[3]), a[4].sub(b[4]), a[5].sub(b[5])] }
    }
    fn neg(self) -> Self {
        let a = &self.v;
        Jet { v: [a[0].neg(), a[1].neg(), a[2].neg(), a[3].neg(), a[4].neg(), a[5].neg()] }
    }
    fn scale(self, s: f64) -> Self {
        let a = &self.v;
        Jet { v: [a[0].scale(s), a[1].scale(s), a[2].scale(s), a[3].scale(s), a[4].scale(s), a[5].scale(s)] }
    }
    fn mul(self, o: Self) -> Self {
        let a = &self.v;
        let b = &o.v;
        Jet {
            v: [
                a[0].mul(b[0]),
                a[1].mul(b[0]).add(a[0].mul(b[1])),
                a[2].mul(b[0]).add(a[0].mul(b[2])),
                a[3].mul(b[0]).add(a[1].mul(b[1]).scale(2.0)).add(a[0].mul(b[3])),
                a[4].mul(b[0]).add(a[1].mul(b[2])).add(a[2].mul(b[1])).add(a[0].mul(b[4])),
                a[5].mul(b[0]).add(a[2].mul(b[2]).scale(2.0)).add(a[0].mul(b[5])),
            ],
        }
    }
    /// product, first-order part only (second derivatives set to 0; must not be used)
    fn mul1(self, o: Self) -> Self {
        let a = &self.v;
        let b = &o.v;
        let z = T::cst(0.0);
        Jet { v: [a[0].mul(b[0]), a[1].mul(b[0]).add(a[0].mul(b[1])), a[2].mul(b[0]).add(a[0].mul(b[2])), z, z, z] }
    }
    /// g = f(h) given f(h0), f'(h0), f''(h0)
    fn compose(self, f0: T, f1: T, f2: T) -> Self {
        let h = &self.v;
        Jet {
            v: [
                f0,
                f1.mul(h[1]),
                f1.mul(h[2]),
                f2.mul(h[1].mul(h[1])).add(f1.mul(h[3])),
                f2.mul(h[1].mul(h[2])).add(f1.mul(h[4])),
                f2.mul(h[2].mul(h[2])).add(f1.mul(h[5])),
            ],
        }
    }
    fn recip(self) -> Self {
        let r = self.v[0].recip();
        let r2 = r.mul(r);
        self.compose(r, r2.neg(), r2.mul(r).scale(2.0))
    }
    fn sqrt(self) -> Self {
        let s = self.v[0].sqrt();
        let f1 = s.recip().scale(0.5); // 1/(2s)
        let f2 = f1.mul(f1).mul(f1).scale(-2.0); // -1/(4 s^3)
        self.compose(s, f1, f2)
    }
}

// ---------------------------------------------------------------- the objects of the spec
struct Geo<T: Sc> {
    u: [[T; 2]; 3],
    lam: [T; 3],
}

fn cross<T: Sc>(a: [T; 2], b: [T; 2]) -> T {
    a[0].mul(b[1]).sub(a[1].mul(b[0]))
}
fn area<T: Sc>(a: [T; 2], b: [T; 2], c: [T; 2]) -> T {
    cross([b[0].sub(a[0]), b[1].sub(a[1])], [c[0].sub(a[0]), c[1].sub(a[1])])
}

fn chart_a<T: Sc>(g1: T, g2: T, be: T) -> Geo<T> {
    let one = T::cst(1.0);
    let zero = T::cst(0.0);
    let phi3 = g1.add(g2);
    let u = [[one, zero], [g1.cos(), g1.sin()], [phi3.cos(), phi3.sin()]];
    let t2 = g1.scale(2.0);
    let t3 = phi3.scale(2.0);
    let e1 = [one, zero];
    let e2 = [t2.cos(), t2.sin()];
    let e3 = [t3.cos(), t3.sin()];
    let mu = [be.cos().div_f(3.0), be.sin().div_f(3.0)];
    let ia = area(e1, e2, e3).recip();
    let lam = [area(mu, e2, e3).mul(ia), area(e1, mu, e3).mul(ia), area(e1, e2, mu).mul(ia)];
    Geo { u, lam }
}

fn chart_b<T: Sc>(g1: T, a: T, be: T) -> Geo<T> {
    let one = T::cst(1.0);
    let zero = T::cst(0.0);
    let u2 = [g1.cos(), g1.sin()];
    let t2 = g1.scale(2.0);
    let e2 = [t2.cos(), t2.sin()];
    let oma = one.sub(a);
    let e12 = [a.add(oma.mul(e2[0])), oma.mul(e2[1])];
    let mu = [be.cos().div_f(3.0), be.sin().div_f(3.0)];
    let d = [mu[0].sub(e12[0]), mu[1].sub(e12[1])];
    // |d|^2 t^2 + 2 (e12.d) t + |e12|^2 - 1 = 0
    let qa = d[0].mul(d[0]).add(d[1].mul(d[1]));
    let qb = e12[0].mul(d[0]).add(e12[1].mul(d[1]));
    let qc = e12[0].mul(e12[0]).add(e12[1].mul(e12[1])).sub(one);
    let disc = qb.mul(qb).sub(qa.mul(qc));
    let t = disc.sqrt().sub(qb).mul(qa.recip());
    let e3 = [e12[0].add(t.mul(d[0])), e12[1].add(t.mul(d[1]))];
    let lam3 = t.recip();
    let om = one.sub(lam3);
    let lam = [a.mul(om), oma.mul(om), lam3];
    let s = one.sub(e3[0]).scale(0.5).sqrt(); // = -sin phi_3
    let u3 = [e3[1].mul(s.scale(2.0).recip()).neg(), s.neg()];
    Geo { u: [[one, zero], u2, u3], lam }
}

struct Pre<T: Sc> {
    s: [T; 3],
    n: T,
}
fn stage1<T: Sc>(g: &Geo<T>) -> Pre<T> {
    let s = [cross(g.u[1], g.u[2]), cross(g.u[2], g.u[0]), cross(g.u[0], g.u[1])];
    let n = g.lam[0]
        .mul(s[1].mul(s[2]))
        .add(g.lam[1].mul(s[2].mul(s[0])))
        .add(g.lam[2].mul(s[0].mul(s[1])));
    Pre { s, n }
}

struct Common<T: Sc> {
    d: [[Jet<T>; 2]; 3],
    rm32: [Jet<T>; 3],
    re: Jet<T>,
    im: Jet<T>,
    absm: Jet<T>,
    tau: [T; 2],
    dtau: [T; 2],
    grad2: T,
    w: [T; 3], // s_i^5 lam_j^4 lam_k^4
}

fn stage2<T: Sc>(g: &Geo<T>, p: &Pre<T>) -> Common<T> {
    let zero = T::cst(0.0);
    let inv_n = p.n.recip();
    let mut d = [[Jet::new(zero, zero, zero); 2]; 3];
    let mut rm32 = [Jet::new(zero, zero, zero); 3];
    let mut re = Jet::new(zero, zero, zero);
    let mut im = Jet::new(zero, zero, zero);
    for i in 0..3 {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        let kappa = g.lam[i].mul(p.s[j].mul(p.s[k])).mul(inv_n);
        // omega_i = (lam_k s_j u_j - lam_j s_k u_k)/N
        let cj = g.lam[k].mul(p.s[j]);
        let ck = g.lam[j].mul(p.s[k]);
        let om = [
            cj.mul(g.u[j][0]).sub(ck.mul(g.u[k][0])).mul(inv_n),
            cj.mul(g.u[j][1]).sub(ck.mul(g.u[k][1])).mul(inv_n),
        ];
        // lam_i(v) = lam_i (1 + om_x y - om_y x)
        let lamv = Jet::new(g.lam[i], g.lam[i].mul(om[1]).neg(), g.lam[i].mul(om[0]));
        let dx = Jet::new(g.u[i][0], kappa, zero);
        let dy = Jet::new(g.u[i][1], zero, kappa);
        let dx2 = dx.mul(dx);
        let dy2 = dy.mul(dy);
        let dxy = dx.mul(dy);
        let rho = dx2.add(dy2);
        let irho = rho.recip();
        let lr = lamv.mul(irho);
        re = re.add(lr.mul(dx2.sub(dy2)));
        im = im.add(lr.mul(dxy.scale(2.0)));
        rm32[i] = irho.mul(rho.sqrt().recip());
        d[i] = [dx, dy];
    }
    let m2 = re.mul(re).add(im.mul(im)); // G = m2 - 1/9: same derivatives
    let absm = m2.sqrt();
    let gx = m2.v[1];
    let gy = m2.v[2];
    let tau = [gy.neg(), gx];
    let dtau = [
        m2.v[4].mul(tau[0]).add(m2.v[5].mul(tau[1])).neg(),
        m2.v[3].mul(tau[0]).add(m2.v[4].mul(tau[1])),
    ];
    let grad2 = gx.mul(gx).add(gy.mul(gy));
    let l4 = [g.lam[0].pow4(), g.lam[1].pow4(), g.lam[2].pow4()];
    let s5 = [p.s[0].pow5(), p.s[1].pow5(), p.s[2].pow5()];
    let w = [s5[0].mul(l4[1].mul(l4[2])), s5[1].mul(l4[2].mul(l4[0])), s5[2].mul(l4[0].mul(l4[1]))];
    Common { d, rm32, re, im, absm, tau, dtau, grad2, w }
}

struct Rep<T: Sc> {
    k2: T,
    chat: T,
    q: T,
    p: T,
    ktau: T,
}
/// which = false: k_a = (-Im m, Re m + |m|);  true: k_b = (|m| - Re m, -Im m)
fn rep<T: Sc>(c: &Common<T>, which: bool) -> Rep<T> {
    let (kx, ky) = if !which { (c.im.neg(), c.re.add(c.absm)) } else { (c.absm.sub(c.re), c.im.neg()) };
    let dd = |f: &Jet<T>| c.tau[0].mul(f.v[1]).add(c.tau[1].mul(f.v[2]));
    let k0 = [kx.v[0], ky.v[0]];
    let k2 = k0[0].mul(k0[0]).add(k0[1].mul(k0[1]));
    let mut l = [T::cst(0.0); 3];
    let mut dl = [T::cst(0.0); 3];
    for i in 0..3 {
        let li = kx.mul1(c.d[i][0]).add(ky.mul1(c.d[i][1])).mul1(c.rm32[i]);
        l[i] = li.v[0];
        dl[i] = dd(&li);
    }
    let mut chat = T::cst(0.0);
    for i in 0..3 {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        chat = chat.add(c.w[i].mul(l[j].mul(dl[k]).sub(l[k].mul(dl[j]))));
    }
    let q = cross(k0, c.tau);
    let dk = [dd(&kx), dd(&ky)];
    let ktau = k0[0].mul(c.tau[0]).add(k0[1].mul(c.tau[1]));
    let p = cross(dk, c.tau).add(cross(k0, c.dtau)).mul(ktau);
    Rep { k2, chat, q, p, ktau }
}

// ---------------------------------------------------------------- boxes and the certification test
#[derive(Copy, Clone, PartialEq)]
enum Chart {
    A,
    B,
}
#[derive(Copy, Clone, Debug)]
struct BoxP {
    lo: [f64; 3],
    hi: [f64; 3],
}
impl BoxP {
    /// Exact affine parametrisation p_i = c_i + r_i t_i covering [lo_i, hi_i].
    fn params(&self) -> [TM; 3] {
        let mut out = [TM::cst(0.0); 3];
        for i in 0..3 {
            let c = 0.5 * (self.lo[i] + self.hi[i]);
            let r = up(fmax(self.hi[i] - c, c - self.lo[i]));
            let mut t = TM::cst(c);
            t.c[i + 1] = r;
            out[i] = t;
        }
        out
    }
}

#[derive(PartialEq, Debug)]
enum Verdict {
    Cert,
    Outside,
    Undecided,
}

const PI_LO: f64 = std::f64::consts::PI; // fl(pi) < pi
fn pi_hi() -> f64 {
    up(std::f64::consts::PI)
}

fn pos(t: &TM) -> bool {
    let r = t.range();
    r.ok() && r.lo > 0.0
}
fn negv(t: &TM) -> bool {
    let r = t.range();
    r.ok() && r.hi < 0.0
}

/// `flip` = negative control: require chat > 0 instead of chat < 0.
fn check(chart: Chart, b: &BoxP, flip: bool) -> Verdict {
    let pr = b.params();
    let geo = match chart {
        Chart::A => {
            // g1 >= g2 fails on the whole box
            if b.lo[1] > b.hi[0] {
                return Verdict::Outside;
            }
            // g2 >= 2pi - g1 - g2 fails on the whole box:  g1 + 2 g2 < 2 pi
            let sum = up(b.hi[0] + up(2.0 * b.hi[1]));
            if sum < 2.0 * PI_LO {
                return Verdict::Outside;
            }
            let g = chart_a(pr[0], pr[1], pr[2]);
            for i in 0..3 {
                if negv(&g.lam[i]) {
                    return Verdict::Outside;
                }
            }
            g
        }
        Chart::B => chart_b(pr[0], pr[1], pr[2]),
    };
    let p1 = stage1(&geo);
    if !pos(&p1.n) {
        return Verdict::Undecided;
    }
    let c = stage2(&geo, &p1);
    if !pos(&c.grad2) {
        return Verdict::Undecided;
    }
    // preferred representation: k_a when cos(beta) >= 0 at the centre
    let first_b = pr[2].c[0].cos() < 0.0; // heuristic only
    for which in [first_b, !first_b] {
        let r = rep(&c, which);
        if !pos(&r.k2) {
            continue;
        }
        let chat_ok = if flip { pos(&r.chat) } else { negv(&r.chat) };
        if !chat_ok {
            continue;
        }
        if pos(&r.q) || negv(&r.q) || pos(&r.p) {
            return Verdict::Cert;
        }
    }
    Verdict::Undecided
}

fn root_box(chart: Chart) -> BoxP {
    let two_pi_hi = up(2.0 * pi_hi());
    match chart {
        // g1 in [2pi/3, 2.95], g2 in [(2pi-2.95)/2, 2.95] (superset of the g2-range), beta in [0,2pi]
        Chart::A => BoxP { lo: [2.0943951023931, 1.66, 0.0], hi: [up(2.95), up(2.95), two_pi_hi] },
        Chart::B => BoxP { lo: [dn(2.94), 0.0, 0.0], hi: [pi_hi(), 1.0, two_pi_hi] },
    }
}

#[derive(Default)]
struct Stats {
    cert: u64,
    outside: u64,
    failed: Vec<BoxP>,
    min_side: f64,
    min_maxside: f64,
    max_depth: u32,
}

fn process(chart: Chart, root: BoxP, flip: bool, minw: f64, wts: [f64; 3], st: &mut Stats) {
    let mut stack: Vec<(BoxP, u32)> = vec![(root, 0)];
    while let Some((b, depth)) = stack.pop() {
        let v = check(chart, &b, flip);
        let w = [b.hi[0] - b.lo[0], b.hi[1] - b.lo[1], b.hi[2] - b.lo[2]];
        match v {
            Verdict::Cert | Verdict::Outside => {
                if v == Verdict::Cert {
                    st.cert += 1;
                } else {
                    st.outside += 1;
                }
                let mn = w[0].min(w[1]).min(w[2]);
                let mx = w[0].max(w[1]).max(w[2]);
                if mn < st.min_side {
                    st.min_side = mn;
                }
                if mx < st.min_maxside {
                    st.min_maxside = mx;
                }
                if depth > st.max_depth {
                    st.max_depth = depth;
                }
            }
            Verdict::Undecided => {
                let mut bi = 0;
                for i in 1..3 {
                    if w[i] * wts[i] > w[bi] * wts[bi] {
                        bi = i;
                    }
                }
                if !(w[bi] * wts[bi] > minw) {
                    st.failed.push(b);
                    continue;
                }
                let m = 0.5 * (b.lo[bi] + b.hi[bi]);
                let mut b1 = b;
                let mut b2 = b;
                b1.hi[bi] = m;
                b2.lo[bi] = m;
                stack.push((b1, depth + 1));
                stack.push((b2, depth + 1));
            }
        }
    }
}

fn run_chart(chart: Chart, flip: bool, minw: f64, wts: [f64; 3], threads: usize) -> (Stats, f64) {
    let t0 = Instant::now();
    let root = root_box(chart);
    // initial grid of tasks (cells share faces exactly: cut points are computed once)
    let nd = [8usize, 8, 32];
    let mut cuts: Vec<Vec<f64>> = Vec::new();
    for i in 0..3 {
        let mut v = Vec::new();
        for k in 0..=nd[i] {
            let x = if k == 0 {
                root.lo[i]
            } else if k == nd[i] {
                root.hi[i]
            } else {
                root.lo[i] + (root.hi[i] - root.lo[i]) * (k as f64) / (nd[i] as f64)
            };
            v.push(x);
        }
        cuts.push(v);
    }
    let mut tasks = Vec::new();
    for i in 0..nd[0] {
        for j in 0..nd[1] {
            for k in 0..nd[2] {
                tasks.push(BoxP { lo: [cuts[0][i], cuts[1][j], cuts[2][k]], hi: [cuts[0][i + 1], cuts[1][j + 1], cuts[2][k + 1]] });
            }
        }
    }
    let next = AtomicUsize::new(0);
    let total = Mutex::new(Stats { min_side: f64::INFINITY, min_maxside: f64::INFINITY, ..Default::default() });
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| {
                let mut st = Stats { min_side: f64::INFINITY, min_maxside: f64::INFINITY, ..Default::default() };
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= tasks.len() {
                        break;
                    }
                    process(chart, tasks[i], flip, minw, wts, &mut st);
                }
                let mut t = total.lock().unwrap();
                t.cert += st.cert;
                t.outside += st.outside;
                t.failed.extend(st.failed);
                t.min_side = t.min_side.min(st.min_side);
                t.min_maxside = t.min_maxside.min(st.min_maxside);
                t.max_depth = t.max_depth.max(st.max_depth);
            });
        }
    });
    (total.into_inner().unwrap(), t0.elapsed().as_secs_f64())
}

fn report(name: &str, chart: Chart, flip: bool, minw: f64, wts: [f64; 3], threads: usize) -> bool {
    let (st, secs) = run_chart(chart, flip, minw, wts, threads);
    let root = root_box(chart);
    println!("== Chart {} {}", name, if flip { "(NEGATIVE CONTROL: target sign of chat flipped)" } else { "" });
    println!("   root box: lo = {:?}, hi = {:?}", root.lo, root.hi);
    println!("   boxes certified (Claim holds on whole box): {}", st.cert);
    println!("   boxes certified outside the domain:          {}", st.outside);
    println!("   boxes FAILED (undecided at minimum width):    {}", st.failed.len());
    println!("   smallest side of any terminal box:            {:.6e}", st.min_side);
    println!("   smallest (largest side) of any terminal box:  {:.6e}", st.min_maxside);
    println!("   max bisection depth below the initial grid:   {}", st.max_depth);
    println!("   min width parameter {:.3e}, split weights {:?}, threads {}", minw, wts, threads);
    println!("   runtime: {:.1} s", secs);
    for (i, b) in st.failed.iter().enumerate() {
        if i >= 50 {
            println!("   ... ({} more failed boxes)", st.failed.len() - 50);
            break;
        }
        println!("   FAILED box lo={:?} hi={:?}", b.lo, b.hi);
    }
    st.failed.is_empty() && st.cert > 0
}

// ---------------------------------------------------------------- float sanity sampling
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> f64 {
        // xorshift64*
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        let x = self.0.wrapping_mul(0x2545F4914F6CDD1D);
        (x >> 11) as f64 / (1u64 << 53) as f64
    }
    fn range(&mut self, a: f64, b: f64) -> f64 {
        a + (b - a) * self.next()
    }
}

struct FloatVals {
    n: f64,
    grad2: f64,
    chat: f64,
    chat_norm: f64,
    qn: f64,
    p: f64,
    ok: bool,
}
fn float_eval(geo: &Geo<f64>) -> FloatVals {
    let p1 = stage1(geo);
    let c = stage2(geo, &p1);
    let ra = rep(&c, false);
    let rb = rep(&c, true);
    let claim = |r: &Rep<f64>| r.k2 > 0.0 && r.chat < 0.0 && (r.q != 0.0 || r.p > 0.0);
    let ok = p1.n > 0.0 && c.grad2 > 0.0 && (claim(&ra) || claim(&rb));
    let r = if ra.k2 >= rb.k2 { ra } else { rb };
    FloatVals {
        n: p1.n,
        grad2: c.grad2,
        chat: r.chat,
        chat_norm: r.chat / r.k2,
        qn: r.q.abs() / (r.k2 * c.grad2).sqrt(),
        p: r.p,
        ok,
    }
}

fn in_domain_a(g1: f64, g2: f64, geo: &Geo<f64>) -> bool {
    let g3 = 2.0 * std::f64::consts::PI - g1 - g2;
    g1 >= g2 && g2 >= g3 && geo.lam.iter().all(|&l| l >= 0.0)
}

fn sample(npts: usize) {
    for (name, chart) in [("A", Chart::A), ("B", Chart::B)] {
        let mut rng = Rng(0x9E3779B97F4A7C15 ^ (name.as_bytes()[0] as u64));
        let root = root_box(chart);
        let mut r_n = (f64::INFINITY, f64::NEG_INFINITY);
        let mut r_g = r_n;
        let mut r_c = r_n;
        let mut r_cn = r_n;
        let mut min_qp = f64::INFINITY;
        let mut min_qp_at = [0.0; 3];
        let mut maxchat_at = [0.0; 3];
        let mut bad = 0usize;
        let mut cnt = 0usize;
        let mut tries = 0usize;
        while cnt < npts {
            tries += 1;
            let mut p = [0.0; 3];
            for i in 0..3 {
                p[i] = rng.range(root.lo[i], root.hi[i]);
                // put a fraction of the samples exactly on faces of the box
                let z = rng.next();
                if z < 0.03 {
                    p[i] = root.lo[i];
                } else if z < 0.06 {
                    p[i] = root.hi[i];
                }
            }
            let geo = match chart {
                Chart::A => {
                    // a fraction of samples on the faces g1 = g2 and g2 = g3
                    let z = rng.next();
                    if z < 0.05 {
                        p[1] = p[0];
                    } else if z < 0.10 {
                        p[1] = std::f64::consts::PI - 0.5 * p[0];
                    }
                    let g = chart_a(p[0], p[1], p[2]);
                    if !in_domain_a(p[0], p[1], &g) {
                        continue;
                    }
                    g
                }
                Chart::B => chart_b(p[0], p[1], p[2]),
            };
            cnt += 1;
            let f = float_eval(&geo);
            if !f.ok || !f.chat.is_finite() {
                bad += 1;
                if bad <= 10 {
                    println!("   float violation at p = {:?}: N={:e} grad2={:e} chat={:e} qn={:e} P={:e}", p, f.n, f.grad2, f.chat, f.qn, f.p);
                }
            }
            let upd = |r: &mut (f64, f64), x: f64| {
                if x < r.0 {
                    r.0 = x;
                }
                if x > r.1 {
                    r.1 = x;
                }
            };
            upd(&mut r_n, f.n);
            upd(&mut r_g, f.grad2);
            if f.chat > r_c.1 {
                maxchat_at = p;
            }
            upd(&mut r_c, f.chat);
            upd(&mut r_cn, f.chat_norm);
            let qp = f.qn.max(f.p);
            if qp < min_qp {
                min_qp = qp;
                min_qp_at = p;
            }
        }
        println!("== Float sanity, chart {}: {} domain points ({} draws)", name, cnt, tries);
        println!("   N        in [{:.6}, {:.6}]", r_n.0, r_n.1);
        println!("   gradG2   in [{:.6}, {:.6}]", r_g.0, r_g.1);
        println!("   chat (rep. with larger |k(0)|) in [{:.6e}, {:.6e}]   (max at p = {:?})", r_c.0, r_c.1, maxchat_at);
        println!("   chat/|k(0)|^2 (rep.-independent) in [{:.6e}, {:.6e}]", r_cn.0, r_cn.1);
        println!("   min over points of max(|q|/(|k||tau|), P) = {:.6e}  (at p = {:?})", min_qp, min_qp_at);
        println!("   points where the Claim fails in float: {}", bad);
    }
}

// ---------------------------------------------------------------- self tests
/// direct (jet-free) evaluation at displacement v: returns (|m|^2, k, Lhat[3])
fn direct(geo: &Geo<f64>, v: [f64; 2], which: bool) -> (f64, [f64; 2], [f64; 3]) {
    let u = &geo.u;
    let lam = &geo.lam;
    let cr = |a: [f64; 2], b: [f64; 2]| a[0] * b[1] - a[1] * b[0];
    let s = [cr(u[1], u[2]), cr(u[2], u[0]), cr(u[0], u[1])];
    let n = lam[0] * s[1] * s[2] + lam[1] * s[2] * s[0] + lam[2] * s[0] * s[1];
    let mut re = 0.0;
    let mut im = 0.0;
    let mut ds = [[0.0; 2]; 3];
    let mut rhos = [0.0; 3];
    for i in 0..3 {
        let j = (i + 1) % 3;
        let k = (i + 2) % 3;
        let kappa = lam[i] * s[j] * s[k] / n;
        let om = [
            (lam[k] * s[j] * u[j][0] - lam[j] * s[k] * u[k][0]) / n,
            (lam[k] * s[j] * u[j][1] - lam[j] * s[k] * u[k][1]) / n,
        ];
        let lv = lam[i] * (1.0 + cr(om, v));
        let d = [u[i][0] + kappa * v[0], u[i][1] + kappa * v[1]];
        let rho = d[0] * d[0] + d[1] * d[1];
        re += lv * (d[0] * d[0] - d[1] * d[1]) / rho;
        im += lv * 2.0 * d[0] * d[1] / rho;
        ds[i] = d;
        rhos[i] = rho;
    }
    let m2 = re * re + im * im;
    let am = m2.sqrt();
    let k = if !which { [-im, re + am] } else { [am - re, -im] };
    let mut l = [0.0; 3];
    for i in 0..3 {
        l[i] = (k[0] * ds[i][0] + k[1] * ds[i][1]) / rhos[i].powf(1.5);
    }
    (m2, k, l)
}

fn selftest() -> bool {
    let mut okall = true;
    // 1. sin/cos enclosures vs libm
    let mut rng = Rng(12345);
    let mut maxw: f64 = 0.0;
    for _ in 0..200000 {
        let x = rng.range(-1.0, 13.0);
        let (s, c) = sincos_point(x);
        maxw = maxw.max(s.hi - s.lo).max(c.hi - c.lo);
        let (fs, fc) = (x.sin(), x.cos());
        if !(s.lo - 4e-16 <= fs && fs <= s.hi + 4e-16 && c.lo - 4e-16 <= fc && fc <= c.hi + 4e-16) {
            println!("sincos mismatch at {}", x);
            okall = false;
        }
        let one = s.sqr().add(c.sqr());
        if !(one.lo <= 1.0 && 1.0 <= one.hi) {
            println!("sin^2+cos^2 enclosure fails at {}", x);
            okall = false;
        }
    }
    println!("selftest 1: sin/cos enclosures consistent with libm; max enclosure width {:.3e}", maxw);

    // 2. jets vs finite differences (float), both charts, both representations
    let mut worst: f64 = 0.0;
    for t in 0..400 {
        let chart = if t % 2 == 0 { Chart::A } else { Chart::B };
        let root = root_box(chart);
        let p = [rng.range(root.lo[0], root.hi[0]), rng.range(root.lo[1], root.hi[1]), rng.range(root.lo[2], root.hi[2])];
        let geo = match chart {
            Chart::A => {
                let g = chart_a(p[0], p[1], p[2]);
                if !in_domain_a(p[0], p[1], &g) {
                    continue;
                }
                g
            }
            Chart::B => chart_b(p[0], p[1], p[2]),
        };
        let p1 = stage1(&geo);
        let c = stage2(&geo, &p1);
        for which in [false, true] {
            let r = rep(&c, which);
            if r.k2 < 1e-3 {
                continue;
            }
            let h = 1e-3;
            let f = |x: f64, y: f64| direct(&geo, [x, y], which);
            let (g0, k0, l0) = f(0.0, 0.0);
            let (gpx, kpx, lpx) = f(h, 0.0);
            let (gmx, kmx, lmx) = f(-h, 0.0);
            let (gpy, kpy, lpy) = f(0.0, h);
            let (gmy, kmy, lmy) = f(0.0, -h);
            let gpp = f(h, h).0;
            let gpm = f(h, -h).0;
            let gmp = f(-h, h).0;
            let gmm = f(-h, -h).0;
            let gx = (gpx - gmx) / (2.0 * h);
            let gy = (gpy - gmy) / (2.0 * h);
            let gxx = (gpx - 2.0 * g0 + gmx) / (h * h);
            let gyy = (gpy - 2.0 * g0 + gmy) / (h * h);
            let gxy = (gpp - gpm - gmp + gmm) / (4.0 * h * h);
            let tau = [-gy, gx];
            let dtau = [-(gxy * tau[0] + gyy * tau[1]), gxx * tau[0] + gxy * tau[1]];
            let mut dk = [0.0; 2];
            for a in 0..2 {
                dk[a] = tau[0] * (kpx[a] - kmx[a]) / (2.0 * h) + tau[1] * (kpy[a] - kmy[a]) / (2.0 * h);
            }
            let mut dl = [0.0; 3];
            for i in 0..3 {
                dl[i] = tau[0] * (lpx[i] - lmx[i]) / (2.0 * h) + tau[1] * (lpy[i] - lmy[i]) / (2.0 * h);
            }
            let cr = |a: [f64; 2], b: [f64; 2]| a[0] * b[1] - a[1] * b[0];
            let q = cr(k0, tau);
            let pp = (cr(dk, tau) + cr(k0, dtau)) * (k0[0] * tau[0] + k0[1] * tau[1]);
            let mut chat = 0.0;
            let mut scale = 0.0;
            for i in 0..3 {
                let j = (i + 1) % 3;
                let k = (i + 2) % 3;
                let w = p1.s[i].powi(5) * geo.lam[j].powi(4) * geo.lam[k].powi(4);
                chat += w * (l0[j] * dl[k] - l0[k] * dl[j]);
                scale += w.abs() * (l0[j].abs() * dl[k].abs() + l0[k].abs() * dl[j].abs());
            }
            let e1 = (gx * gx + gy * gy - c.grad2).abs() / c.grad2;
            let e2 = (q - r.q).abs() / (1e-9 + (r.k2 * c.grad2).sqrt());
            let e3 = (pp - r.p).abs() / (1e-9 + r.p.abs() + r.k2 * c.grad2);
            let e4 = (chat - r.chat).abs() / (1e-300 + scale);
            let e5 = (g0 - 1.0 / 9.0).abs();
            let e = e1.max(e2).max(e3).max(e4).max(e5);
            if e > worst {
                worst = e;
            }
            if e > 1e-4 {
                println!("jet/FD mismatch chart {} p={:?} which={} errs {:e} {:e} {:e} {:e} {:e}", if chart == Chart::A { "A" } else { "B" }, p, which, e1, e2, e3, e4, e5);
                okall = false;
            }
        }
    }
    println!("selftest 2: jets vs finite differences (gradG2, q, P, chat, G(0)=0): worst relative discrepancy {:.3e}", worst);

    // 3. Taylor-model enclosures contain float values at random points of random boxes
    let mut ntest = 0;
    let mut nviol = 0;
    for t in 0..3000 {
        let chart = if t % 2 == 0 { Chart::A } else { Chart::B };
        let root = root_box(chart);
        let wd = 10f64.powf(rng.range(-3.0, -1.0));
        let mut b = BoxP { lo: [0.0; 3], hi: [0.0; 3] };
        for i in 0..3 {
            let c = rng.range(root.lo[i], root.hi[i]);
            b.lo[i] = c - wd * (root.hi[i] - root.lo[i]) * rng.next();
            b.hi[i] = c + wd * (root.hi[i] - root.lo[i]) * rng.next();
        }
        let pr = b.params();
        let (gt, name) = match chart {
            Chart::A => (chart_a(pr[0], pr[1], pr[2]), "A"),
            Chart::B => (chart_b(pr[0], pr[1], pr[2]), "B"),
        };
        let p1t = stage1(&gt);
        if !pos(&p1t.n) {
            continue;
        }
        let ct = stage2(&gt, &p1t);
        let rt = [rep(&ct, false), rep(&ct, true)];
        for _ in 0..20 {
            let mut p = [0.0; 3];
            for i in 0..3 {
                let z = rng.next();
                p[i] = if z < 0.1 { b.lo[i] } else if z < 0.2 { b.hi[i] } else { rng.range(b.lo[i], b.hi[i]) };
            }
            let gf = match chart {
                Chart::A => chart_a(p[0], p[1], p[2]),
                Chart::B => chart_b(p[0], p[1], p[2]),
            };
            let p1f = stage1(&gf);
            let cf = stage2(&gf, &p1f);
            let rf = [rep(&cf, false), rep(&cf, true)];
            let mut pairs: Vec<(&str, TM, f64)> = vec![
                ("lam1", gt.lam[0], gf.lam[0]),
                ("lam2", gt.lam[1], gf.lam[1]),
                ("lam3", gt.lam[2], gf.lam[2]),
                ("u3x", gt.u[2][0], gf.u[2][0]),
                ("u3y", gt.u[2][1], gf.u[2][1]),
                ("N", p1t.n, p1f.n),
                ("grad2", ct.grad2, cf.grad2),
                ("dtau0", ct.dtau[0], cf.dtau[0]),
                ("dtau1", ct.dtau[1], cf.dtau[1]),
            ];
            for w in 0..2 {
                pairs.push(("k2", rt[w].k2, rf[w].k2));
                pairs.push(("chat", rt[w].chat, rf[w].chat));
                pairs.push(("q", rt[w].q, rf[w].q));
                pairs.push(("P", rt[w].p, rf[w].p));
                pairs.push(("ktau", rt[w].ktau, rf[w].ktau));
            }
            for (nm, tm, fv) in pairs {
                let r = tm.range();
                if !r.ok() {
                    continue;
                }
                ntest += 1;
                // allow float evaluation error of the reference value
                let slack = 1e-11 * (1.0 + fv.abs());
                if !(r.lo - slack <= fv && fv <= r.hi + slack) {
                    nviol += 1;
                    if nviol <= 10 {
                        println!("TM enclosure violated: chart {} {} box {:?} p {:?}: [{:e},{:e}] vs {:e}", name, nm, b, p, r.lo, r.hi, fv);
                    }
                }
            }
        }
    }
    println!("selftest 3: {} Taylor-model enclosures tested against float point values, {} violations", ntest, nviol);
    if nviol > 0 {
        okall = false;
    }
    println!("selftest overall: {}", if okall { "PASS" } else { "FAIL" });
    okall
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mode = args.get(1).map(|s| s.as_str()).unwrap_or("verify");
    let mut minw = 1e-7;
    let mut threads = 3usize;
    let mut wts = [1.0, 1.0, 1.0];
    let mut which = "all".to_string();
    let mut npts = 200000usize;
    let mut i = 2;
    while i < args.len() {
        match args[i].as_str() {
            "--minw" => {
                minw = args[i + 1].parse().unwrap();
                i += 1;
            }
            "--threads" => {
                threads = args[i + 1].parse::<usize>().unwrap().min(3).max(1);
                i += 1;
            }
            "--wts" => {
                for k in 0..3 {
                    wts[k] = args[i + 1 + k].parse().unwrap();
                }
                i += 3;
            }
            "--chart" => {
                which = args[i + 1].clone();
                i += 1;
            }
            "--npts" => {
                npts = args[i + 1].parse().unwrap();
                i += 1;
            }
            _ => panic!("unknown argument {}", args[i]),
        }
        i += 1;
    }
    match mode {
        "verify" | "negative" => {
            let flip = mode == "negative";
            let mut all = true;
            if which == "all" || which == "A" {
                all &= report("A", Chart::A, flip, minw, wts, threads);
            }
            if which == "all" || which == "B" {
                all &= report("B", Chart::B, flip, minw, wts, threads);
            }
            if !flip {
                println!("OVERALL: {}", if all { "CLAIM CERTIFIED on every chart that was run (no FAILED boxes)" } else { "NOT CERTIFIED" });
            } else {
                println!("NEGATIVE CONTROL: see counts above (expected: 0 boxes certified)");
            }
        }
        "sample" => sample(npts),
        "selftest" => {
            if !selftest() {
                std::process::exit(1);
            }
        }
        _ => panic!("modes: verify | negative | sample | selftest"),
    }
}
