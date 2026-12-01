"""Second-order Taylor jets in two variables (x, y), generic over the coefficient type
(numpy arrays, Python floats, or flint.arb balls).  J = (f, fx, fy, fxx, fxy, fyy)."""
class Jet:
    __slots__ = ("c",)
    __array_ufunc__ = None      # make numpy defer to Jet for mixed operations
    def __init__(self, f, fx=0, fy=0, fxx=0, fxy=0, fyy=0): self.c = (f, fx, fy, fxx, fxy, fyy)
    @staticmethod
    def lift(v): return v if isinstance(v, Jet) else Jet(v)
    def __add__(s, o):
        o = Jet.lift(o); return Jet(*[a+b for a, b in zip(s.c, o.c)])
    __radd__ = __add__
    def __neg__(s): return Jet(*[-a for a in s.c])
    def __sub__(s, o): return s + (-Jet.lift(o))
    def __rsub__(s, o): return Jet.lift(o) + (-s)
    def __mul__(s, o):
        o = Jet.lift(o); f, fx, fy, fxx, fxy, fyy = s.c; g, gx, gy, gxx, gxy, gyy = o.c
        return Jet(f*g, fx*g+f*gx, fy*g+f*gy, fxx*g+2*fx*gx+f*gxx, fxy*g+fx*gy+fy*gx+f*gxy, fyy*g+2*fy*gy+f*gyy)
    __rmul__ = __mul__
    def compose(s, d0, d1, d2):
        """h(f) given h(f0)=d0, h'(f0)=d1, h''(f0)=d2"""
        f, fx, fy, fxx, fxy, fyy = s.c
        return Jet(d0, d1*fx, d1*fy, d2*fx*fx+d1*fxx, d2*fx*fy+d1*fxy, d2*fy*fy+d1*fyy)
    def inv(s):
        i = 1/s.c[0]; return s.compose(i, -i*i, 2*i*i*i)
    def __truediv__(s, o): return s*Jet.lift(o).inv()
    def __rtruediv__(s, o): return Jet.lift(o)*s.inv()
    def sqrt(s, sqrtfun):
        r = sqrtfun(s.c[0]); return s.compose(r, 1/(2*r), -1/(4*r*s.c[0]))
    def along(s, tx, ty):
        """first-order directional derivative jet: returns (value, d/ds) with d/ds = tx d/dx + ty d/dy (scalars)"""
        return s.c[0], s.c[1]*tx + s.c[2]*ty
def X(zero, one): return Jet(zero, one, zero, zero, zero, zero)
def Y(zero, one): return Jet(zero, zero, one, zero, zero, zero)
