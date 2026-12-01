# Numerical (non-rigorous) re-test of the 3pi/8-ray inequality of Section 4.3 with an independent integrator.
import numpy as np, json
from scipy.integrate import solve_ivp
M=6903/8602; Q2=3002/4301; Lam=1200/4301
km=20580/1552661; kp=9/782; kc=147/2024; a0=0.6*km
f=lambda r:1-2*M/r+Q2/r**2-Lam*r*r/3
fp=lambda r:2*M/r**2-2*Q2/r**3-2*Lam*r/3
rP=(3*M+np.sqrt(9*M*M-8*Q2))/2
th=3*np.pi/8; e=np.exp(1j*th)
def path(sign, target, smax):
    ev=lambda s,y: abs(y[0]+1j*y[1]-target)-1e-7
    ev.terminal=True
    rhs=lambda s,y:(lambda z:[z.real,z.imag])(sign*e*f(y[0]+1j*y[1]))
    sol=solve_ivp(rhs,[0,smax],[rP,0.0],rtol=1e-11,atol=1e-13,events=ev,dense_output=True,max_step=0.5)
    s=np.linspace(0,sol.t[-1],400001); y=sol.sol(s); return s, y[0]+1j*y[1]
sL,rL=path(-1,1.0,4000); sR,rR=path(+1,2.0,2000)
print('left end |r-1|=%.2e after s=%.1f ; right end |r-2|=%.2e after s=%.1f'%(abs(rL[-1]-1),sL[-1],abs(rR[-1]-2),sR[-1]))
# slit-domain condition: first exit from U = C \ ((-inf,1] u [2,inf)) must happen inside D(1,1/20) resp. D(2,1)
def first_cut_cross(r, left):
    im=r.imag; idx=np.where(np.sign(im[1:])*np.sign(im[:-1])<0)[0]
    for i in idx:
        x=r[i].real
        if (left and x<=1) or ((not left) and x>=2) or True:
            onslit = (x<=1) or (x>=2)
            if onslit: return i, r[i]
    return None, None
for nm,r,c,rad in (('L',rL,1.0,0.05),('R',rR,2.0,1.0)):
    i,z=first_cut_cross(r, nm=='L')
    inside=np.abs(r-c)<rad; k=np.argmax(inside)  # first index inside disc
    stays=bool(np.all(inside[k:]))
    realcross=[(j,r[j].real) for j in np.where(np.sign(r.imag[1:])*np.sign(r.imag[:-1])<0)[0][:3]]
    print(nm,'first index in D_h:',k,' stays in D_h afterwards:',stays,' first slit crossing index:',i,'at',z,' first real-axis crossings',realcross)
    print('   max|r-c| after entry %.4f;'%np.abs(r[k:]-c).max(), 'max|r| %.4f min|r| %.4f, min dist to 0.95: %.4f, to -3.95: %.3f'%(np.abs(r).max(),np.abs(r).min(),np.abs(r-0.95).min(),np.abs(r+3.95).min()))
r=np.concatenate([rL,rR])
V0=f(r)/r**2; V1=f(r)*fp(r)/r
rows=json.load(open('../replay_work/certificates/rl_highfreq.json'))['rows']
print(rows[0])
bad=0
for row in rows:
    l=row.get('l', row.get('ell')); R=None
    for k in ('R','R_km','R_over_km'):
        if k in row: R=float(__import__("fractions").Fraction(row[k]))
    L=l*(l+1); S=(L*V0+V1); S=(S.real+S.imag).max()
    wR=R*km
    m=min(wR*wR-S, wR*wR-2*wR*a0-a0*a0-S)
    Rcrit=(a0+np.sqrt(2*a0*a0+max(S,0)))/km
    if l in (0,1,2,5,9,10,20,39): print('l=%2d  R_l/km=%7.2f  sup(ReV+ImV)=%.5f  min sqrt2*B=%.5f  critical R/km=%.2f'%(l,R,S,m,Rcrit))
    bad+= (m<=0)
print('violations:',bad)
# C-I (Section 5.2): y^2 Om^2 - S0 - 2 y Om a0 h0 - (a0^2+max(S1,0)) h0^2 > 0 at y = 513/500, h0 = 110^-1/2
Om2=f(rP)/rP**2; S0=(V0.real+V0.imag).max(); S1=(V1.real+V1.imag).max(); y=513/500; h0=110**-0.5
val=y*y*Om2-S0-2*y*np.sqrt(Om2)*a0*h0-(a0*a0+max(S1,0))*h0*h0
print('C-I: Omega^2=%.9f S0=%.9f S1=%.6f  lhs=%.3e (must be >0); S0/Om2=%.6f -> pure-ray threshold y>%.5f'%(Om2,S0,S1,val,S0/Om2,np.sqrt(S0/Om2)))
print(json.load(open('../replay_work/certificates/rl_uniform_I_L110.json')))
