"""Find the images of a lens and store centres and radii of discs for verify.py.  Only needed once; nothing here has to be trusted.
usage: python make_images.py NAME M|L [width]     (L: the first plane holds one very light mass)"""
import sys, json, certs
from certs import *
name, mode = sys.argv[1:3]
if len(sys.argv) > 3: certs.W = float(sys.argv[3])
certs.AXIS = len(sys.argv) > 4
ctx.prec = 700 if mode == 'L' else 200
L = load('../lenses/%s.json' % name)
r = prove(L, multistart(L, 20000, 1, T=60) if mode == 'M' else light(L, 20000, 1)[1])
P0 = json.load(open('../lenses/%s.json' % name))['p'][0][0]; o = acb(q(P0[0]), q(P0[1]))
dg = 180 if mode == 'L' else 50
# centres are stored relative to the first mass
out = [[x.real.mid().str(dg, radius=False), x.imag.mid().str(dg, radius=False)] for x in r[5]]
json.dump(dict(lens=name, precision_bits=ctx.prec, images=out), open('../images/%s.json' % name, 'w'), indent=0)
print(name, r[0], r[1], r[2])
