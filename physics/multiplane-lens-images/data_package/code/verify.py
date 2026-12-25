"""Check the image counts.  For every lens it reads the listed centres and proves, in ball arithmetic, that each lies in its own
disc containing exactly one image, that this image is nondegenerate, and that the discs are disjoint.
This proves "at least n".  "Exactly n" is proved by exact.py (see README).    usage: python verify.py [NAME ...]"""
import sys, json, glob, os, time
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
from ball import *
names = sys.argv[1:] or sorted(os.path.basename(f)[:-5] for f in glob.glob(here + '/../images/*.json'))
def dec(s): return arb(s)
for n in names:
    I = json.load(open(here + '/../images/%s.json' % n)); ctx.prec = I['precision_bits']; t = time.time()
    L = load(here + '/../lenses/%s.json' % n); r = prove(L, [acb(dec(a), dec(b)) for a, b in I['images']])
    print('%-18s listed %d, proved %d (+%d, -%d), smallest |det J| %.3g, %.1f s' % (n, len(I['images']), r[0], r[1], r[2], r[4], time.time() - t), flush=True)
