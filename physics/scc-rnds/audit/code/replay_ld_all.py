# Re-certify all 415 disc records with the paper's own code (reproduction, not independent).
import json, sys, time
from fractions import Fraction as F
sys.path.insert(0, '.')
import ld_run as LD
allr = []
for l in range(10):
    for line in open(f'ld_out/l{l}.jsonl'):
        d = json.loads(line)
        if d['kind'] == 'cover' and d.get('pass'): allr.append(d)
bad = 0; t0 = time.time()
for i, d in enumerate(allr):
    rec = LD.certify_disc(d['ell'], F(d['cx']), F(d['cy']), F(d['eps']), Ks=(d['K'],))
    bad += not rec['pass_']
    if i % 25 == 0: print(i, len(allr), 'bad', bad, round(time.time() - t0), flush=True)
print(f'LD re-certified {len(allr)} discs, failures: {bad}; code sha {LD.SHA[:12]}; secs {time.time()-t0:.0f}')
