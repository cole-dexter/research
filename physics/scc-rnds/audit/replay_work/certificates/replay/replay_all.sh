#!/usr/bin/env bash
# One-step replay of every r19 certificate record (operator; for reviewers). Run from the numerics/ directory:
#   bash replay_all.sh [python]        (default python3)
# Regenerates all uniform/ray certificates into ./replay/ from the code alone, compares them with the stored records
# (ignoring timing fields), re-runs the LD coverage-geometry check, and re-certifies a sample (or all, REPLAY_LD_ALL=1)
# of the LD discs. Expected wall time ~15 min with 4 parallel jobs (LD full replay adds ~20-40 min).
set -e
PY=${1:-python3}
rm -rf replay && mkdir replay && cp *.py *.sh R_l_P5.json replay/ && mkdir replay/ld_out && cp ld_out/l?.jsonl replay/ld_out/
cd replay
export R19_L0=110
rm -f cert_bent_cells_L110.jsonl cert_modeC_cells_L110.jsonl cert_modeB_*_L110*.jsonl
( R19_YTOP=513/500 $PY cert_bent_drive.py 89/250 > bent.log 2>&1 ) & P1=$!
( $PY cert_modeC_drive.py 0.36 0.003 > modeC.log 2>&1 ) & P2=$!
( $PY rl_highfreq.py > hf.log 2>&1 && $PY rl_uniform_I.py > ci.log 2>&1 ) & P3=$!
( $PY cert_modeB.py L 2.2 22 6 > mbL.log 2>&1; $PY cert_modeB_refine.py >> mbL.log 2>&1 && $PY cert_modeB.py R 5.2 52 6 > mbR.log 2>&1 ) & P4=$!
for p in $P1 $P2 $P3 $P4; do wait $p || { echo "child $p failed"; exit 2; }; done
$PY -c "import json,cert_layer as CL,rig_ray as RR; km=float(RR.KM.mid()); recs=[dict(CL.run('L',rho_max=2e-4,w_min=2*km),rho_sub=4,beta_sub=1),dict(CL.run('R',rho_max=2e-3,w_min=5*km,Zs=3.5,T=6.0,th_inf_deg=80.0,beta_sub=4,rho_sub=8),rho_sub=8,beta_sub=4)]; json.dump(dict(L0=CL.L0,records=recs),open('cert_layer_L110.json','w'),indent=1,default=str)"
$PY homotopy_slit.py > homotopy.log 2>&1
$PY ld_cover_check.py > ldcover.log 2>&1
$PY interface_check.py > interface.log 2>&1
$PY - <<'PYEOF'
import json, os, random
def norm(f):
    if f.endswith('.jsonl'):
        out = []
        for l in open(f):
            d = json.loads(l); d.pop('secs', None); out.append(json.dumps(d, sort_keys=True))
        return out
    d = json.load(open(f))
    def strip(x):
        if isinstance(x, dict): return {k: strip(v) for k, v in x.items() if k != 'secs'}
        if isinstance(x, list): return [strip(v) for v in x]
        return x
    return json.dumps(strip(d), sort_keys=True)
files = ['cert_bent_cells_L110.jsonl', 'cert_modeC_cells_L110.jsonl', 'cert_layer_L110.json', 'cert_modeB_L_L110.jsonl',
         'cert_modeB_L_L110_refine.jsonl', 'cert_modeB_R_L110.jsonl', 'homotopy_slit_L110.json', 'rl_highfreq.json', 'rl_uniform_I_L110.json',
         'ld_cover_check.json']
allsame = True
for f in files:
    same = norm(f) == norm('../' + f)
    allsame &= same
    print(f'{f:40s}', 'IDENTICAL' if same else 'DIFFERENT')
print('interface check:', open('interface.log').read().strip().splitlines()[-1])
print('ALL RECORDS REPRODUCED' if allsame else 'SOME RECORDS DIFFER (inspect; float-print digits may differ)')
assert allsame, 'record mismatch'
assert 'ALL PASS' in open('interface.log').read(), 'interface check failed'
PYEOF
# LD: re-certify discs from the records with the same code (sample by default)
$PY - <<'PYEOF'
import json, os, random
from fractions import Fraction as F
import ld_run as LD
allr = []
for l in range(10):
    for line in open(f'ld_out/l{l}.jsonl'):
        d = json.loads(line)
        if d['kind'] == 'cover' and d.get('pass'): allr.append(d)
random.seed(19)
sel = allr if os.environ.get('REPLAY_LD_ALL') == '1' else random.sample(allr, 40) + [d for d in allr if d['ell'] == 0][:5]
bad = 0
for d in sel:
    rec = LD.certify_disc(d['ell'], F(d['cx']), F(d['cy']), F(d['eps']), Ks=(d['K'],))
    bad += not rec['pass_']
print(f'LD re-certified {len(sel)} discs (seed 19), failures: {bad}; code sha {LD.SHA[:12]}')
rok = LD.rouche0(open('rouche_replay.jsonl', 'w'))
print('l=0 Rouche disc re-certified:', rok)
assert bad == 0 and rok, 'LD or Rouche replay failed'
print('REPLAY OK')
PYEOF
