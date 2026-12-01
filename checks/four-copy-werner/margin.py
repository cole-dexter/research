from pathlib import Path
from fractions import Fraction as F
import argparse
import re

parser = argparse.ArgumentParser(description="Audit the four-copy continuation using Tomar's reference logs.")
parser.add_argument("expected", type=Path, help="release_k4/expected directory from Zenodo record 23992387")
args = parser.parse_args()
certificates = []
for path in args.expected.glob('verify_t*.log'):
    log = path.read_text()
    assert 'SLACK_CERTIFICATE_PASS' in log
    t, nu = re.search(r'k=4 d=3 t=([0-9/]+) nu=([0-9/]+)', log).groups()
    certificates.append((F(t), F(nu)))
u, nu = max(certificates, key=lambda pair: pair[0]/(1-2*pair[1]))
assert len(certificates)==6 and u==F(4979,10000)
residual_bound = F(19,10**13)
assert F('1.859489e-12') < residual_bound
margin = nu-residual_bound
v = F('0.49791143285')
U = u/(1-2*nu)
assert v < u/(1-2*margin) < U < F('0.49791143286')
a1 = 1/(4*U)
assert a1 < F(2,3) and 0 < 1/(3*U) < 1
for t, trace_slack in certificates:
    assert 1-4*t*a1 >= 2*trace_slack
assert 1-4*F('0.497912')*a1 < 0
assert F(1,2)-u-nu-residual_bound > F('0.002')
print('Four-copy guarantee t =',v, '| endpoint',F(1,2))
print('Upper limit from six scalar inputs and lifted tests:',float(U))
