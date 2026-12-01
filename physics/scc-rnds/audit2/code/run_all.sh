#!/bin/sh
# Re-run every audit2 certificate (python-flint 0.9.0).  About 6 min on one core; uses <= 3 cores.
cd "$(dirname "$0")"
( python3 cert_ray.py > ../logs/cert_ray.log 2>&1; python3 cert_CI.py > ../logs/cert_CI.log 2>&1 ) &
( python3 cert_bent.py 0 66 > ../logs/cert_bent.log 2>&1; python3 cert_modeC.py R > ../logs/cert_modeC_R.log 2>&1;
  python3 cert_layer.py > ../logs/cert_layer.log 2>&1; python3 cert_modeB.py L > ../logs/cert_modeB_L.log 2>&1;
  python3 cert_modeB.py R > ../logs/cert_modeB_R.log 2>&1 ) &
( python3 cert_modeC.py L > ../logs/cert_modeC_L.log 2>&1; python3 selftest_tortoise.py > ../logs/selftest_tortoise.log 2>&1 ) &
wait
python3 dispatch.py | tee ../logs/dispatch.log
