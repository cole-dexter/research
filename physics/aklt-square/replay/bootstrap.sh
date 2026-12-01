#!/usr/bin/env bash
# Bootstrap for the independent verification of pmaronow/aklt-lean v1.0 on a fresh Ubuntu 24.04 server.
# Run as a normal user with sudo rights (or as root).  Idempotent.  Nothing here starts the long computations.
# No GitHub login is needed: the release assets are public.
set -euo pipefail
WORK="${WORK:-$HOME/aklt-replay}"
mkdir -p "$WORK/logs"; cd "$WORK"
echo "== system packages"
sudo apt-get update -y
sudo apt-get install -y git curl wget python3 python3-yaml python3-pip time util-linux coreutils zstd tmux htop build-essential bubblewrap jq
echo "== hardware record"
{ date -u; uname -a; lscpu | head -25; free -g; df -h "$WORK"; bwrap --version; python3 --version; } | tee logs/00-hardware.txt
echo "== elan (Lean toolchain manager)"
if ! command -v elan >/dev/null 2>&1 && [ ! -x "$HOME/.elan/bin/elan" ]; then
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
fi
export PATH="$HOME/.elan/bin:$PATH"
echo "== repository at tag v1.0"
if [ ! -d aklt ]; then git clone https://github.com/pmaronow/aklt-lean aklt; fi
cd aklt && git fetch --tags && git checkout v1.0 && git rev-parse HEAD | tee ../logs/01-commit.txt
[ "$(cat ../logs/01-commit.txt)" = "375f0e0866644630e61dd77324c3b8a8d34e8ef7" ] || echo "WARNING: commit differs from the one we audited (375f0e0)"
cat lean-toolchain
echo "== release assets (about 7 GB) and checksums"
mkdir -p data/release data/h3
BASE=https://github.com/pmaronow/aklt-lean/releases/download/v1.0
( cd data/release
  [ -s SHA256SUMS ] || curl -fsSL -o SHA256SUMS "$BASE/SHA256SUMS"
  for f in $(awk '{print $2}' SHA256SUMS); do
    [ -s "$f" ] || curl -fSL --retry 5 --retry-delay 10 -o "$f" "$BASE/$f"
  done )
(cd data/release && sha256sum -c SHA256SUMS) | tee ../logs/02-sha256.txt
tar -xf data/release/h1-inputs.tar -C data
cp -n data/release/stationary_*_coarse.bin.gz data/release/windows_m10_min.txt data/h3/ 2>/dev/null || true
echo "== Mathlib cache and hand-written part (minutes)"
export LEAN_NUM_THREADS=12
lake exe cache get 2>&1 | tail -3
( /usr/bin/time -v lake build Handwritten Challenge Regression.Solution Regression.Audit AuditHandwritten ) 2>&1 | tee ../logs/03-handwritten-build.txt | tail -15
echo "== done. Next: see RUNBOOK.md, Level A (cold-verify, dry run first)."
