#!/usr/bin/env bash
# Build papers/<slug>/<slug>.tex into papers/<slug>.pdf.  usage: papers/build.sh <slug>
set -euo pipefail
cd "$(dirname "$0")/$1"
latexmk -pdf -interaction=nonstopmode -halt-on-error "$1.tex" >/dev/null
cp "$1.pdf" "../$1.pdf"; latexmk -c >/dev/null 2>&1 || true; rm -f "$1.pdf"
echo "built papers/$1.pdf"
