#!/usr/bin/env bash
# Build the joint and arXiv editions of one paper: papers/build.sh <slug>
set -euo pipefail
if [[ $# != 1 || ! $1 =~ ^[a-z0-9][a-z0-9-]*$ ]]; then
  echo "Usage: $0 <paper-slug>" >&2
  exit 2
fi
slug=$1
cd "$(dirname "$0")"
build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT
for edition in . arxiv; do
  source_file="$edition/$slug.tex"
  if [[ ! -f "$source_file" ]]; then
    echo "Missing manuscript $source_file" >&2
    exit 1
  fi
  out_dir="$build_dir/$edition"
  mkdir -p "$out_dir"
  latexmk -norc -pdf -interaction=nonstopmode -halt-on-error \
    -outdir="$out_dir" "$source_file"
done
for edition in . arxiv; do
  cp "$build_dir/$edition/$slug.pdf" "$edition/$slug.pdf"
done
