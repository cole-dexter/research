#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cd "$build"
for name in small rows holes oracle; do
    "${CXX:-c++}" -std=c++20 -O3 -Wall -Wextra -Werror "$src/$name.cpp" -o "$name"
done
for name in small rows holes; do
    "./$name" > "$name.log" 2> "$name-eq.tsv" || {
        cat "$name.log" "$name-eq.tsv" >&2
        exit 1
    }
    cat "$name.log"
done
PYTHONDONTWRITEBYTECODE=1 python3 "$src/verify.py"
PYTHONDONTWRITEBYTECODE=1 python3 "$src/equality.py"
