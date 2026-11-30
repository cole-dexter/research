#!/bin/bash
f=$1; pat=$2; for i in $(seq 1 280); do if grep -qE "$pat" $f 2>/dev/null; then break; fi; sleep 2; done; tail -60 $f
