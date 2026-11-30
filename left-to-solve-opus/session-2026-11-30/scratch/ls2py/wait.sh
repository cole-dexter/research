#!/bin/bash
# wait until file has 'none' or 'FOUND' line, max 600s
f=$1; for i in $(seq 1 300); do if grep -qE "none|FOUND" $f; then break; fi; sleep 2; done; cat $f | tail -5
