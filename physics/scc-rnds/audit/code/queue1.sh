#!/bin/bash
# core 1: after main argp run -> spectrum2 (l=0..12), then rigorous counts for l=10,11,12 on compact rectangles
while pgrep -f "argp.py [0-9]" >/dev/null; do sleep 10; done
taskset -c 1 python3 spectrum2.py > spectrum2.log 2>&1
for spec in "10 118" "11 129" "12 140"; do set -- $spec; AUD_R=$2 AUD_TAG=_ext taskset -c 1 python3 argp.py $1 >> argp_ext.log 2>&1; done
