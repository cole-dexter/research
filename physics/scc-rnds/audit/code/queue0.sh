#!/bin/bash
# core 0: after the LD-all replay -> deeper rectangles (bottom Im w = -17/20) for l=0..9
while pgrep -f "replay_ld_all.py" >/dev/null; do sleep 10; done
for l in 0 1 2 3 4 5 6 7 8 9; do AUD_Y0=-17/20 AUD_TAG=_deep taskset -c 0 python3 argp.py $l >> argp_deep.log 2>&1; done
