#!/bin/bash
# core 0: rigorous zero counts on [-1/8, R+1/8] x [-1, 1/8] for l = 0..12 (Wt analytic for Im w > -1.7366)
for spec in "0 0" "1 0" "2 0" "3 0" "4 0" "5 0" "6 0" "7 0" "8 0" "9 0" "10 118" "11 129" "12 140"; do set -- $spec
  AUD_R=$2 AUD_Y0=-1 AUD_TAG=_m1 taskset -c 0 python3 argp.py $1 >> argp_m1.log 2>&1; done
