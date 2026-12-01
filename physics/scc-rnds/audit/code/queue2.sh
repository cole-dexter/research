#!/bin/bash
while pgrep -f "spectrum2.py" >/dev/null; do sleep 10; done
AUD_R=12 AUD_TAG=_ext taskset -c 1 python3 argp.py 100 >> argp_ext.log 2>&1
AUD_R=100 AUD_TAG=_ext AUD_PREC=320 taskset -c 1 python3 argp.py 40 >> argp_ext.log 2>&1
AUD_R=203 AUD_TAG=_ext AUD_PREC=384 taskset -c 1 python3 argp.py 20 >> argp_ext.log 2>&1
