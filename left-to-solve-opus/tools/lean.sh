#!/bin/bash
# usage: lean.sh <cmd...>   runs the command holding one of 3 Lean slots
for i in 1 2 3; do
  exec 9>/tmp/claude-0/leanslot$i
  if flock -n 9; then "$@"; exit $?; fi
done
exec 9>/tmp/claude-0/leanslot1; flock 9; "$@"
