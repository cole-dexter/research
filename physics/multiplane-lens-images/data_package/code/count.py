"""Exact count by program A (all complex solutions accounted for).   usage: python count.py [NAME ...]"""
import sys, json, os
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
import exact as E
for n in sys.argv[1:] or ['lens12_14images', 'lens21_14images', 'lens111_18images', 'lens111_18a', 'lens13_24images', 'lens14_34images']:
    r = E.count_exact(E.parse(json.load(open(here + '/../lenses/%s.json' % n)))); s = [i[1] for i in r['images']]
    print('%-18s exactly %d images (+%d, -%d), undecided %d' % (n, r['n'], s.count(1), s.count(-1), len(r['undecided'])), flush=True)
