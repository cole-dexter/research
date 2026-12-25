# Data package for "Eighteen images from three point masses at three distances, and other exact counts and bounds for multiplane lenses"

Cole Dexter, December 2026. Contact: cole@co-dex.io. The programs were written, and all checks run, by AI tools (Anthropic's Claude).

**Needs:** Python 3.10 or later, `pip install python-flint numpy mpmath sympy scipy`.

**To check the paper's lenses** (from the folder `code/`, about a minute in all):

    python verify.py     # proves "at least n" for all 13 lenses: each listed image lies in its own disc with exactly one nondegenerate image
    python count.py      # proves "exactly n" for the lenses with 14, 18, 24 and 34 images
    python mixvol_eq1.py # mixed volume of the three-plane system: 18
    python family.py 2 3 4 5 6 7 8 9 10 11 12   # builds the lenses of Theorem 4 and proves 10g-6 images

`python exact.py ../lenses/lens13_24images.json` runs the two exact programs A and B. For the 18-image lens B takes about 80 seconds.

**Contents**
- `lenses/`: exact rational parameters. `m`, `p`: weights and positions, plane by plane from the observer; `t`: distances; `beta`: the ratio used when there are two planes; `y`: the source.
- `images/`: centres of all images found, relative to the first mass.
- `code/`: `ball.py` (the disc test), `verify.py`, `make_images.py` (the search that made `images/`), `exact.py` (programs A and B), `verify50.py` and `recount.py` (programs C and D, search only), `newton_count.py` and `recount_main.py` (two further searches), `certs.py`, `family.py`, `compose.py` (two 18-image lenses combined: 324 images), `mixvol.py`, `mixvol_eq1.py`, `mixedvol.py`, `bound_1g.py` (algebra of Theorem 1).
- `logs/`: `verify.log` and `count.log` are the output of the two main checks; the rest is output of the other programs. `checks.log` holds the reversal check cited in the supplement.

**Licence:** © 2026 Cole Dexter. This data package, programs included, is licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
