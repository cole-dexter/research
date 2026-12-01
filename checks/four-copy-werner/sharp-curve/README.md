# Four-qutrit certificate at $t=49/100$

Tejasvi Singh Tomar released the multipliers, exact verifier and reference log for this parameter in `release_k4.tar.gz`. The author’s certificate applies to every complex rank-at-most-two matrix on four qutrits. This directory checks the quantitative bound used in the sharp-curve argument. [Zenodo release](https://doi.org/10.5281/zenodo.23992387) · [Manuscript, Lemma 3.6 and §8](https://hexagonmath.org/pdf/2611.00464v1)

For a matrix of squared Frobenius norm $1/2$, the physical objective is at least $\nu-LK\sum_f\lVert R_f\rVert_1$. The archive gives the exact trace multiplier

$$
\nu=\frac{51316621966858282389173}{38685626227668133590597632}.
$$

Its reference run reports zero failures across 3,816 positive-semidefinite blocks and a residual cost of $3.904770\times10^{-9}$, displayed with seven significant digits. Rounding up to $3.904771\times10^{-9}$ and multiplying the physical lower bound by two gives

$$
0\le (1-2t)(1-t)^3-\min_{\operatorname{rank} C\le2,\;\lVert C\rVert_F=1}q_4(t,C)
< 2.064\times10^{-8}.
$$

The product family attains the upper comparison value $132651/50000000$. The certificate supplies the lower comparison value. The remaining interval between these two values has width below $2.064\times10^{-8}$.

## Check the archived input

Download [the four-copy qutrit archive](https://zenodo.org/records/23992387/files/release_k4.tar.gz?download=1). From this directory, run the following command before extracting or executing its contents. It verifies the SHA-256 of the archive and four named members, checks the published log, and computes the deficit bound as a rational number.

```sh
python3 -I anchor.py --archive /path/to/release_k4.tar.gz
```

The archive SHA-256 is `d29ce73b7250d8b542d65f4d8dac2c9ec5d1aa9cd22541e80957e8b9ef18d0d3`. The Zenodo record also lists its MD5 as `327d7c021b164ebbc8bfadb6cf3d513e`. The checker reads the archive without extracting or executing it.

## Reproduce the orbit residuals

Choose an empty working directory. Extract the four authenticated files and run the original verifier. Its dependencies include NumPy and python-flint 0.9.0. The command below uses four worker processes and one BLAS thread per process.

```sh
tar -xzf /path/to/release_k4.tar.gz \
  release_k4/certs/cert_k4_d3_t49_100.pkl.xz \
  release_k4/expected/verify_t49_100.log \
  release_k4/requirements.txt release_k4/verify_cert5.py
python3 -m venv env
env/bin/python -m pip install -r release_k4/requirements.txt
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 env/bin/python -I \
  release_k4/verify_cert5.py release_k4/certs/cert_k4_d3_t49_100.pkl.xz \
  --procs 4 --dump residuals.pkl > replay.log
tail -n 1 replay.log
```

The final line must contain `SLACK_CERTIFICATE_PASS`. Then use the fresh dump with this directory’s standard-library checker.

```sh
python3 -I /path/to/sharp-curve/anchor.py --residuals residuals.pkl
```

The checker sums the exact absolute orbit residuals independently for the moment families 13, 22 and 31. Their respective orbit counts are 6,892, 14,837 and 6,892. It multiplies their sum by $LK=162^4(131/1440)^4(31/180)$, converts to the unit-norm objective and tests the numerical inequality above with rational arithmetic.

## Independent replay on 1 December 2026

The original verifier returned `SLACK_CERTIFICATE_PASS` after 1,760 seconds with Python 3.12.14, NumPy 2.3.5 and python-flint 0.9.0. It checked 3,816 positive-semidefinite blocks, reconstructed the multiplier contribution using 13 primes, and evaluated the objective, trace and five equality groups. The fresh dump contained 28,621 signed rational orbit residuals. Its SHA-256 was `910d9008592694a573a2105e92a5f655fd013805aba2bf225db7eafc94cd58a7`.

The separate sum in `anchor.py` produced the following exact cost, shown with its numerator and denominator on separate lines.

```text
767435778934860367052186058709117776183373008428863445410215749681278208147
196538011203528164103122539984373107610814782840320773387245318716784640000000000000
```

This ratio is about $3.904770248947567\times10^{-9}$. It gives a unit-norm lower bound greater than $0.00265299936500312$ and a deficit less than $2.063499687353\times10^{-8}$. The checker compares the exact cost against the stored rational value before reporting the deficit.
