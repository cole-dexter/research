"""Audit Tomar's t=49/100 anchor for the unit-Frobenius four-qutrit objective."""

import argparse
from fractions import Fraction
import hashlib
from pathlib import Path
import pickle
import tarfile


ARCHIVE_SHA256 = "d29ce73b7250d8b542d65f4d8dac2c9ec5d1aa9cd22541e80957e8b9ef18d0d3"
MEMBERS = {
    "certs/cert_k4_d3_t49_100.pkl.xz": "5e3d3b1c4434bd00b2b814f4c1be6086af78b48a93f0f202532db1c02554929d",
    "expected/verify_t49_100.log": "2c156013f5e3e0f3b5a03fdee6c6ad80807218166f5fbb2b3b7f0e1a95176dca",
    "verify_cert5.py": "a907b423135c501182a1d91e6f02174d0389a22213205b1318eecf225b17acb2",
    "requirements.txt": "624a45c3b9b124402e6fa1aaef978bd673fa7b6b57bfc79f0e393564d2354d98",
}
ORBIT_COUNTS = {"13": 6892, "22": 14837, "31": 6892}
TRACE_SLACK = Fraction(51316621966858282389173, 38685626227668133590597632)
REPLAY_COST = Fraction(
    767435778934860367052186058709117776183373008428863445410215749681278208147,
    196538011203528164103122539984373107610814782840320773387245318716784640000000000000,
)
PRINTED_COST_BOUND = Fraction("3.904771e-9")
DEFICIT_BOUND = Fraction("2.064e-8")


def sha256(stream):
    digest = hashlib.sha256()
    for chunk in iter(lambda: stream.read(1024 * 1024), b""):
        digest.update(chunk)
    return digest.hexdigest()


def report(cost):
    t = Fraction(49, 100)
    product_value = (1 - 2*t) * (1 - t)**3
    unit_lower_bound = 2 * (TRACE_SLACK - cost)
    deficit = product_value - unit_lower_bound
    if not 0 < unit_lower_bound <= product_value or deficit >= DEFICIT_BOUND:
        raise ValueError("The computed lower bound fails the stated deficit test")
    print(f"Unit-norm lower bound = {unit_lower_bound}")
    print(f"Deficit upper bound = {deficit} ({float(deficit):.13g})")


def verify_archive(path):
    with path.open("rb") as stream:
        if sha256(stream) != ARCHIVE_SHA256:
            raise ValueError("Archive SHA-256 differs from the verified release")
    with tarfile.open(path, "r:gz") as archive:
        for name, digest in MEMBERS.items():
            entry = archive.getmember("release_k4/" + name)
            if not entry.isfile():
                raise ValueError(f"Expected a regular file for {name}")
            with archive.extractfile(entry) as stream:
                if sha256(stream) != digest:
                    raise ValueError(f"SHA-256 mismatch for {name}")
        with archive.extractfile("release_k4/expected/verify_t49_100.log") as stream:
            log = stream.read().decode("ascii")
    required = (
        f"t=49/100 nu={TRACE_SLACK}",
        "PSD check: 0 failures over 3816 blocks",
        "L K sum = 3.904770e-09",
        "SLACK_CERTIFICATE_PASS",
    )
    if not all(line in log for line in required):
        raise ValueError("Unexpected reference log")
    print("Archive and four individual SHA-256 hashes match.")
    print("Using conservative residual-cost bound from the archived log.")
    report(PRINTED_COST_BOUND)


class ResidualUnpickler(pickle.Unpickler):
    """The verifier's --dump output contains only dictionaries, lists and fractions."""

    def find_class(self, module, name):
        if (module, name) == ("fractions", "Fraction"):
            return Fraction
        raise pickle.UnpicklingError(f"Unexpected global in residual dump: {module}.{name}")


def verify_residuals(path):
    with path.open("rb") as stream:
        data = ResidualUnpickler(stream).load()
        if stream.read(1):
            raise ValueError("Unexpected trailing data")
    if not isinstance(data, dict) or set(data) != set(ORBIT_COUNTS):
        raise ValueError("Unexpected moment families")
    total = Fraction(0)
    for family, count in ORBIT_COUNTS.items():
        entries = data[family]
        if not isinstance(entries, list) or len(entries) != count:
            raise ValueError(f"Unexpected orbit count for family {family}")
        if not all(type(entry) in (Fraction, int) for entry in entries):
            raise ValueError(f"Non-rational residual in family {family}")
        subtotal = sum(map(abs, entries), Fraction(0))
        print(f"Family {family}, {count} orbits, exact residual norm = {subtotal}")
        total += subtotal
    gram_bound = Fraction(131, 1440)**4 * Fraction(31, 180)
    moment_trace = (2 * 3**4)**4
    cost = moment_trace * gram_bound * total
    if cost != REPLAY_COST or not 0 < cost < PRINTED_COST_BOUND:
        raise ValueError("Exact residual cost differs from the independent replay")
    print(f"Exact residual cost = {cost}")
    report(cost)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--archive", type=Path, help="original release_k4.tar.gz")
    modes.add_argument("--residuals", type=Path, help="fresh output of the verified author program with --dump")
    args = parser.parse_args()
    if args.archive:
        verify_archive(args.archive)
    else:
        verify_residuals(args.residuals)


if __name__ == "__main__":
    main()
