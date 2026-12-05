"""Exact linear-real decision query for Gemini's one-sided envelope inequality.

Run with two positive row increments to solve using libz3. Add --emit to
write SMT-LIB instead. A result of unsat excludes every strict failure at
these two sizes, including cases with equal endpoint sums.
"""
import argparse
from collections import Counter
from ctypes import CDLL, c_char_p, c_void_p
from ctypes.util import find_library


def combine(operation, operands, identity):
    operands = list(operands)
    if not operands:
        return identity
    if len(operands) == 1:
        return operands[0]
    return f"({operation} {' '.join(operands)})"


def path_counts(r, s):
    counts = Counter()
    for a in range(s):
        for b in range(r):
            for tie in (0, 1):
                horizontal = [(i*s+a, tie, 1, 0) for i in range(r)]
                vertical = [(j*r+b, 1-tie, 0, 1) for j in range(s)]
                i = j = 0
                for _, _, di, dj in sorted(horizontal + vertical):
                    i += di
                    j += dj
                    counts[i, j] += 1
    return counts


def generate(r, s):
    lines = ["(set-logic QF_LRA)"]
    terms = []

    def define(name, sort, expression):
        lines.append(f"(define-fun {name} () {sort} {expression})")
        return name

    def charge(weight, flag):
        coefficient = str(weight) if weight >= 0 else f"(- {-weight})"
        terms.append(f"(* {coefficient} (ite {flag} 1.0 0.0))")

    for family, n in (("a", r), ("b", s)):
        for i in range(n+1):
            lines.append(f"(declare-const {family}{i} Real)")
    lines.extend(["(assert (= a0 0))", f"(assert (= a{r} 0))", "(assert (= b0 0))"])

    # An input site is missed exactly when a chord passes strictly below it.
    for family, n, weight in (("a", r, 2*s*(r+s)), ("b", s, 2*r*(r+s))):
        for i in range(1, n):
            chords = (
                f"(> (* {h-l} {family}{i}) (+ (* {h-i} {family}{l}) (* {i-l} {family}{h})))"
                for l in range(i) for h in range(i+1, n+1)
            )
            charge(-weight, define(f"miss{family}{i}", "Bool", combine("or", chords, "false")))

    # The two indices contribute a contact sum iff they share a supporting slope.
    for i in range(r+1):
        for j in range(s+1):
            lower, upper = [], []
            for family, u, n in (("a", i, r), ("b", j, s)):
                lower.extend((f"(- {family}{u} {family}{v})", u-v) for v in range(u))
                upper.extend((f"(- {family}{v} {family}{u})", v-u) for v in range(u+1, n+1))
            comparisons = (
                f"(<= (* {bden} {an}) (* {aden} {bn}))"
                for an, aden in lower for bn, bden in upper
            )
            define(f"contact{i}_{j}", "Bool", combine("and", comparisons, "true"))
            define(f"t{i}_{j}", "Real", f"(+ a{i} b{j})")

    paths = path_counts(r, s)
    for k in range(1, r+s):
        pairs = [(i, k-i) for i in range(max(0, k-s), min(r, k)+1)]
        contact = combine("or", (f"contact{i}_{j}" for i, j in pairs), "false")
        charge(2*r*s, f"(not {contact})")
        # Only the first occurrence of each smaller *value* counts toward rank.
        for q, (u, v) in enumerate(pairs):
            t = f"t{u}_{v}"
            unique = (f"(distinct {t} t{i}_{j})" for i, j in pairs[:q])
            first = define(f"first{u}_{v}", "Bool", combine("and", unique, "true"))
            for i, j in pairs:
                if paths[i, j] and (i, j) != (u, v):
                    charge(2*paths[i, j], f"(and {first} (< {t} t{i}_{j}))")
    define("scaledPhi", "Real", combine("+", terms, "0.0"))
    lines.extend(["(assert (< scaledPhi 0))", "(check-sat)"])
    return "\n".join(lines)


def solve(query):
    name = find_library("z3")
    if not name:
        raise SystemExit("Install libz3 or use --emit with an SMT-LIB solver.")
    lib = CDLL(name)
    for function, arguments, result in (
        ("Z3_mk_config", [], c_void_p), ("Z3_mk_context", [c_void_p], c_void_p),
        ("Z3_eval_smtlib2_string", [c_void_p, c_char_p], c_char_p),
        ("Z3_del_context", [c_void_p], None), ("Z3_del_config", [c_void_p], None),
    ):
        f = getattr(lib, function)
        f.argtypes, f.restype = arguments, result
    config = lib.Z3_mk_config()
    context = lib.Z3_mk_context(config)
    try:
        result = lib.Z3_eval_smtlib2_string(context, query.encode()).decode().strip()
        if result == "sat":
            model = lib.Z3_eval_smtlib2_string(context, b"(get-model)").decode().strip()
            return result + "\n" + model
        return result
    finally:
        lib.Z3_del_context(context)
        lib.Z3_del_config(config)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("r", type=int)
    parser.add_argument("s", type=int)
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    if min(args.r, args.s) < 1:
        parser.error("Both row increments must be positive.")
    query = generate(args.r, args.s)
    print(query if args.emit else solve(query))
