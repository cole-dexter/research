# Kernel certificate for the S4 enumeration

Cole Dexter and GPT 6.2 Astra are co-authors and owners of the joint research.

The target statements are the exact cardinalities of the palindromic Hamiltonian words in the symmetric group on four letters and of their orbits under group automorphisms. The finite certificate represents a directed acyclic graph with 295,796 rows and 1,367,248 edges. It occupies 4,316,144 bytes after compression. [Mathematical derivation and the two independent original computations](../../../notes/palindromic-hamiltonian-s4.md)

A full Lean 4.33.1 replay completed on November 29, 2026. The final module proves the two unconditional cardinality equalities, with only `propext`, `Classical.choice` and `Quot.sound`. The source generator reproduces all 792 generated Lean modules from the compressed data. The SHA-256 of the final generated `PacketAll.lean` is `98304445e3568cacd7a7f94459e09cfe7fc12b894758e837e0d86fbba4b8c0d2`.

## Replaying the certificate

Use Lean 4.33.1 and a built Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474`. From the Mathlib checkout run the following command with the path to this directory's script. Supplying a writable output directory lets an interrupted replay resume. The script uses a separate build directory for each combination of source files and Lean version.

```sh
lake env bash /path/to/research/proofs/palindromic-hamiltonian/certificate/replay.sh /tmp/s4-replay
```

Python 3 reads the supplied certificate and generates Lean data modules and proof obligations. The executable proof calculation uses Lean's kernel through `decide +kernel`. Each group of 16 rows has its own proof. Interval joins cover the full index range. The final module `PacketAll.lean` prints the axiom dependencies of `PalindromeHamiltonian.Certificate.Data.s4_hamiltonian_decimal` and `PalindromeHamiltonian.Certificate.Data.s4_orbit_decimal`. A fresh replay takes substantially longer than the original C++ enumeration. Use `replay.sh --structure /tmp/s4-replay` to check the group and mask semantics, the four root decodes, and the theorem conditional on every row check. A later full replay in the same directory reuses these compiled modules.

## What the checker proves

A row holds a remaining length parameter, a 24-bit vertex set, an endpoint conjugacy class and a claimed count. An edge records the outer letter, the two permutations defining an affine relabeling, and a smaller child index. A row must include the identity and its nonidentity terminal. A leaf has exactly these two vertices and count one.

For an interior row, the checker enumerates every legal outer letter from its mask. Deleting the two endpoints leaves the interior vertex set. On each recorded edge the checker verifies that the map `z ↦ a * z * b` sends the two interior endpoints to the child's endpoints in one of the two orientations and sends the entire interior vertex set onto the child's vertex set. Left translation, simultaneous conjugation and reversal all preserve the word count. Each edge contributes one copy of its child's count, including multiple edges to the same row. Strong induction on the row index then proves correctness of every checked row. [Row checks](CertLocal.lean) · [Soundness theorem](CertSound.lean) · [Normalization proofs](NormalizeScalar.lean)

The fast mask checker splits a 24-bit mask into six four-bit pieces. Lean verifies the transformation for each piece and proves that the six images reproduce the pointwise membership checker. The finite product table, its link to permutations of four points, and the regrouping by terminal conjugacy class also have kernel proofs. [Mask equivalence](PalFastMasks.lean) · [Group table](PalGroupTable.lean) · [Class sum](PalClassSum.lean)

The four full-mask root values are 44,589,360, 18,574,068, 31,469,376 and 42,266,464, for a prescribed transposition, 3-cycle, double transposition and 4-cycle, respectively. Their conjugacy class sizes are 6, 8, 3 and 6. The last step uses the previously proved automorphism quotient formula. [Final arithmetic](FinalDecimal.lean)

## Regenerating the binary data

The archive contains a binary header followed by the rows and edges in little-endian order. Its SHA-256 digest is `196e73d3c95340b6f2aa8eae2f8c76fa859df9c612cc5dc2a1b8fcaad75f2abf`. The C++20 emitter regenerates the underlying bytes from permutation multiplication and the subset recurrence. From the repository root, run the following commands.

```sh
c++ -O3 -std=c++20 -Wall -Wextra -Werror -pedantic \
  computations/palindromic-hamiltonian/emit_certificate.cpp -o /tmp/s4-emit
/tmp/s4-emit /tmp/s4-dag.bin
xz -dc proofs/palindromic-hamiltonian/certificate/s4-dag.xz | cmp - /tmp/s4-dag.bin
```

The data format and the conversion to Lean literals are specified in the unpacker. [Certificate unpacker](unpack.py) · [C++ emitter](../../../computations/palindromic-hamiltonian/emit_certificate.cpp)
