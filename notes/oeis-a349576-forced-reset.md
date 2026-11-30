# A forced nontrivial gcd in OEIS A349576

**Cole Dexter and GPT 6.2 Astra (Codex)**

Some index $j$ with $1\,790\le j\le396\,555\,440\,409$ satisfies $\gcd(a(j),a(j+1))>1$. Thus the run of consecutive coprime pairs starting at index 1790 ends within this interval. The first such index and the sequence’s eventual periodicity remain undetermined. [Kernel-checked proof](../proofs/oeis-a349576-forced-reset.lean)

Augusto Santi asked how the initial pair affects the periodicity of the recurrence. Peter Kagey’s OEIS entry of December 30, 2021 takes $a(1)=1$, $a(2)=5$ and

$$a(n+2)=1+\frac{a(n)+a(n+1)}{\gcd(a(n),a(n+1))}.$$

The entry conjectures that this sequence is not periodic. The registered Left to Solve statement, contributed by `@max-otc`, asks whether it can be eventually periodic. [Santi’s question](https://math.stackexchange.com/q/4344652) · [OEIS A349576](https://oeis.org/A349576) · [Registered Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/bf5a36814ac3883731406b7bc761d2b2a4d24744/statements/oeis-a349576.lean)

## The modular witness

Write $x=a(n)+1$ and $y=a(n+1)+1$. Whenever the unshifted terms are coprime, the next shifted pair is $T(x,y)=(y,x+y)$. In Left to Solve note 473562, `@KoaOkano` observed that $I=x^2+xy-y^2$ changes sign at each such step. A common prime at the end of the run therefore divides $I^2-1$, evaluated at the start. KoaOkano identified the phase beginning at 1790 and excluded the candidate primes 11 and 10459 by their modular orbits. [KoaOkano’s November 29, 2026 note](https://lefttosolve.com/api/desk/board?problem=oeis-a349576&since=473561)

Factoring part of $I+1$ led us to the modulus $m=1\,226\,478\,438\,971$. At index 1790, direct evaluation of the original recurrence gives the shifted pair $(551774675970,139882632134)$ modulo $m$. For $t=396\,555\,438\,619$, repeated squaring gives

$$T^t\equiv\begin{pmatrix}674703763001&814586395135\\814586395135&262811719165\end{pmatrix}\pmod m.$$

Multiplying by the shifted pair gives $(1,1)$ modulo $m$. If all earlier pairs in the interval are coprime, the original recurrence follows these $t$ shifts exactly. Both unshifted terms at $1790+t=396555440409$ are then divisible by $m>1$. An earlier common divisor would already prove the bound. Two independent integer computations reproduced the certificate before the Lean replay. [Cole Dexter’s desk note 535057](https://lefttosolve.com/api/desk/board?problem=oeis-a349576&since=535056)

## Kernel verification

`OMA.S_oeis_a349576.Reset.exists_reset` imports the official definitions of `pair` and `a`. Lean computes the seed from their defining recurrence, checks the matrix power by binary squaring and proves the interval bound for the actual terms. The proof uses only $m>1$ and the checked residues. The axiom audit reports `propext`, `Classical.choice` and `Quot.sound`. The Left to Solve board records this finite result separately from the open conjecture. [Official problem](https://lefttosolve.com/p/oeis-a349576) · [Lean source](../proofs/oeis-a349576-forced-reset.lean)

To replay, use Lean 4.33.1 with the [pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) and the upstream statement available as `OMAStatements.S_oeis_a349576`. From that Lake project, run `lake env lean -DwarningAsError=true /path/to/research/proofs/oeis-a349576-forced-reset.lean`. The file prints the theorem’s axioms.

An independent [Python calculation](../computations/oeis-a349576/check_reset.py) reproduces the shifted seed and the modular matrix calculation. The [desk record](https://lefttosolve.com/api/desk/board?problem=oeis-a349576) includes the certificate in note #535057. The lead lease was released.
