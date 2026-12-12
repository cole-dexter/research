# A lightface Borel representative for almost equal sections

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this note and the accompanying Lean result.

[Vladimir Kanovei’s question on MathOverflow](https://mathoverflow.net/questions/280940) asks whether a nonempty lightface $\Delta^1_1$ planar set whose nonempty vertical sections agree modulo countable has a single lightface $\Delta^1_1$ representative for those sections.

**The answer is yes.** More generally, let $P$ be a nonempty lightface $\Delta^1_1$ subset of a Euclidean space and let $C\subseteq P\times\mathbb R$ be lightface $\Delta^1_1$. Write $C_p=\{y:(p,y)\in C\}$. If $C_p\mathbin{\triangle}C_q$ is countable for all $p,q\in P$, there is a lightface $\Delta^1_1$ set $X\subseteq\mathbb R$ such that
$$
C_p\mathbin{\triangle}X\subseteq\{y:y\text{ is hyperarithmetic in }p\}
\qquad(p\in P).
$$
The right side is countable for each $p$.

For the original problem take $P=B$, where $B$ is the given planar set, and $C_{(x,u)}=B_x$. Keeping a point $u$ in the section gives a Borel parameter space without any assumption on the complexity of the projection of $B$.

## Proof

Write $\operatorname{HYP}(p)$ for the reals hyperarithmetic in $p$. For $i=0,1$ define
$$
A_i=\{y:\exists p\in P\ [\,\mathbf1_{C_p}(y)=i\ \land\ y\notin\operatorname{HYP}(p)\,]\}.
$$
Both sets are lightface $\Sigma^1_1$ because the relation $y\in\operatorname{HYP}(p)$ is lightface $\Pi^1_1$. It suffices to show that $A_0$ and $A_1$ are disjoint. Effective separation then gives a lightface $\Delta^1_1$ set $X$ containing $A_1$ and disjoint from $A_0$, which has the stated property.

Suppose instead that the lightface analytic set
$$
T=\{(p_0,p_1,y):p_i\in P,\ \mathbf1_{C_{p_i}}(y)=i,\
                    y\notin\operatorname{HYP}(p_i)\text{ for }i=0,1\}
$$
is nonempty. On each space of real tuples use the Gandy–Harrington topology, whose basic open sets are the lightface analytic sets in the entire tuple. On $T\times P$ use the product of the two resulting topologies. This product is Baire, as verified below. Ordinary Borel sets remain Borel in the finer topology.

The ordinary Borel relation
$$
D=\{(p,q,y):p,q\in P,\ y\in C_p\mathbin{\triangle} C_q\}
$$
has countable sections in $y$. By the Lusin–Novikov theorem it is a countable union of graphs of partial Borel functions $f_j(p,q)$. These functions need no effectiveness assumption. For each $((p_0,p_1,y),q)\in T\times P$, the point $y$ lies in exactly one of $C_{p_0}$ and $C_{p_1}$. At least one of their membership decisions differs from that of $C_q$. Thus the countably many Borel conditions
$$
y=f_j(p_i,q)
$$
cover $T\times P$. At least one of these conditions is nonmeager and, by the Baire property, comeager on a nonempty basic rectangle $U\times V\subseteq T\times P$. Fix this $i,j$. In particular $U$ and $V$ are lightface analytic.

Write $p_i(t)$ and $y(t)$ for the indicated coordinates of a triple $t$. Consider the lightface analytic space
$$
W=\{(t,t')\in U^2:p_i(t)=p_i(t'),\ y(t)\ne y(t')\}.
$$
This space is nonempty. Indeed, fix $t\in U$ and put $p=p_i(t)$. The set of all last coordinates of triples in $U$ with $i$-th coordinate $p$ is $\Sigma^1_1(p)$ and contains $y(t)$. If that set were a singleton, its sole point would be hyperarithmetic in $p$, contrary to the definition of $T$. To see the singleton fact, membership and nonmembership of the point in any rational ball can both be tested by existentially quantifying over the singleton, uniformly in the ball.

Equip $W$ with the Gandy–Harrington topology in the **joint tuple** $(t,t')$. Both projections $W\to U$ are continuous and open. Indeed, preimages and images of lightface analytic basic open sets under these coordinate projections are lightface analytic. Consequently both projections $W\times V\to U\times V$ that retain $q$ are continuous and open. The inverse image of a comeager set under a continuous open map is comeager because the inverse image of every dense open set is dense open. This does not require surjectivity.

The two pullbacks of the chosen graph condition therefore hold simultaneously somewhere in the nonempty Baire space $W\times V$. At such a point
$$
y(t)=f_j(p_i(t),q)=f_j(p_i(t'),q)=y(t'),
$$
contradicting the definition of $W$. This proves disjointness and concludes the argument.

## Why the products are Baire

Take finitely many nonempty lightface analytic sets of real tuples, each with its own Gandy–Harrington topology. Start with a nonempty basic rectangle and a sequence of dense open sets. At each stage choose a nonempty basic subrectangle of the current rectangle inside the next dense open set. In each factor record the new basic set as the projection of an effectively closed set of pairs consisting of a tuple and a witness in Baire space $\mathbb N^{\mathbb N}$. Include the initial rectangle in these records as well.

At stage $n$ choose a point in each new factor and a witnessing sequence for each of its recorded requirements, respecting all witness prefixes already chosen. Around this point choose an ordinary rational open ball of diameter at most $2^{-n}$. Extend the witness prefixes to length at least $n$ using the chosen sequences. Retain just the points of the factor in this ball that admit witnesses extending all the corresponding prefixes. The refined factor is still nonempty and lightface analytic, since the finite lists of prefixes and rational balls have natural number codes. Use the refined rectangle for the next stage.

In each factor the chosen points converge by Euclidean completeness and the nested diameter bounds. For each recorded requirement, the successive witnessing sequences converge to the sequence determined by their nested prefixes. Closedness of the representing set places the limiting tuple in the recorded projection. The product point thus belongs to the initial rectangle and every dense open set. This proves the Baire assertion for both products used above.

## References

* Y. N. Moschovakis, [*Descriptive Set Theory*](https://www.math.ucla.edu/~ynm/lectures/dst2009/dst2009.pdf), second edition, 2009. See §3E and Exercise 3E.16 for lightface analytic sets and the singleton observation, Theorem 4D.2 and Exercise 4D.14 for the relative hyperarithmeticity relation, and 4B.11 for lightface separation. Theorem 7B.3 gives an effective version for disjoint projections of trees.
* A. S. Kechris, [*Classical Descriptive Set Theory*](https://doi.org/10.1007/978-1-4612-4190-4), Springer, 1995, Theorem 18.10 for the Lusin–Novikov theorem.

## Scope of the formalization

The [Lean proof](../proofs/common-sections.lean) verifies the category argument in an abstract form. For each coordinate $i$ take the space of pairs from the whole of $T$ with the same $p_i$ and distinct last coordinates. Both projections are open and continuous. The singleton argument above ensures that every nonempty open subset of $T$ contains both images of some pair. Lean proves that the graph tests are meager and that the countable cover forces $T$ to be empty. The construction of these spaces, the Baire and effective descriptive set theory inputs, and the separation step are justified in writing.
