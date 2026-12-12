# When do dense fitted sublocales satisfy condition (I)?

Cole Dexter (@cole-dexter) and GPT-6 via Codex are co-authors and owners of this note.

[Nik Bren, MathOverflow 485705](https://mathoverflow.net/questions/485705) asks how to recognize filter-generated sublocales and whether their nuclei satisfy an additional witness condition. **The answer to the latter question is no, even on the unit interval, even for a dense sublocale, and even when the prenucleus is already idempotent.**

More generally, let $X$ be compact Hausdorff. Every dense filter-generated nucleus on the frame of opens of $X$ satisfies condition (I) **if and only if** $X$ has finitely many nonisolated points. In that case each such nucleus admits one witness that works for all opens simultaneously.

The [Lean proof](../proofs/mo-485705.lean) includes the frame characterization, the classification for compact Hausdorff spaces, and the existence of an interval counterexample. The concrete sequence below illustrates the construction. Lean chooses a discrete set using a general embedding theorem.

## The difference between a join and an attained value

Write $c\Rightarrow a$ for Heyting implication. For a filter $F$ on a frame $L$, put
$$
p_F(a)=\bigvee\{b:\exists c\in F,\ b\wedge c\le a\}.
$$
The filter-generated nucleus $j_F$ has the same fixed elements as $p_F$. A nucleus $j$ is dense if $j(0)=0$. Set $F_j=\{c:j(c)=1\}$. Condition (I) is
$$
\forall a\in L\quad\exists c\in F_j\quad j(a)\wedge c\le a .
$$

The known characterization, discussed by [Mamuka Jibladze](https://mathoverflow.net/questions/485705#comment1266054_485705) and in his [related answer](https://mathoverflow.net/a/176582), says the sublocales arising from filters are precisely the **fitted sublocales**, intersections of open sublocales. In nuclei this says
$$
j=\bigvee_{c\in F_j}(c\Rightarrow -).
$$
Indeed $p_F$ fixes $a$ exactly when each $c\Rightarrow -$ for $c\in F$ fixes it. The fixed sets of nuclei are closed under arbitrary meets and implication by arbitrary elements, hence so is their intersection. This intersection gives the fixed set of their join. Taking $a=0$ shows $j_F$ is dense exactly when every member of $F$ is dense.

To see why one may use $F_j$, first observe that $F\subseteq F_{j_F}$ by testing $p_F$ at $j_F(c)$ for $c\in F$. Also, if $j(c)=1$, applying $j$ to $(c\Rightarrow a)\wedge c\le a$ gives $c\Rightarrow a\le j(a)$. Thus the extra terms in the canonical join do not enlarge it. Conversely $F_j$ is itself a filter.

The same inequality shows condition (I) is equivalent to the stronger requirement
$$
\forall a\in L\quad\exists c\in F_j\quad j(a)=c\Rightarrow a .
$$
It implies fittedness. The obstruction is that the required value need not be attained by any individual term.

## An example on the interval

Take $X=[0,1]$ and $Y=\{1/n:n\ge1\}$. Let $F$ consist of the open sets containing $X\setminus Y$. Equivalently these opens omit only a finite subset of $Y$, since a closed subset of $X$ contained in $Y$ is compact and discrete. For every open $a$,
$$
j(a)=p_F(a)=\operatorname{int}(a\cup Y).
$$
Every eligible $b$ in the join lies inside $a\cup Y$. Conversely each point of $a$ qualifies using $c=X$. Each remaining point $y$ of the interior has an open neighborhood there meeting $Y$ only at $y$, so take $c=X\setminus\{y\}$. The formula preserves binary meets and is inflationary and idempotent, since $j(a)\cup Y=a\cup Y$. It gives $j(\varnothing)=\varnothing$ and $F_j=F$.

For $a=X\setminus(Y\cup\{0\})$, one has $j(a)=X\setminus\{0\}$. Each $c\in F_j$ contains $0$, hence meets $Y$. At any such point $j(a)\cap c$ extends outside $a$. This refutes (I).

## Proof of the classification

Let $D$ consist of the nonisolated points of $X$.

If $D$ is finite, every member of a filter generating a dense nucleus contains every isolated point. Its complement is a subset of $D$, so there are only finitely many members. Their meet $c$ belongs to the filter and is least in it. Then $p_F(a)=c\Rightarrow a$ is already a nucleus, and $c$ works simultaneously for all $a$. This direction needs no separation or compactness hypothesis.

If $D$ is infinite, the Hausdorff space $D$ contains a countably infinite discrete subspace $Y$. For example, use Mathlib’s `exists_topology_isEmbedding_nat`, which selects points in disjoint open sets. By compactness $Y$ has an accumulation point $x$, necessarily outside $Y$. Again use the filter of opens containing $X\setminus Y$. The proof of the formula for $j$ above applies unchanged. The interior of $Y$ is empty, because any point in the interior would be isolated in $X$ by relative discreteness. Thus $j$ is dense.

Take $a=\operatorname{int}(X\setminus(Y\cup\{x\}))$. Every $y\in Y$ has an open neighborhood $U$ avoiding $x$ with $U\cap Y=\{y\}$. Then $U\setminus\{y\}$ is open and lies in $a$, giving $y\in j(a)$. Every $c\in F_j$ contains $x$ and therefore meets $Y$. Consequently $j(a)\cap c$ cannot lie in $a$. This completes the proof without any sequential compactness assumption.
