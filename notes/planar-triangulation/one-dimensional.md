# Growth by a four-point integer set

Cole Dexter and GPT 6.2 Astra

Let \(T\subset\mathbb Z\) have four points, difference gcd one, and diameter at least five. For any finite \(S\subset\mathbb Z\) one has
\[
 |S+T|\ge \begin{cases}
 6,& |S|=2,\\
 |S|+5,& |S|\ge3.
 \end{cases}
\]
Both bounds are sharp, including equality at every \(|S|\ge3\) for \(T=\{0,1,4,5\}\) and \(S=\{0,\dots,|S|-1\}\).

For an integer \(d>0\) write \(r(d)=|\{x\in T:x+d\notin T\}|\). This is the number of maximal step-\(d\) chains in \(T\), and \( |T+\{0,d\}|=4+r(d)\). If \(r(d)=1\), the four points form a step-\(d\) progression. Its difference gcd is \(d\), forcing \(d=1\) and diameter three. Thus \(r(d)\ge2\) for every \(d>0\), giving the pair bound.

Translate a three-element set to \(S=\{0,g,g+h\}\) with \(g,h>0\). Suppose \( |S+T|\le7\). To the two translates at \(0,g\), the translate at \(g+h\) adds a new largest element. To the two translates at \(g,g+h\), the first translate adds a new smallest element. Hence \(r(g),r(h)\le2\). Both equal two. In particular \(g,h\) each occur at least twice among the positive differences of \(T\).

If \(g=h\), \(T\) consists of two maximal step-\(g\) chains. In different residue classes modulo \(g\), each chain gains two fresh sites from the three translates. In the same residue class the difference gcd forces \(g=1\). In that case the two integer intervals making up \(T\) are separated by at least two missing integers since the diameter is at least five. Extending both intervals two places to the right again gives eight distinct positions.

Suppose \(g\ne h\). Write \(a,b,c>0\) for the consecutive gaps in \(T\). Its six positive differences, with multiplicities, are
\[
 a,\ b,\ c,\ a+b,\ b+c,\ a+b+c.
\]
If \(a,b,c\) are distinct and \(a\ne c\), only \(a+b=c\) or \(b+c=a\) can give a repetition, and these are mutually exclusive. If \(a=b\ne c\), a second repeated value requires \(c=2a\); the resulting normalized set has diameter four. The reflected case \(b=c\ne a\) has the same obstruction. Thus \(a=c\). Up to translation, \(T=\{0,a,p,a+p\}\) where \(p=a+b>a\). The progression \(p=2a\) is excluded. The only repeated difference values are \(a,p\), so \(\{g,h\}=\{a,p\}\). For \((g,h)=(a,p)\), the sumset contains the values \(ia+jp\) corresponding to
\[
 (0,0),(1,0),(0,1),(1,1),(2,0),(2,1),(1,2),(2,2).
\]
A coincidence would require \(p/a\) to be a quotient of two positive integers at most two. The only such quotient exceeding one is two. These are therefore eight distinct sites. The case \((g,h)=(p,a)\) follows by interchanging the two coefficient coordinates. This contradicts the assumed seven-point sumset in every case.

For a larger set \(S\), begin with its least three elements and append the rest in increasing order. Each append introduces at least the sum of its new maximum with \(\max T\). The triple bound therefore yields the stated result.

**Small-diameter exceptions.** With minimum translated to zero, the table lists every positive gap pair \((g,h)\) with \( |T+\{0,g,g+h\}|\le7\) when the diameter is below five. It follows from \(r(g),r(h)\le2\), and substitution of the indicated gaps. When the diameter is four and \(g=h\), the chain argument above still forces \(g=1\). In the diameter-three progression \(r(d)=\min(4,d)\).

| \(T\) | \((g,h)\) |
|---|---|
| \(\{0,1,2,3\}\) | \((1,1),(1,2),(2,1)\) |
| \(\{0,1,2,4\}\) | \((1,1),(1,2)\) |
| \(\{0,1,3,4\}\) | \((1,1)\) |
| \(\{0,2,3,4\}\) | \((1,1),(2,1)\) |

For pairs \(S\) the only normalized failure of the six-point bound is \(T=\{0,1,2,3\}\) and unit spacing in \(S\).
