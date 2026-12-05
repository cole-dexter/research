# A finite test for sumset growth with one interior point

Let $B$ and $S$ be nonempty subsets of the integer board $\{0,1,2,3\}^2$. The test takes every $B$ with exactly one of its own points strictly inside its planar convex hull and $t=|B|-1\ge4$. The other $t$ points lie on the hull boundary. The companion $S$ ranges over all nonempty subsets, including singletons and collinear sets. With $n=|S|$ and $g=|S+B|-n$, the test computes the integer slack

$$g^2-tg+2t-2tn.$$

Every slack in this finite test is nonnegative. A subsequent growth estimate proves the bound for arbitrary finite nonempty companions, using $n\le 1+g(g-t)/(2t)$. [All-cardinalities theorem](../../../notes/planar-triangulation/toric-all-cardinalities.md)

## Replay

From this directory, run the following commands with a C++20 compiler.

~~~sh
c++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -Werror onecenter.cpp -o /tmp/onecenter-check
/tmp/onecenter-check
~~~

The checked run produced the following counts.

~~~text
Representatives B: 2315
Pairs checked: 151713525
Equalities: 37169
Equalities with |S| > 1: 129
Least positive slack: 1
~~~

The pair count is $2{,}315(2^{16}-1)$. The equality counts use the same convention of counting every $S$ for each representative $B$. Each of the $2{,}315\cdot16$ pairs with singleton $S$ gives equality.

## Enumeration

A subset has a 16-bit mask with bit $x+4y$ for the point $(x,y)$. A selected point is interior exactly when, for every line from it to another selected point, the selected set meets both open half-planes. This follows because each hull boundary point belongs to a supporting edge through two selected points. The determinant test also excludes collinear $B$.

For each $B$, the program considers all eight symmetries of the square, translates each resulting set to minimum coordinates $(0,0)$, and takes the smallest resulting mask. Only this representative is tested. Applying a square symmetry to both sets permutes the available companions $S$. Translating $B$ independently translates its sumset and preserves all cardinalities.

The sumset lies in $\{0,\ldots,6\}^2$. Bit $x+8y$ encodes its points in a 64-bit word. For each $B$, the program precomputes all 16 translates $s+B$. It enumerates companion masks in increasing order, removes the least set bit $s$ and adds $s+B$ by taking the union with the sumset already computed for the smaller mask. A negative slack prints the two input masks and its exact value and ends the run with a failure code.
