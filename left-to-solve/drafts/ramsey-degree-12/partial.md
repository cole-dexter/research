## Necessary conditions in a fixed Ramsey gluing case

The [degree-12 step](https://lefttosolve.com/p/RamseyNumbers.ramsey_number_four_five.R1.H3.R1.H3.R1.H2) fixes the 12-vertex graph $T$ given by the triangular bit mask $0x18c64803c00a544a0$. The other 12 vertices, $U$, contain no independent four-set. A hypothetical gluing has no clique of four or independent five-set. For $y$ in $U$, let $M_y$ be its neighbors in $T$, let $e_y$ count edges of $T$ inside $M_y$, and let $t_y$ count independent triples of $T$ disjoint from $M_y$.

The following three necessary conditions hold.

* At least 48 distinct independent triples of $T$ miss some $M_y$.
* There are at most 80 edges from $T$ to $U$.
* At least 51 triangles have two vertices in $T$ and one in $U$.

Every $M_y$ meets every independent four-set in $T$. Enumerating all 4096 subsets leaves 1926 masks. A fixed edge of $T$ lies in at most three masks because the common neighbors in $U$ are independent. Each of the 68 independent triples of $T$ has exactly two common nonneighbors in $T$. Since all common nonneighbors of a triple must form a clique, at most one mask misses that triple. Finally, for a nonedge $b$ of $T$, the common nonneighbors have no independent triple or four-clique, so there are at most eight by $R(3,4)=9$. If $r_b$ of these occur in $T$, at most $8-r_b$ masks miss $b$.

The accompanying Python script checks the following finite inequalities with integer arithmetic. Its keys encode subsets by summing $2^i$ over member vertices $i$.

* Edge weights $w$ sum to 40. For each mask the missed triple count plus the weight of contained edges is at least 14. Summing gives $\sum_y t_y\ge 12\cdot14-3\cdot40=48$.
* Edge weights $w_2$ sum to 36. Twice the number of absent vertices, plus the weight of contained edges and the missed count among four specified triples, is at least 20. Hence $2\sum_y(12-|M_y|)\ge 240-108-4=128$.
* Using the nonnegative integer weights $w_E,w_B,w_T$ in the script, $53e_y$ plus the weight of contained edges and missed nonedges and triples is at least 350. Subtracting the upper bounds above gives $53\sum_y e_y\ge2676>53\cdot50$.

These bounds may prune a search. They leave the nonexistence of the gluing unresolved and have no Lean verification.
