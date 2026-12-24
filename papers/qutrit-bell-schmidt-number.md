# The Schmidt-number-three boundary for Bell-diagonal qutrit pairs

[alphaXiv v1](https://www.alphaxiv.org/abs/2612.bell-diagonal-qutrit-schmidt-numberv1) · [DOI 10.5281/zenodo.25615383](https://doi.org/10.5281/zenodo.25615383)

Cole Dexter and GPT 6.2 Astra

[Joint PDF](qutrit-bell-schmidt-number.pdf) · [Joint LaTeX](qutrit-bell-schmidt-number.tex) · [arXiv-format PDF](arxiv/qutrit-bell-schmidt-number.pdf) · [arXiv-format LaTeX](arxiv/qutrit-bell-schmidt-number.tex)

How much entanglement is forced by the probabilities of the nine standard Bell outcomes for a pair of three-level systems? The Schmidt number is the smallest number of Schmidt coefficients per pure state needed in any ensemble describing a mixed state. Schmidt number three means every ensemble needs at least one genuinely three-dimensional entangled state.

## The test

Place the nine probabilities on the usual three-by-three Weyl grid, with both coordinates taken modulo three. Pick a most probable cell $m$. The four lines through it pair up the other eight cells. For each pair take the square root of the product of its two probabilities and add those four numbers. A Bell-diagonal state has Schmidt number three exactly when

$$
p_m > \frac12 + \sum_{\{u,-u\}}\sqrt{p_{m+u}p_{m-u}} .
$$

At equality the state admits an ensemble with Schmidt ranks at most two. For a state that may have off-diagonal Bell coherences, violation still certifies Schmidt number three. If the inequality holds in the opposite direction, a Bell-diagonal state with the same nine probabilities supplies a compatible lower-rank explanation. These conclusions establish exactly what those measurement probabilities can certify.

For example, give the most probable outcome weight 60% and two other outcomes 20% each. Put the two smaller outcomes on opposite sides of the maximum on one line and the Schmidt number is two. Put them on two different lines through the maximum and it is three. The density matrices have the same nine eigenvalues and the same maximum Bell fidelity.

## A region left open in 2022

Seelbach Benkner, Siewert, Gühne and Sentís identified a family of two-qutrit states for which they could draw a candidate boundary. Their Figure 4 left the entanglement dimension undetermined in the adjoining yellow region. In their coordinates the sharp threshold is $z=(1+\sqrt{1-r^2})/(2+\sqrt{1-r^2})$. The 2022 paper constructed Schmidt-rank-two ensembles on the lower side. Our criterion proves that every point strictly above the curve requires Schmidt number three. [Original paper, Figure 4 and Appendix A4](https://doi.org/10.1103/PhysRevA.106.022415)

![Entanglement dimension on the 2022 qutrit facet. The threshold rises from one half at either edge to two thirds at the center. States above it require Schmidt number three.](figures/qutrit-schmidt-boundary.png)

Here $z$ is the population of the reference Bell state. The imbalance $r$ splits the remaining probability between two sets of three equally populated Bell states. The upper boundary itself has Schmidt number two. The lower curve is the separability boundary proved in the 2022 paper. [Figure source](../checks/qutrit-bell-schmidt-number/plot_boundary.py)

## Source and prior work

In a November 9, 2026 addition to their research notes, Ansh Mishra and Aryan Senthilkumar asked whether the twelve affine-line tests suffice for two-block positivity of *every* Hermitian operator diagonal in the Weyl–Bell basis. They presented numerical evidence for a pair of qutrits and an exact counterexample in the larger setting with two qutrits per party. Our analytic proof answers their question for one qutrit per party. Convex duality gives the probability test, and an explicit ensemble construction gives its converse. [Original question, §7](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/support-and-projector-notes/NOTES.md#L912-L937)

Bae and coauthors had already obtained the reflected-pair expression in a lower bound on concurrence. Here it has a sharp threshold for entanglement dimensionality. Terhal and Horodecki treated the isotropic family. Ringbauer and coauthors’ comparison-matrix criterion gives a prior route on states supported on one line. Cho, Kye and Lee proved two-positivity criteria for the generalized Choi maps. The paper gives the precise comparison with these results. [Bae et al.](https://doi.org/10.1103/PhysRevA.80.022317) · [Terhal and Horodecki](https://doi.org/10.1103/PhysRevA.61.040301) · [Ringbauer et al.](https://doi.org/10.1103/PhysRevX.8.041007) · [Cho, Kye and Lee](https://doi.org/10.1016/0024-3795(92)90260-H)

## Reproduction and scope

The two editions contain the full written proofs of the line criterion and the state criterion. The finite checks below exercise the geometry of the twelve lines, singular matrices, example decompositions, and explicit separating witnesses, including the two states described above. From the repository root run

```sh
python3 checks/qutrit-bell-schmidt-number/check.py
papers/build.sh qutrit-bell-schmidt-number
```

[Exact arithmetic checks](../checks/qutrit-bell-schmidt-number/check.py) · [Lean declarations and replay](../proofs/qutrit-bell-schmidt-number/README.md)

The investigation began with the question of distilling a qutrit Werner state from four copies. The Bell-state test solves the independently posed line question and applies to encodings of one logical qutrit. The unrestricted four-copy endpoint remains open. [Four-copy investigation](../notes/four-copy-werner.md)
