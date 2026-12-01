# The exposed Werner state and finite determinantal moment extensions

Cole Dexter and GPT 6.2 Astra · Supporting note to the [four-copy Werner investigation](../four-copy-werner.md)

This is a certificate about a relaxation. It does not supply a rank-two pure vector violating the physical endpoint.

Let P be the qutrit Bell projector, H=I−(3/2)P, π=I₉/9 and η_F=FP+(1−F)(I−P)/8. Define Ωₙ(F) as the uniform average over the placement of one η_F among n−1 independent π factors. At F=2/3 we have the exposed-state candidate from the [full-cone exposing-state note](exposed-face.md). Its normalized expectation for H^⊗n is (1−3F/2)(5/6)^(n−1). Under local unitary twirling and site permutation its identity-count generating function is

  (1−F+Fx) [(8+x)/9]^(n−1).

For n=4 at F=2/3 this polynomial belongs to the relative interior of the simplex with four anchored rank-two profiles a_j=((1+2x)/3)((2+x)/3)^j, 0≤j≤3. Their barycentric coefficients are (8,12,6,1)/27, from the binomial expansion. These span the hyperplane q(−1/2)=0 after normalization. Every alleged off-face X₂ decomposition of Ω₄(F), F>2/3, must contain a genuine negative-expectation rank-at-most-two state: twirling cannot hide the sign. The endpoint would fail if and only if at least one such Ω₄(F) genuinely has Schmidt number at most two (by the prior full-cone interior argument).

## A finite-level obstruction

The unstrengthened X₂-tension hierarchy of Derksen, Johnston and Lovitz, [X-arability of mixed quantum states, Example 3.6](https://arxiv.org/abs/2409.18948), uses a positive semidefinite extension on V_t=span{ψ^⊗t: Schmidt rank(ψ)≤2}, with the tested state as its one-replica marginal. Membership of the support in V_t imposes all degree-t holomorphic determinantal equations. Optional positive partial transpose constraints on the extension are separate.

For an arbitrary qutrit pure vector x define v_x=vec(I−xx*)/√2, with unit norm and Schmidt rank two. Let W_t=∫ v_x^⊗t dx for Haar probability dx; the phase convention is fixed by the projection. If u=|⟨x,y⟩|² and s=(1+u)/2, the cross inner products are

  ⟨v_x,v_y⟩=s,       ⟨v_x,H v_y⟩=s−1.

The IID Haar variables give density 2(1−u) for u∈[0,1], or 8(1−s) for s∈[1/2,1]. Thus

  m_t = E s^t = [8−(t+3)2^(1−t)]/[(t+1)(t+2)].

The vector W_t belongs to V_t and has squared norm m_t>0. Its normalized one-replica marginal is isotropic by U⊗conj(U) covariance. Its H expectation is 1−m_(t−1)/m_t<0, hence its fidelity is

  F_t=(2/3) m_(t−1)/m_t = 2/3+4/(3t)+o(1/t).

In particular F_t>2/3 for every finite t. Tensor W_t with tth powers of any fixed product states at the remaining n−1 sites, maintaining membership in the global V_t by the integral construction. Choose those product states independently Haar-random on all remaining *physical local spaces*, using the same choices in all t replicas. Then average their rank-one projectors and uniformly permute the n sites. This gives a positive, trace-one extension supported on the global determinantal V_t, with exactly Ωₙ(F_t) as its one-replica marginal. Its H^⊗n expectation is (5/6)^(n−1)(1−m_(t−1)/m_t) ~ −2(5/6)^(n−1)/t. The finite check already works with just the two projections onto spans {0,1} and {1,2}, using their half-overlap to obtain one-copy H expectation −1/(2^t+1).

Thus the ordinary exterior-minor/bosonic spectral hierarchy cannot certify the zero endpoint in any finite degree. The failure already holds at n=1, for which H is known two-block positive. The marginal at n>1 is a finite extension candidate, not a certified state of Schmidt number two. No numerical endpoint minimizations went into the construction.

## Why nonvanishing scalar multipliers cannot repair a holomorphic Hermitian SOS

Suppose q(C)=⟨vec C,H^⊗n vec C⟩ has, on the complex variety rank C≤2, a certificate m(C,C)q(C)=Σ |f_j(C)|², where the f_j are holomorphic polynomials and m(Y,X) is a polarized Hermitian polynomial. At a fixed anchored zero C, every f_j(C) vanishes. The equality on the variety therefore implies m(Y,C)⟨Y,H^⊗n C⟩=0 for every rank-two Y. To see the separate polarization rigorously, pull back the given identity along C=ABᵀ, using arbitrary complex d×2 matrices A,B. An identity in complex variables and their conjugates on a full affine space is an identity upon replacing the conjugate variables with independent variables, and every rank-two matrix factors this way. If m(C,C)>0, continuity makes m(Y,C) nonzero near C. But there exist arbitrarily close anchored Y with nonzero cross pairing: use two near but distinct projections P_x and P_y at the central site and the same product vectors on the rest. Their cross pairing has one factor s−1<0 and strictly positive factors on the rest. This rules out such certificates even with arbitrary Hermitian-polynomial multipliers positive at the anchored zero. This conclusion concerns holomorphic-square representations. It gives no obstruction to real sum-of-squares methods with mixed variables or multipliers vanishing there.

## Two-anchor physical re-ensembling cannot produce a violating member

There is a separate obstruction to turning the coherent construction into a genuine rank-two ensemble. Take two distinct independent anchored matrices C,D, each rank two and zero on H^⊗n. Suppose they are coherently remixed into two distinct nontrivial combinations aC+bD and cC+dD, both rank at most two, using a nontrivial two-by-two unitary (or any invertible remix with four distinct projective coefficient ratios, including C,D). Every 3×3 minor on the pencil sC+tD is a homogeneous cubic with four projective roots, hence identically zero. Thus the entire pencil has rank at most two and D is tangent to the rank-two variety at C. The known anchors are stationary even without assuming the endpoint: H C, as a matrix, has both left and right local support orthogonal to the central plane of C, and so is orthogonal to the entire rank-two tangent space at C. To check this, on that site H(P_K)=−P_(K-perp); the other sites factor. It follows that the cross pairing ⟨D,H^⊗n C⟩=0, so every member of this pencil is a zero. Hence such a two-by-two physical ensemble change can never turn these anchors into a negative rank-two witness. The coherent replica extensions evade this obstruction precisely because their marginals need not have Schmidt number two.

More generally, for a spanning irreducible complex projective variety X and Hermitian T, the unstrengthened spectral hierarchy cannot attain its true minimum μ at a finite level unless every minimizing point x is an ordinary eigenvector of T at μ. Indeed at finite attainment the lifted compression of T−μI is positive and kills x^⊗t, so ⟨y,(T−μI)x⟩⟨y,x⟩^(t−1)=0 throughout X. Irreducibility and the nonzero overlap at y=x make the first factor vanish on all X. Since X spans, (T−μI)x=0. This necessary criterion includes every fixed number of copies at which the true Werner minimum is zero.

## Source scope and reproduction

The [Werner support notes, Section 7](https://github.com/anshM123/werner-npt-research/blob/cdbaf899902c0541e652c70451ea8f355e5208be/support-and-projector-notes/NOTES.md#L941-L986) describe the identity-count coordinates and the conditional facet. Derksen, Johnston and Lovitz define the extension in Theorem 3.2 and Example 3.6. Their Remark 3.3 proposes positive-partial-transpose constraints across replicas. The construction above establishes failure at finite degree for the unstrengthened extension.

The standard-library calculation compares the Haar integral with an independent exact binomial expansion for degrees 1 to 200 and verifies the four-site barycentric formula. The proofs cover every positive integer degree. From the repository root run

```sh
python3 checks/four-copy-werner/first-loss/check_determinantal_moments.py
```
