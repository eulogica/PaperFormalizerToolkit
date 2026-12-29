---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-cpd-compact-duals)=
# Duals of compact groups and Schur's lemma

What do the irreducible unitary representations of a compact group look like, and how do they sit together in the unitary dual? For the circle group $\mathbb{T}$ they are the characters $z\mapsto z^n$, $n\in\mathbb{Z}$: all have dimension one, and the dual is the discrete space $\mathbb{Z}$. For a general compact group the representations need not be one-dimensional, but they are finite dimensional and the dual is still discrete (Theorem 5.2 and Proposition 7.4 of {cite}`Folland1995`).

Both facts have short proofs with one tool, the average of an operator of rank one over the group. The average commutes with the representations, so Schur's lemma turns it into a scalar, and the scalar is computed on a vector. The proofs do not use the Peter–Weyl theorem or the decomposition of representations into irreducible ones, and they apply to all compact Hausdorff groups. The first section proves Schur's lemma for irreducible unitary representations of arbitrary dimension. The formalisation of the ranks of Moore groups {cite}`CodenottiLupiniMilizia2026` uses both sections: compact groups are its first examples, and Schur's lemma enters the finite-index theorem of [](#sec-mfi-moore-finite-index).

Unitary representations are strongly continuous and act on nonzero Hilbert spaces when they are irreducible, as in {prf:ref}`def-fmr-unitary-dual`; inner products are linear in the first variable.

This entry contains:

- [](#sec-cpd-schur): Schur's lemma ({prf:ref}`thm-cpd-schur`), intertwining operators between irreducible representations, and irreducible representations of Abelian groups ({prf:ref}`cor-cpd-abelian`);

- [](#sec-cpd-compact): averages of operators of rank one, the finite dimension of irreducible representations of compact groups ({prf:ref}`thm-cpd-finite-dimensional`), and the discreteness of the dual ({prf:ref}`thm-cpd-discrete`).

(sec-cpd-schur)=
## Schur's lemma

On a finite-dimensional space an operator commuting with an irreducible representation has an eigenspace, which is invariant and hence everything. On an infinite-dimensional Hilbert space a self-adjoint operator may have no eigenvectors, and the functional calculus supplies invariant subspaces instead.

:::{prf:theorem} Schur's lemma
:label: thm-cpd-schur

Let $\mathcal{R}$ be a set of bounded operators on a nonzero Hilbert space $H$ that is closed under adjoints and has no closed invariant subspace other than $0$ and $H$. Then every bounded operator on $H$ that commutes with $\mathcal{R}$ is a scalar multiple of the identity. In particular, a bounded operator commuting with an irreducible unitary representation of a group is a scalar.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_eq_smul_one_of_isSelfAdjoint`](https://github.com/eulogica/PaperFormalizerToolkit/blob/fdb6f38a49b764ef5e150450295fe4858770b9ba/Papers/PedersenFellMooreRanks/Helpers/SchurLemma.lean#L28-L94); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_eq_smul_one_of_commute`](https://github.com/eulogica/PaperFormalizerToolkit/blob/fdb6f38a49b764ef5e150450295fe4858770b9ba/Papers/PedersenFellMooreRanks/Helpers/SchurLemma.lean#L99-L120); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.StronglyContinuousUnitaryRepresentation.IsIrreducible.exists_eq_smul_one`](https://github.com/eulogica/PaperFormalizerToolkit/blob/fdb6f38a49b764ef5e150450295fe4858770b9ba/Papers/PedersenFellMooreRanks/Helpers/SchurLemma.lean#L162-L168).
:::

:::{prf:proof}

Let first $T=T^*$ commute with $\mathcal{R}$, and suppose that the spectrum of $T$ contains two points $s<t$. Let $r=(s+t)/2$ and apply to $T$ the continuous functions $p(\lambda)=\max(\lambda-r,0)$ and $q(\lambda)=\max(r-\lambda,0)$. Then $p(T)\neq0$ and $q(T)\neq0$, because $p$ and $q$ do not vanish on the spectrum, while $p(T)q(T)=0$. Both operators commute with $\mathcal{R}$, since they are norm limits of polynomials in $T$. So the kernel of $p(T)$ is a closed subspace invariant under $\mathcal{R}$; it contains the range of $q(T)$, so it is not $0$, and it is not $H$. This contradicts the hypothesis. Hence the spectrum of $T$ is a single point $c$, and $T=c1$ by the functional calculus.

In general let $T$ commute with $\mathcal{R}$. As $\mathcal{R}$ is closed under adjoints, $T^*$ commutes with $\mathcal{R}$, and so do the self-adjoint operators $\frac12(T+T^*)$ and $\frac1{2i}(T-T^*)$. They are scalars by the first part, and $T$ is a combination of them. For a unitary representation $\pi$ take $\mathcal{R}=\{\pi(x):x\in G\}$, which is closed under adjoints because $\pi(x)^*=\pi(x^{-1})$.
:::

:::{prf:corollary} Intertwining operators
:label: cor-cpd-intertwiners

Let $\pi$ and $\sigma$ be irreducible unitary representations of a topological group $G$ and $T\colon H_\pi\to H_\sigma$ a nonzero bounded operator with $T\pi(x)=\sigma(x)T$ for all $x\in G$. Then $T$ is a scalar multiple of a unitary operator, and $\pi$ and $\sigma$ are equivalent.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.StronglyContinuousUnitaryRepresentation.IsIrreducible.unitaryEquivalent`](https://github.com/eulogica/PaperFormalizerToolkit/blob/fdb6f38a49b764ef5e150450295fe4858770b9ba/Papers/PedersenFellMooreRanks/Helpers/SchurLemma.lean#L172-L216).
:::

:::{prf:proof}

Taking adjoints, $T^*\sigma(x)=\pi(x)T^*$. So $T^*T$ commutes with $\pi$ and $TT^*$ with $\sigma$, and by {prf:ref}`thm-cpd-schur` there are scalars with $T^*T=c1$ and $TT^*=d1$. Here $c>0$ because $T^*T$ is positive and nonzero. So $c^{-1/2}T$ is an isometry, and $dT=TT^*T=cT$ gives $d=c$, so that it is onto.
:::

:::{prf:corollary} Abelian groups
:label: cor-cpd-abelian

If every operator of an irreducible unitary representation is a scalar, the representation has dimension one. In particular every irreducible unitary representation of an Abelian topological group has dimension one.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.StronglyContinuousUnitaryRepresentation.IsIrreducible.finrank_eq_one`](https://github.com/eulogica/PaperFormalizerToolkit/blob/fdb6f38a49b764ef5e150450295fe4858770b9ba/Papers/PedersenFellMooreRanks/Helpers/SchurLemma.lean#L220-L231); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.StronglyContinuousUnitaryRepresentation.IsIrreducible.finrank_eq_one_of_commute`](https://github.com/eulogica/PaperFormalizerToolkit/blob/fdb6f38a49b764ef5e150450295fe4858770b9ba/Papers/PedersenFellMooreRanks/Helpers/SchurLemma.lean#L235-L239).
:::

:::{prf:proof}

If every $\pi(x)$ is a scalar, every line in $H_\pi$ is invariant, so $H_\pi$ is a line. If $G$ is Abelian, each operator $\pi(x)$ commutes with $\pi$ and is a scalar by {prf:ref}`thm-cpd-schur`.
:::

(sec-cpd-compact)=
## Compact groups

Let $G$ be a compact Hausdorff group with its Haar measure of total mass one.

:::{prf:lemma} Averages of operators of rank one
:label: lem-cpd-average

Let $\pi$ and $\sigma$ be unitary representations of $G$, $v\in H_\pi$ and $w\in H_\sigma$. The formula

$$
A\xi=\int_G\langle\xi,\pi(x)v\rangle\,\sigma(x)w\,dx\qquad(\xi\in H_\pi)
$$

defines a bounded operator $A\colon H_\pi\to H_\sigma$ with $A\pi(y)=\sigma(y)A$ for all $y\in G$. For $\sigma=\pi$ and $w=v$,

$$
\langle A\xi,\xi\rangle=\int_G|\langle\xi,\pi(x)v\rangle|^2\,dx\qquad(\xi\in H_\pi),
$$

and this number is positive for $\xi=v\neq0$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.CompactAverage.average`](https://github.com/eulogica/PaperFormalizerToolkit/blob/fdb6f38a49b764ef5e150450295fe4858770b9ba/Papers/PedersenFellMooreRanks/Helpers/CompactGroupRepresentations.lean#L30-L32); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.CompactAverage.average_op`](https://github.com/eulogica/PaperFormalizerToolkit/blob/fdb6f38a49b764ef5e150450295fe4858770b9ba/Papers/PedersenFellMooreRanks/Helpers/CompactGroupRepresentations.lean#L56-L64); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.CompactAverage.inner_average_self`](https://github.com/eulogica/PaperFormalizerToolkit/blob/fdb6f38a49b764ef5e150450295fe4858770b9ba/Papers/PedersenFellMooreRanks/Helpers/CompactGroupRepresentations.lean#L78-L84); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.CompactAverage.integral_norm_inner_sq_pos`](https://github.com/eulogica/PaperFormalizerToolkit/blob/fdb6f38a49b764ef5e150450295fe4858770b9ba/Papers/PedersenFellMooreRanks/Helpers/CompactGroupRepresentations.lean#L87-L95).
:::

:::{prf:proof}

The integrand is a continuous function of $x$ of norm at most $\|\xi\|\|v\|\|w\|$, so the integral exists and $\|A\|\leq\|v\|\|w\|$. Since $\langle\pi(y)\xi,\pi(x)v\rangle=\langle\xi,\pi(y^{-1}x)v\rangle$, replacing $x$ by $yx$ gives $A\pi(y)\xi=\int_G\langle\xi,\pi(x)v\rangle\sigma(yx)w\,dx=\sigma(y)A\xi$. The formula for $\langle A\xi,\xi\rangle$ is immediate. For $\xi=v$ the integrand is a continuous non-negative function with value $\|v\|^4>0$ at $x=1$, and nonempty open sets have positive measure.
:::

:::{prf:theorem} Finite dimension, Theorem 5.2 of {cite}`Folland1995`
:label: thm-cpd-finite-dimensional

Every irreducible unitary representation of a compact group is finite dimensional.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.CompactAverage.finiteDimensional`](https://github.com/eulogica/PaperFormalizerToolkit/blob/fdb6f38a49b764ef5e150450295fe4858770b9ba/Papers/PedersenFellMooreRanks/Helpers/CompactGroupRepresentations.lean#L99-L140); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.compactIrreducible_finiteDimensional`](https://github.com/eulogica/PaperFormalizerToolkit/blob/fdb6f38a49b764ef5e150450295fe4858770b9ba/Papers/PedersenFellMooreRanks/Helpers/CitedCompactGroups.lean#L52-L54).
:::

:::{prf:proof}

Let $\pi$ be irreducible, let $v\in H_\pi$ be a unit vector, and let $A$ be the operator of {prf:ref}`lem-cpd-average` for $\sigma=\pi$ and $w=v$. By {prf:ref}`thm-cpd-schur`, $A=c1$, and $c=\langle Av,v\rangle>0$. For every finite orthonormal family $e_1,\dots,e_n$ in $H_\pi$, Bessel's inequality gives

$$
nc=\sum_{j=1}^n\langle Ae_j,e_j\rangle=\int_G\sum_{j=1}^n|\langle e_j,\pi(x)v\rangle|^2\,dx\leq\int_G\|\pi(x)v\|^2\,dx=1 .
$$

Hence $n\leq1/c$, and $H_\pi$ has finite dimension.
:::

:::{prf:proposition} Orthogonality
:label: prop-cpd-orthogonality

If $\pi$ and $\sigma$ are inequivalent irreducible unitary representations of $G$, the operator $A$ of {prf:ref}`lem-cpd-average` is zero for all $v\in H_\pi$ and $w\in H_\sigma$. In other words, for all $\xi,v\in H_\pi$ and $\eta,w\in H_\sigma$,

$$
\int_G\langle\sigma(x)w,\eta\rangle\,\overline{\langle\pi(x)v,\xi\rangle}\,dx=0 .
$$

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.CompactAverage.average_eq_zero`](https://github.com/eulogica/PaperFormalizerToolkit/blob/fdb6f38a49b764ef5e150450295fe4858770b9ba/Papers/PedersenFellMooreRanks/Helpers/CompactGroupRepresentations.lean#L145-L150); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.CompactAverage.inner_average`](https://github.com/eulogica/PaperFormalizerToolkit/blob/fdb6f38a49b764ef5e150450295fe4858770b9ba/Papers/PedersenFellMooreRanks/Helpers/CompactGroupRepresentations.lean#L68-L74).
:::

:::{prf:proof}

By {prf:ref}`lem-cpd-average`, $A$ intertwines $\pi$ and $\sigma$, so it is zero by {prf:ref}`cor-cpd-intertwiners`. The displayed integral is $\langle A\xi,\eta\rangle$.
:::

:::{prf:theorem} The dual is discrete, Proposition 7.4 of {cite}`Folland1995`
:label: thm-cpd-discrete

The unitary dual of a compact group, with the Fell topology, is discrete.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.compactGroup_discreteTopology_unitaryDual`](https://github.com/eulogica/PaperFormalizerToolkit/blob/fdb6f38a49b764ef5e150450295fe4858770b9ba/Papers/PedersenFellMooreRanks/Helpers/CompactGroupRepresentations.lean#L176-L212); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.compactDual_discrete`](https://github.com/eulogica/PaperFormalizerToolkit/blob/fdb6f38a49b764ef5e150450295fe4858770b9ba/Papers/PedersenFellMooreRanks/Helpers/CitedCompactGroups.lean#L67-L70).
:::

:::{prf:proof}

Let $\pi$ be irreducible, $v\in H_\pi$ a unit vector and $f(x)=\langle v,\pi(x)v\rangle$, a continuous function on $G$. For a unitary representation $\sigma$ and $w\in H_\sigma$ the integrated form of $\sigma$ satisfies

$$
\sigma(f)w=\int_G\langle v,\pi(x)v\rangle\,\sigma(x)w\,dx=Av,
$$

where $A$ is the operator of {prf:ref}`lem-cpd-average`. If $\sigma$ is irreducible and not equivalent to $\pi$, then $A=0$ for every $w$ by {prf:ref}`prop-cpd-orthogonality`, so $\sigma(f)=0$. For $\sigma=\pi$ and $w=v$ we have $\langle\pi(f)v,v\rangle=\langle Av,v\rangle>0$, so $\pi(f)\neq0$. Consequently, viewing $f$ as an element of $C^*(G)$, the set $\{[\sigma]\in\widehat G:\sigma(f)\neq0\}$ is $\{[\pi]\}$. It is open in the Fell topology, because its complement contains every class weakly contained in it.
:::

:::{prf:corollary} Compact groups are Moore groups
:label: cor-cpd-moore

Every compact group is a Moore group, that is, all its irreducible unitary representations are finite dimensional, and its dual is a discrete space.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.compactGroup_isMoore`](https://github.com/eulogica/PaperFormalizerToolkit/blob/fdb6f38a49b764ef5e150450295fe4858770b9ba/Papers/PedersenFellMooreRanks/Helpers/CitedCompactGroups.lean#L34-L37).
:::

:::{prf:proof}

This combines {prf:ref}`thm-cpd-finite-dimensional` and {prf:ref}`thm-cpd-discrete`.
:::

% formalisation-note
Every result of this entry is proved in Lean in the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/fdb6f38a49b764ef5e150450295fe4858770b9ba/Papers/PedersenFellMooreRanks/Helpers) (commit `fdb6f38`, Lean 4.33.0 with Mathlib), in the files `SchurLemma`, `CompactGroupRepresentations` and `CitedCompactGroups` of `Papers/PedersenFellMooreRanks/Helpers`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The group is any compact Hausdorff group, without countability assumptions. Mathlib's inner products are linear in the second variable, which conjugates the coefficients written here. In the formalisation of {cite}`CodenottiLupiniMilizia2026` these theorems prove {prf:ref}`lem-fmr-compact-groups`, of which the discreteness part was an axiom in an earlier version; the decomposition of an arbitrary unitary representation of a compact group into irreducible ones ({prf:ref}`thm-bgg-compact-finite-dimensional`) is not needed there and is not formalised.
