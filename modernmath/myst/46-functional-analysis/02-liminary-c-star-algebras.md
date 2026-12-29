---
description: "Pedersen rank, Pedersen length and Fell rank of separable C*-algebras: liminary algebras are the type I algebras of countable Fell rank, preliminary algebras are those with a continuous filtration by sums of homogeneous algebras, and all possible countable values occur."
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-lim-liminary-preliminary)=
# A characterisation of liminary and preliminary C*-algebras

A C*-algebra is *liminary* if its irreducible representations map it into the
compact operators, and *preliminary* if they are all finite-dimensional; Lupini
characterised both classes by ordinal ranks that measure how far rank functions on the
spectrum are from being locally constant. For a separable
algebra $A$ of type I, the spectrum $\widehat A$ carries two kinds of rank functions: the
dimension function $w_A([\pi])=\dim\pi$ and, for each positive element $a$, the function
$w_a([\pi])=\operatorname{rank}\pi(a)$. Removing the open set on which such a function is
locally constant, repeating on what remains and intersecting at limit stages gives a
transfinite derivative, and the stage at which a point disappears, together with the
value of the function there, gives an ordinal rank. Applied to $w_A$, this gives the
*Pedersen rank* and the *Pedersen length* of a preliminary algebra; minimised
over local choices of $a$, it gives the *Fell rank* of a type I algebra.

For example, let $X=\{0\}\cup\{1/n:n\geq1\}$ and let $B$ be the algebra of continuous
functions $f\colon X\to M_2$ for which $f(0)$ is a scalar multiple of the identity. The
irreducible representations of $B$ are the evaluations at the points $1/n$, of dimension
two, and the character that sends $f$ to the scalar $f(0)$, of dimension one, so the
dimension function fails to be locally constant only at $0$. One derivative leaves
$\{0\}$ and a second leaves nothing; hence $B$ has Pedersen length $2$ and Pedersen rank
$\omega+1$, and its Fell rank is also $\omega+1$. The algebra $C(X,M_2)$, whose dimension
function is constant, has Pedersen rank $2$ and Fell rank $1$
({prf:ref}`ex-lim-diagonal-element` and {prf:ref}`ex-lim-scalar-drop`).

Fell's condition, which asks that near each irreducible representation some positive
element be represented by rank-one projections (IV.1.4.17 of {cite}`Blackadar2006`), singles out
the nonzero algebras of Fell rank one. Enders and Shulman placed a uniform finite bound on
the ranks of such local elements and characterised the subhomogeneity of central sequence
algebras in these terms (Section 3.1 and Theorem 22 of {cite}`EndersShulman2022`). Lupini's
paper {cite}`LupiniPreliminary2026` records instead how a finite-valued rank function changes
through successive strata. Its main results say that a separable type I algebra is
liminary exactly when its Fell rank is a countable ordinal; that a separable algebra is
preliminary exactly when it has a continuous filtration by closed ideals whose layers are
countable direct sums of homogeneous algebras, the Pedersen length being the least length
of such a filtration; and that the possible countable values of the three invariants are
exactly those realised by explicit approximately finite-dimensional algebras. We follow
the version of 13 November 2026 (arXiv version 6). The same invariants, together with
automorphism lengths, appear on the page
[Spectral ranks and dynamical lengths of preliminary algebras](https://modernmath.com/functional-analysis/spectral-ranks/);
the pages
[Type I C*-algebras and Glimm's theorem](https://modernmath.com/functional-analysis/type-i-cstar-algebras/)
and
[Fell algebras and subhomogeneous algebras](https://modernmath.com/functional-analysis/fell-algebras/)
treat the surrounding classes.

This entry contains:

- [](#sec-lim-conventions): representations, spectra and the classes of
algebras involved, with the operator-theoretic facts used throughout;

- [](#sec-lim-cited): the published results on which the arguments rest,
stated without proof;

- [](#sec-lim-weighted): weighted spaces, their derivatives, lengths and
ranks, and the locality and finite-range bounds;

- [](#sec-lim-spectra): why dimension and rank functions are weights, and
how a local section is realised by a hereditary preliminary subalgebra;

- [](#sec-lim-pedersen): the Pedersen rank and length, their behaviour on
ideals and hereditary subalgebras, and the canonical homogeneous filtration;

- [](#sec-lim-fell): the Fell rank, its locality, and the fact that Fell
point ranks have the form $\omega\alpha+1$;

- [](#sec-lim-characterisations): the characterisations of liminary and of
preliminary algebras ({prf:ref}`thm-lim-liminary-tfae` and
{prf:ref}`thm-lim-preliminary-filtration`), algebras with compact spectrum, and the
ideals of bounded Fell rank;

- [](#sec-lim-finite): finite Pedersen rank and two examples of dimension
drops;

- [](#sec-lim-realisations): algebras realising every possible countable
value of the invariants ({prf:ref}`thm-lim-realisation-intro`).

The results are formalised in Lean in the PaperFormalizer toolkit, and each statement
links to its Lean declaration.

(sec-lim-conventions)=
## Representations, spectra and operator facts

All C*-algebras are complex, and an ideal of a C*-algebra means a closed two-sided ideal.
Following Lupini, the algebras in the results below are separable; the hypothesis is
repeated in each statement. Operator ranks and representation dimensions take values in
$\mathbb N\cup\{\infty\}$, where $0\in\mathbb N$ and $\infty$ exceeds every natural number.

:::{prf:definition} Spectrum
:label: def-lim-spectrum

Let $A$ be a C*-algebra. An *irreducible representation* of $A$ is a
$*$-homomorphism $\pi\colon A\to B(H_\pi)$ into the bounded operators on a nonzero complex
Hilbert space $H_\pi$ that is nondegenerate, in the sense that the vectors $\pi(a)\xi$
span a dense subspace of $H_\pi$, and has no closed invariant subspaces other than $0$
and $H_\pi$. The *spectrum* $\widehat A$ is the set of unitary equivalence classes
$[\pi]$ of irreducible representations. The *primitive ideal space*
$\operatorname{Prim}(A)$ is the set of kernels of irreducible representations with the
Jacobson topology, whose open sets are the sets $\{P:J\not\subseteq P\}$ for ideals $J$
of $A$; the spectrum carries the inverse-image topology of the kernel map
$[\pi]\mapsto\ker\pi$. For $t\in\widehat A$ we write $\pi_t$ for a representative of $t$.

Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.HilbertRepresentation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Representations.lean#L34-L46); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.AlgebraDual`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Representations.lean#L125-L126); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Spectrum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L24-L25); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.PrimitiveSpectrum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L28-L29); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.spectrumTopology`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L35-L37).
:::

:::{prf:definition} Type I, liminary and preliminary algebras
:label: def-lim-classes

Let $A$ be a C*-algebra and write $\mathcal K(H)$ for the compact operators on a Hilbert
space $H$. Then $A$ is

- *of type I* if $\mathcal K(H_\pi)\subseteq\pi(A)$ for every irreducible
representation $\pi$ of $A$;

- *liminary* if $\pi(A)\subseteq\mathcal K(H_\pi)$ for every irreducible
representation $\pi$;

- *preliminary* if $\dim H_\pi<\infty$ for every irreducible representation
$\pi$;

- *$n$-homogeneous*, for an integer $n\geq1$, if $\dim H_\pi=n$ for every
irreducible representation $\pi$, and *homogeneous* if it is $n$-homogeneous for
some $n\geq1$.

The type I condition used here is Kaplansky's GCR condition; for separable algebras it
is equivalent to the other usual definitions of type I by Glimm's theorem, and Lupini
uses the terminology of (IV.1.3–IV.1.4 of {cite}`Blackadar2006`). If $A$ is of type I, the
kernel map $\widehat A\to\operatorname{Prim}(A)$ is a homeomorphism
(IV.1.3.6 of {cite}`Blackadar2006`), and we identify the two spaces.

Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.IsTypeI`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L63-L65); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.IsLiminary`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L82-L83); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.IsPreliminary`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L102-L102); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.IsHomogeneous`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L106-L107).
:::

:::{prf:definition} Dimension function and element weights
:label: def-lim-rank-functions

For a bounded operator $T$ on a Hilbert space $H$ put
$\operatorname{rank}T=\dim\overline{TH}\in\mathbb N\cup\{\infty\}$, and for an
irreducible representation $\pi$ put $\dim\pi=\dim H_\pi$. The *dimension function*
of a C*-algebra $A$ is $w_A\colon\widehat A\to\mathbb N\cup\{\infty\}$,
$w_A([\pi])=\dim\pi$, and the *element weight* of $a\in A$ is
$w_a\colon\widehat A\to\mathbb N\cup\{\infty\}$, $w_a([\pi])=\operatorname{rank}\pi(a)$.
Both are independent of the choice of representative.

Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.dimensionWeight`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L87-L89); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.elementWeight`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L94-L98); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.representationDimension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/RepresentationDimensions.lean#L122-L128); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.elementRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/RepresentationDimensions.lean#L133-L138).
:::

:::{prf:definition} Ideals of open sets and hereditary subalgebras
:label: def-lim-ideals-hereditary

Let $A$ be a C*-algebra. For a subset $U\subseteq\widehat A$ let $I_U$ be the ideal of
those $a\in A$ with $\pi_t(a)=0$ for every $t\in\widehat A\setminus U$. For a closed ideal
$I$ of $A$ let $\widehat I\subseteq\widehat A$ denote the set of classes $t$ with
$\pi_t(I)\neq0$. For a positive element $a\in A_+$ let
$\operatorname{Her}(a)=\overline{aAa}$, the hereditary C*-subalgebra of $A$ generated by
$a$. A positive element $h$ of $A$ is *strictly positive* if
$\operatorname{Her}(h)=A$. For an open set $U\subseteq\widehat A$ and $a\in A_+$ we
consider the C*-subalgebra $I_U\cap\operatorname{Her}(a)$.

Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.idealOfSet`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L150-L151); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.idealOpenSet`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L139-L140); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.hereditaryAlgebra`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L119-L121); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.IsStrictlyPositiveCStar`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L133-L134); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.sectionHereditaryAlgebra`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L173-L176).
:::

:::{prf:definition} Constructions, AF and scattered algebras
:label: def-lim-constructions

Let $(A_i)_{i\in N}$ be a countable family of C*-algebras. Their *$c_0$-direct sum*
$\bigoplus_iA_i$ is the C*-algebra of families $(a_i)$ with $a_i\in A_i$ and
$\|a_i\|\to0$ along the cofinite filter, with the supremum norm. For a C*-algebra $A$
and $d\geq1$, the *matrix amplification* $M_d(A)$ is the C*-algebra of
$d\times d$ matrices over $A$. The *scalar unitisation* $A^\sim=\mathbb C1\oplus A$
adjoins a new unit, even when $A$ is unital; its *quotient character* is
$\lambda1+a\mapsto\lambda$. A C*-algebra $A$ is *AF* if for every finite set
$F\subseteq A$ and every $\varepsilon>0$ there is a finite-dimensional C*-subalgebra
$D\subseteq A$ with every element of $F$ within $\varepsilon$ of $D$; for separable
algebras this is equivalent to being the closure of an increasing sequence of
finite-dimensional C*-subalgebras (II.8.3.24 of {cite}`Blackadar2006`). A C*-algebra $A$ is
*scattered* if every nonzero C*-subalgebra $B$ of $A$ contains a nonzero projection
$p$ with $pBp=\mathbb Cp$.

Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.c0Sum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/AlgebraConstructions.lean#L78-L84); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.matrixAlgebra`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/RealizationCore.lean#L48-L53); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.IsAF`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/RealizationCore.lean#L195-L198); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.IsScattered`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/RealizationCore.lean#L212-L215).
:::

The following facts about operators are standard. They enter the arguments below when
the representations of hereditary subalgebras, ideals and liminary algebras are compared.

:::{prf:lemma} Schauder
:label: lem-lim-adjoint-compact

Let $T$ be a compact operator on a complex Hilbert space $H$. Then its adjoint $T^*$ is
compact.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsCompactOperator.star`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Toolkit/Foundations/Operator/CompactOperators.lean#L171-L210).
:::

:::{prf:proof}

Compact operators form a norm-closed set, so it suffices to approximate $T^*$ by compact
operators. Let $\varepsilon>0$ and cover the image of the closed unit ball under $T$ by
finitely many balls of radius $\varepsilon/4$ with centres $s_1,\ldots,s_k$. Let $P$ be
the orthogonal projection onto the span of $s_1,\ldots,s_k$. For $\|x\|\leq1$ choose
$s_j$ with $\|Tx-s_j\|\leq\varepsilon/4$; since $Ps_j=s_j$ and $\|P\|\leq1$,

$$
\|PTx-Tx\|\leq\|P(Tx-s_j)\|+\|s_j-Tx\|\leq\varepsilon/2 .
$$

Hence $\|T^*P-T^*\|=\|PT-T\|\leq\varepsilon/2$, and $T^*P$ has finite rank, so it
is compact.
:::

:::{prf:lemma}
:label: lem-lim-rank-one-compact

Let $x$ and $y$ be vectors in a complex Hilbert space $H$, with inner products linear in
the first variable. The rank-one operator $\theta_{x,y}(z)=\langle z,y\rangle x$ on $H$ is
compact.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.isCompactOperator_rankOne`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Toolkit/Foundations/Operator/CompactOperators.lean#L326-L333).
:::

:::{prf:proof}

The operator $\theta_{x,y}$ is the composition of the bounded functional
$z\mapsto\langle z,y\rangle$ with the bounded map $\mathbb C\to H$, $c\mapsto cx$; it
factors through the finite-dimensional space $\mathbb C$, on which the identity is
compact, so it is compact.
:::

:::{prf:lemma}
:label: lem-lim-compacts-from-rank-one

Let $H$ be a complex Hilbert space and let $R$ be a norm-closed $*$-subalgebra of $B(H)$
that contains every rank-one operator $\theta_{x,y}$. Then $R$ contains every compact
operator on $H$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.isCompactOperator_mem_of_rankOne_mem`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Toolkit/Foundations/Operator/CompactOperators.lean#L225-L270).
:::

:::{prf:proof}

Let $T$ be compact and $\varepsilon>0$. As in the proof of
{prf:ref}`lem-lim-adjoint-compact`, there is a finite-dimensional subspace $W$ of $H$
whose orthogonal projection $P_W$ satisfies $\|P_WT-T\|\leq\varepsilon/2$. If
$e_1,\ldots,e_m$ is an orthonormal basis of $W$, then
$P_WT=\sum_j\theta_{e_j,e_j}T=\sum_j\theta_{e_j,T^*e_j}$, which lies in $R$. Since $R$ is
closed and $\varepsilon$ is arbitrary, $T\in R$.
:::

:::{prf:lemma}
:label: lem-lim-compact-fixed-range

Let $H$ be a complex inner product space, not necessarily complete, and let $K$ and $F$
be bounded operators on $H$ with $K$ compact and $KF=F$. Then the closure of the range of
$F$ is finite-dimensional.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.finiteDimensional_closure_range_of_isCompactOperator_mul_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Toolkit/Foundations/Operator/CompactOperators.lean#L286-L312).
:::

:::{prf:proof}

The equation $KF=F$ says that $K$ fixes the range of $F$; since the fixed space of $K$
is closed, $K$ fixes the closure $V$ of that range. The closed unit ball of $V$ is a
closed subset of $H$ and equals its own image under $K$, so it lies in the compact
closure of the image under $K$ of the unit ball of $H$. Hence the closed unit ball of $V$
is compact, and $V$ is finite-dimensional by Riesz's theorem.
:::

:::{prf:lemma}
:label: lem-lim-range-square

Let $T$ be a self-adjoint bounded operator on a complex Hilbert space $H$. Then
$\overline{T^2H}=\overline{TH}$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsSelfAdjoint.closure_range_mul_self`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Toolkit/Foundations/Operator/CompactOperators.lean#L347-L364).
:::

:::{prf:proof}

The closure of the range of a bounded operator $S$ is the orthogonal complement of the
kernel of $S^*$. Both $T$ and $T^2$ are self-adjoint, and $\ker T^2=\ker T$, because
$T^2x=0$ gives $\|Tx\|^2=\langle T^2x,x\rangle=0$. Taking orthogonal complements gives
the claim.
:::

:::{prf:lemma}
:label: lem-lim-orthogonal-norm

Let $a$ and $b$ be elements of a C*-algebra with $a^*b=0$ and $ab^*=0$. Then
$\|a+b\|=\max\{\|a\|,\|b\|\}$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.norm_add_eq_max_of_star_mul_eq_zero`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Toolkit/Foundations/Operator/CStarAlgebraBasics.lean#L60-L88).
:::

:::{prf:proof}

Taking adjoints gives $b^*a=0$, so $(a+b)^*(a+b)=a^*a+b^*b$. The self-adjoint elements
$a^*a$ and $b^*b$ satisfy $(a^*a)(b^*b)=a^*(ab^*)b=0$, and for self-adjoint elements with
zero product the norm of the sum is the larger of the two norms. The C*-identity
therefore gives $\|a+b\|^2=\max\{\|a\|^2,\|b\|^2\}$.
:::

:::{prf:lemma}
:label: lem-lim-matrix-simple

Let $H$ be a nonzero finite-dimensional complex vector space. The ring of linear
operators on $H$ is simple: its only two-sided ideals are $0$ and the whole ring.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Algebra.Module.End.isSimpleRing_of_finiteDimensional`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Toolkit/Foundations/Algebra/SimpleRings.lean#L59-L66).
:::

:::{prf:proof}

A basis of $H$ identifies the ring of linear operators on $H$ with the matrix ring
$M_n(\mathbb C)$, $n\geq1$. Two-sided ideals of a matrix ring over a ring correspond to
two-sided ideals of the coefficient ring, and $\mathbb C$ has only $0$ and $\mathbb C$.
:::

:::{prf:lemma}
:label: lem-lim-one-point-second-countable

Let $X$ be a locally compact, second countable Hausdorff space. Then its one-point
compactification $X\cup\{\infty\}$ is second countable.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.OnePoint.secondCountableTopology`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Toolkit/Foundations/Topology/LocallyCompact.lean#L48-L86).
:::

:::{prf:proof}

Choose a countable base of $X$ and compact sets $K_1\subseteq K_2\subseteq\cdots$ such
that every compact subset of $X$ lies in some $K_n$. The members of the base, together
with the sets $(X\cup\{\infty\})\setminus K_n$, form a countable family of open sets.
It is a base: a neighbourhood of $\infty$ contains the complement of a compact set,
which lies in some $K_n$, and the members of the base of $X$ are open in
$X\cup\{\infty\}$.
:::

:::{prf:remark} How the operator facts enter
:label: rem-lim-class-inclusions

Let $\pi$ be an irreducible representation of a C*-algebra $A$ on a finite-dimensional
space. By the density theorem, the scalars together with $\pi(A)$ give every operator on
$H_\pi$; thus $\pi(A)$ is a nonzero two-sided ideal of $B(H_\pi)$, and
{prf:ref}`lem-lim-matrix-simple` gives $\pi(A)=B(H_\pi)$. Hence an algebra whose
irreducible representations are all finite-dimensional is of type I; in particular,
preliminary algebras are of type I and liminary. Liminary algebras are of type I as well,
and every ideal of an algebra of type I is of type I. In the formalisation both facts are
proved by showing that the image of each irreducible representation contains every
rank-one operator and then applying {prf:ref}`lem-lim-compacts-from-rank-one`; for
ideals, the rank-one operators are first seen to be compact
({prf:ref}`lem-lim-rank-one-compact`), hence in the image of the ambient algebra.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.isTypeI_of_finiteWeight`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/FiniteRepresentationImage.lean#L168-L176); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.finiteDimensional_representation_surjective`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/FiniteRepresentationImage.lean#L129-L162); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.preliminary_isLiminary`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/T10.lean#L21-L26); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.isTypeI_of_isLiminary`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/LiminaryTypeI.lean#L167-L168); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.isTypeI_idealSubalgebra`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/IdealTypeI.lean#L96-L107).
:::

(sec-lim-cited)=
## Cited results

The arguments use the following published results. They are quoted here from their
sources. The formalisation proves all of them, and the proofs are written out on the pages
on primitive ideals ([](#sec-prm-primitive-ideals)), hereditary subalgebras
([](#sec-her-hereditary)), traces and ranks ([](#sec-tre-trace-estimate)),
homogeneous C*-algebras ([](#sec-hom-homogeneous)) and scattered C*-algebras
([](#sec-sct-scattered)).

:::{prf:theorem} II.6.5.14 of {cite}`Blackadar2006`
:label: thm-lim-prim-baire

For every C*-algebra $A$, the primitive ideal space $\operatorname{Prim}(A)$ with the
Jacobson topology is a Baire space.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.primitiveSpectrumBaire`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/ClosedSpectrumBaire.lean#L166-L167).
:::

:::{prf:proof}

This is {prf:ref}`thm-prm-baire`.
:::

:::{prf:theorem} II.4.2.4 of {cite}`Blackadar2006`
:label: thm-lim-strictly-positive

Every separable C*-algebra $A$ contains a positive element $h$ such that $hAh$ is dense
in $A$. In particular $\operatorname{Her}(h)=A$, so $h$ is strictly positive.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.blackadar_separable_dense_sandwich_exists`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/HereditaryCorners.lean#L387-L430); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.blackadar_separable_strictly_positive_exists`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/BlackadarStrictPositive.lean#L50-L53).
:::

:::{prf:proof}

This is {prf:ref}`thm-her-strictly-positive`(a).
:::

:::{prf:theorem} Archbold–Somerset, Theorem 2.4, p. 89 of {cite}`ArchboldSomerset1993`
:label: thm-lim-trace-estimate

Let $A$ be a C*-algebra and let $(t_i)_{i\in D}$ be a net in $\widehat A$, indexed by a
nonempty directed set, that has at least one limit; let $L$ be the set of all its
limits. For a positive operator $S$ let $\operatorname{Tr}S\in[0,\infty]$ be its trace.
Then for every $b\in A_+$,

$$
\sup_F\sum_{t\in F}\operatorname{Tr}\pi_t(b)\leq\liminf_i\operatorname{Tr}\pi_{t_i}(b),
$$

where the supremum is over the finite subsets $F$ of $L$.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.archboldSomersetTraceEstimate`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/TraceEstimate.lean#L381-L435).
:::

:::{prf:proof}

{prf:ref}`thm-tre-trace-estimate` gives the inequality for the sum over each finite
subset $F$ of $L$. Take the supremum over $F$.
:::

:::{prf:theorem} II.7.6.13 of {cite}`Blackadar2006`
:label: thm-lim-hereditary-induction

Let $I$ be a C*-algebra and let $B$ be a hereditary C*-subalgebra of $I$ that is full,
that is, contained in no proper ideal of $I$. For every irreducible representation
$\sigma$ of $B$ there are an irreducible representation $\pi$ of $I$ and an isometry $U$
of $H_\sigma$ onto the essential space $\overline{\operatorname{span}}\,\pi(B)H_\pi$ such
that $U\sigma(b)=\pi(b)U$ for all $b\in B$.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.blackadar_full_hereditary_representation_induction`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/HereditaryInduction.lean#L183-L339).
:::

:::{prf:proof}

This is {prf:ref}`thm-her-extension`, which does not need the hypothesis that $B$ is
full.
:::

:::{prf:theorem} Fell, Theorem 3.2, p. 249 of {cite}`Fell1961`
:label: thm-lim-fell-local-triviality

Let $B$ be a separable $n$-homogeneous C*-algebra, $n\geq1$. For every $t\in\widehat B$
and every open set $U\ni t$ there is an open set $V$ with $t\in V\subseteq U$ such that
the ideal $I_V$ is isomorphic to $C_0(V,M_n)$.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.fellHomogeneousLocalTriviality`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/HomogeneousLocalTriviality.lean#L377-L391).
:::

:::{prf:proof}

This is {prf:ref}`thm-hom-local-triviality`, which does not need separability.
:::

:::{prf:theorem} Hida–Koszmider, Theorem 2.2, (iii) and (vii) of {cite}`HidaKoszmider2020`
:label: thm-lim-scattered-criterion

A C*-algebra is scattered if and only if every self-adjoint element of it has countable
spectrum.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.isScattered_iff_countable_quasispectrum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/ScatteredCriterion.lean#L524-L526).
:::

:::{prf:proof}

This is {prf:ref}`thm-sct-criterion`.
:::

(sec-lim-weighted)=
## Weighted spaces and their ranks

The invariants depend on where a rank function is locally constant, not only on the size
of its values. This section develops the corresponding derivative on a topological space
with a weight and proves the locality and finite-range estimates used later to pass from
spectra to algebras.

:::{prf:definition} Definition 2.1 of {cite}`LupiniPreliminary2026`
:label: def-lim-fell-space

A *Fell space* is a second countable, locally compact, hereditarily Baire $T_0$
space; here locally compact means that every point has a base of compact, not
necessarily closed, neighbourhoods, and hereditarily Baire means that every closed
subspace is a Baire space. A *weight* on a second countable space $X$ is a function
$w\colon X\to\mathbb N\cup\{\infty\}$ such that for every sequence $(x_i)$ in $X$ with
set of limits $L$,

$$
\sum_{x\in L}w(x)\leq\liminf_iw(x_i),
$$

where the sum is the supremum of its finite subsums. The weight is *finite* if it
takes values in $\mathbb N$, and *fully supported* if it is positive everywhere; its
*support* is $X_w=\{x\in X:w(x)>0\}$. A *preliminary space* $(X,w)$ is a Fell
space $X$ with a fully supported finite weight $w$.

Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.FellSpace`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/WeightedSpaces.lean#L65-L69); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.LocallyCompactSpace`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/WeightedSpaces.lean#L31-L31); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.IsWeight`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/WeightedSpaces.lean#L186-L189); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.IsFiniteWeight`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/WeightedSpaces.lean#L195-L199); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.IsFullySupportedWeight`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/WeightedSpaces.lean#L205-L209); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.weightSupport`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/WeightedSpaces.lean#L231-L232); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.PreliminarySpace`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/WeightedSpaces.lean#L217-L225).
:::

:::{prf:remark}
:label: rem-lim-weight-basics

A weight is lower semicontinuous: otherwise a countable neighbourhood base at a point of
discontinuity gives a convergent sequence violating the weight inequality. In
particular its support $X_w$ is open. The restriction of a weight to any subspace is a
weight, and open subspaces and closed subspaces of a Fell space are Fell spaces
(Section 2 of {cite}`LupiniPreliminary2026`).

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.lowerSemicontinuous_of_isWeight`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/WeightedComplements.lean#L28-L42); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.isOpen_support_of_isWeight`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/WeightedSpaces.lean#L236-L256); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.isWeight_restrict`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/WeightedComplements.lean#L45-L58); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.fellSpace_of_isOpen`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/WeightedComplements.lean#L61-L80); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.fellSpace_of_isClosed`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/WeightedComplements.lean#L83-L91).
:::

:::{prf:definition} Derivatives and strata, Section 2, equation (2) of {cite}`LupiniPreliminary2026`
:label: def-lim-derivative

Let $(X,w)$ be a preliminary space. For a subspace $Y\subseteq X$ let $Y_{\mathrm{lc}}$ be
the set of points $y\in Y$ at which $w|_Y$ is locally constant, that is, constant on a
neighbourhood of $y$ in $Y$. The *derivatives* of $(X,w)$ are defined by

$$
\partial_0(X,w)=X,\qquad
\partial_{\alpha+1}(X,w)=\partial_\alpha(X,w)\setminus(\partial_\alpha(X,w))_{\mathrm{lc}},\qquad
\partial_\lambda(X,w)=\bigcap_{\alpha<\lambda}\partial_\alpha(X,w)
$$

for ordinals $\alpha$ and limit ordinals $\lambda$, and the *strata* are
$\sigma_\alpha(X,w)=\partial_\alpha(X,w)\setminus\partial_{\alpha+1}(X,w)$. When $w$ is
understood we write $\partial_\alpha X$ and $\sigma_\alpha X$.

Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.localConstancyLocus`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Derivatives.lean#L27-L31); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.weightDerivative`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Derivatives.lean#L44-L46); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.weightStratum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Derivatives.lean#L51-L53).
:::

Each set $Y_{\mathrm{lc}}$ is open in $Y$, so the derivatives form a decreasing family of
closed subsets of $X$.

:::{prf:lemma} Lemma 2.2 of {cite}`LupiniPreliminary2026`
:label: lem-lim-locally-constant-polish

A preliminary space whose weight is locally constant is a locally compact Polish space.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.polish_of_locallyConstant`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Derivatives.lean#L143-L176).
:::

:::{prf:proof}

Let $(X,w)$ be such a space. If a sequence $(x_i)$ converged to two distinct points $x$
and $y$, local constancy at $x$ would give $w(x_i)=w(x)$ for all large $i$, and the
weight inequality would give $w(x)+w(y)\leq w(x)$, which is impossible because
$w(y)>0$. In a first countable space that is not Hausdorff there are two points whose
decreasing basic neighbourhoods meet at every stage, and choosing a point in each
intersection gives a sequence converging to both. Hence $X$ is Hausdorff. A locally
compact, second countable Hausdorff space is Polish.
:::

:::{prf:lemma} Lemma 2.3 of {cite}`LupiniPreliminary2026`
:label: lem-lim-exhaustion

Let $(X,w)$ be a preliminary space. Then $\partial_\alpha(X,w)=\varnothing$ for some
countable ordinal $\alpha$, and every stratum $\sigma_\alpha(X,w)$ is a locally compact
Polish space on which $w$ is locally constant.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.derivative_exhausts`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Derivatives.lean#L630-L646).
:::

:::{prf:proof}

Let $Y$ be a nonempty derivative. It is closed, hence a Baire space, and it is covered
by the sets $\{y\in Y:w(y)\leq n\}$, $n\in\mathbb N$, which are closed by lower
semicontinuity. One of them has nonempty interior $V$ in $Y$. Let $m$ be the largest
value of $w$ on $V$; then $V\cap\{w>m-1\}$ is a nonempty relatively open subset of $Y$ on
which $w$ is constant. Thus $Y_{\mathrm{lc}}$ is a nonempty open subset of $Y$.

For every $\alpha$ with $\partial_\alpha X\neq\varnothing$ choose a member $B_\alpha$ of a
fixed countable base that meets $\partial_\alpha X$ and misses $\partial_{\alpha+1}X$;
this is possible because $\sigma_\alpha X=(\partial_\alpha X)_{\mathrm{lc}}$ is nonempty
and open in $\partial_\alpha X$. For $\alpha<\beta$ the set $B_\alpha$ misses
$\partial_\beta X\subseteq\partial_{\alpha+1}X$, whereas $B_\beta$ meets it, so the sets
$B_\alpha$ are distinct. Since the base is countable, some derivative below $\omega_1$
is empty. Finally, $\sigma_\alpha X$ is an open subset of the closed subspace
$\partial_\alpha X$, hence a preliminary space, and $w$ is locally constant on it by the
definition of $(\partial_\alpha X)_{\mathrm{lc}}$; so
{prf:ref}`lem-lim-locally-constant-polish` applies.
:::

:::{prf:definition} Length and rank, Definition 2.4 of {cite}`LupiniPreliminary2026`
:label: def-lim-weighted-rank

Let $\omega$ be the first infinite ordinal and $\omega_1$ the first uncountable ordinal,
and write $\omega\alpha$ for the ordinal product with $\omega$ on the left. Let $(X,w)$ be
a preliminary space. By {prf:ref}`lem-lim-exhaustion` every point of $X$ lies in exactly
one stratum. For $x\in\sigma_\alpha(X,w)$ define the *point order* and the
*point rank*

$$
o_w(x)=\alpha,\qquad\operatorname{rk}_w(x)=\omega\alpha+w(x).
$$

The *length* and the *rank* of $(X,w)$ are

$$
o(X,w)=\min\{\alpha:\partial_\alpha(X,w)=\varnothing\},\qquad
\operatorname{rk}(X,w)=\sup_{x\in X}\operatorname{rk}_w(x);
$$

both are $0$ for the empty space. For a finite weight $w$ on a Fell space $X$ that is not
fully supported, these invariants are computed on the support, that is, on the
preliminary space $(X_w,w|_{X_w})$.

Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.pointOrder`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Derivatives.lean#L59-L61); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.pointRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Derivatives.lean#L67-L69); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.spaceLength`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Derivatives.lean#L74-L76); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.spaceRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Derivatives.lean#L81-L83); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.omegaOne`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/WeightedSpaces.lean#L135-L136); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.canonicalOrdinalConventions`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/WeightedSpaces.lean#L121-L131).
:::

:::{prf:lemma} Last-stratum formula, Section 2, equation (3) of {cite}`LupiniPreliminary2026`
:label: lem-lim-last-stratum

Let $(X,w)$ be a preliminary space with $o(X,w)=\beta+1$. Then

$$
\operatorname{rk}(X,w)=\omega\beta+\sup\{w(x):x\in\sigma_\beta(X,w)\}.
$$

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.spaceRank_eq_lastStratumRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/WeightedLocality.lean#L133-L191); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.lastStratumRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Derivatives.lean#L91-L93).
:::

:::{prf:proof}

The stratum $\sigma_\beta X=\partial_\beta X$ is nonempty because
$\partial_\beta X\neq\varnothing=\partial_{\beta+1}X$. A point of order $\gamma<\beta$
has rank $\omega\gamma+w(x)<\omega(\gamma+1)\leq\omega\beta$, and a point of order $\beta$
has rank $\omega\beta+w(x)$. Taking the supremum gives the formula.
:::

:::{prf:remark} Section 2, equation (4) of {cite}`LupiniPreliminary2026`
:label: rem-lim-length-bounds

For nonempty $X$, the length and the rank of $(X,w)$ are nonzero countable ordinals. If
the length is a limit ordinal, then $\operatorname{rk}(X,w)=\omega\,o(X,w)$, because the
point orders are cofinal in the length and a point of order $\gamma$ has rank below
$\omega(\gamma+1)$. Together with {prf:ref}`lem-lim-last-stratum` this gives

$$
\operatorname{rk}(X,w)\leq\omega\,o(X,w),\qquad
\omega\beta+1\leq\operatorname{rk}(X,w)\leq\omega(\beta+1)\quad\text{if }o(X,w)=\beta+1.
$$

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.length_rank_pos_and_countable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/WeightedComplements.lean#L189-L212); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.spaceRank_eq_omegaMul_of_isSuccLimit`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/WeightedComplements.lean#L162-L171); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.spaceRank_le_omegaMul_spaceLength`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/WeightedComplements.lean#L152-L157); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.spaceRank_bounds_of_length_eq_succ`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/WeightedComplements.lean#L175-L185).
:::

:::{prf:lemma} Locality, Lemma 2.5 of {cite}`LupiniPreliminary2026`
:label: lem-lim-locality

Let $(X,w)$ be a preliminary space and let $U\subseteq X$ be open, with the restricted
weight. Then

$$
\partial_\alpha U=U\cap\partial_\alpha X,\qquad\sigma_\alpha U=U\cap\sigma_\alpha X
$$

for every ordinal $\alpha$, and the point orders and point ranks of $U$ are the
restrictions of those of $X$. If $Y\subseteq X$ is a Fell space with the restricted
weight, then $\partial_\alpha Y\subseteq Y\cap\partial_\alpha X$ for every $\alpha$;
hence $o(Y)\leq o(X)$ and $\operatorname{rk}(Y)\leq\operatorname{rk}(X)$.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.open_locality`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/WeightedLocality.lean#L48-L94).
:::

:::{prf:proof}

Local constancy at a point of an open subspace is the same in the subspace as in the
ambient space, so induction on $\alpha$, with intersections at limit stages, gives the
equalities. For a general subspace $Y$ the induction uses that local constancy on an
ambient derivative implies local constancy on its intersection with the smaller
derivative of $Y$. Thus point orders can only decrease when passing to $Y$, while point
weights stay the same, and the inequalities follow.
:::

:::{prf:lemma} Lemma 2.6 of {cite}`LupiniPreliminary2026`
:label: lem-lim-rank-neighbourhood

Let $(X,w)$ be a preliminary space. Every point $x\in X$ has an open neighbourhood $U$
with $\operatorname{rk}(U,w|_U)=\operatorname{rk}_w(x)$.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.exists_open_rank_eq_pointRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/WeightedLocality.lean#L199-L242).
:::

:::{prf:proof}

Let $\alpha=o_w(x)$ and $n=w(x)$. Since $x\in(\partial_\alpha X)_{\mathrm{lc}}$, there is
an open set $U\ni x$ with $U\cap\partial_\alpha X\subseteq\sigma_\alpha X\cap w^{-1}(n)$.
By {prf:ref}`lem-lim-locality` all points of $U$ have order at most $\alpha$; those of
order $\alpha$ have weight $n$, and all others have rank below $\omega\alpha$. Thus
$\operatorname{rk}(U)\leq\omega\alpha+n$, and the point $x$, whose rank in $U$ is
$\omega\alpha+n$ by the same lemma, gives equality.
:::

:::{prf:proposition} Finite-range bound, Proposition 2.7 of {cite}`LupiniPreliminary2026`
:label: prop-lim-finite-range

Let $(X,w)$ be a preliminary space whose weight takes values in a set
$\{v_1<\cdots<v_N\}$ of natural numbers, $N\geq1$. Then

$$
o(X,w)\leq N,\qquad\operatorname{rk}(X,w)\leq\omega(N-1)+v_1.
$$

For $n\geq1$, $\operatorname{rk}(X,w)\leq n$ if and only if $w$ is locally constant and
bounded by $n$.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.finite_range_bounds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/WeightedLocality.lean#L333-L410).
:::

:::{prf:proof}

In a nonempty subspace $Y$, the set of points where $w|_Y$ attains its largest value is
open in $Y$ by lower semicontinuity, and $w$ is constant on it; so it is removed at the
next derivative. After $N-1$ steps only the value $v_1$ can remain, on which $w$ is
constant, so $\partial_NX=\varnothing$. If $\partial_{N-1}X=\varnothing$, every point has
order at most $N-2$ and rank below $\omega(N-1)$; otherwise $o(X,w)=N$ and
{prf:ref}`lem-lim-last-stratum` gives $\operatorname{rk}(X,w)=\omega(N-1)+v_1$.

A point of positive order has rank at least $\omega+1$. Hence a finite rank forces every
point to have order $0$, that is, $\partial_1X=\varnothing$, which means that $w$ is
locally constant; the rank is then $\sup_Xw$. Conversely, a locally constant weight
bounded by $n$ has all point orders $0$ and rank at most $n$.
:::

:::{prf:remark} Remark 2.8 of {cite}`LupiniPreliminary2026`
:label: rem-lim-no-monotonicity

Restriction to a subspace keeps the weight fixed, but pointwise comparison of different
weights does not compare their ranks. On the convergent sequence
$X=\{0\}\cup\{1/n:n\geq1\}$ the weights $u(0)=1$, $u(1/n)=2$ and $v=2$ satisfy $u\leq v$,
but $\operatorname{rk}(X,u)=\omega+1>2=\operatorname{rk}(X,v)$.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.weight_rank_not_monotone`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/WeightedComplements.lean#L432-L450).
:::

(sec-lim-spectra)=
## Weights on spectra and local sections

To apply the derivatives to C*-algebras, both the dimension function and the ranks of
positive elements must satisfy the weight inequality; this follows from the trace
estimate of Archbold and Somerset. Hereditary subalgebras then realise the finite
weights of local sections as dimension functions.

:::{prf:lemma} Section 3 of {cite}`LupiniPreliminary2026`
:label: lem-lim-spectrum-fell-space

Let $A$ be a separable C*-algebra of type I. Then $\widehat A$ is a Fell space. For every
ideal $I$ of $A$, the set $\widehat I$ is open, $I=I_{\widehat I}$, the spectrum of $I$
is homeomorphic to $\widehat I$ and the spectrum of $A/I$ to
$\widehat A\setminus\widehat I$, compatibly with the dimension functions.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.spectrum_fellSpace`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/SpectrumFellSpace.lean#L39-L42); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.isOpen_idealOpenSet`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/SpectrumFellSpace.lean#L46-L49); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.idealOfSet_idealOpenSet_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/SpectrumFellSpace.lean#L54-L69); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.ideal_quotient_spectra`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/SpectrumFellSpace.lean#L75-L83).
:::

:::{prf:proof}

The primitive ideal space of a separable C*-algebra is second countable, locally compact
and $T_0$ (II.6.5.6–II.6.5.7 of {cite}`Blackadar2006`); the compact neighbourhoods come from
the compact sets $\{t:\|\pi_t(a)\|\geq\varepsilon\}$ with $a\in A$ and $\varepsilon>0$
(II.6.5.6 of {cite}`Blackadar2006`): for $t$ in an open set $U$, choose $a\in I_U$ and
$\varepsilon>0$ with $\|\pi_t(a)\|>\varepsilon$; the corresponding compact set lies in
$U$ and contains an open neighbourhood of $t$. Since $A$ is of type I, $\widehat A$ is
homeomorphic to $\operatorname{Prim}(A)$. The ideal correspondence identifies the
spectra of ideals and quotients with open subsets and their closed complements, and
restriction to an ideal and passage to a quotient do not change the Hilbert spaces of
the representations involved. Every closed subset of $\widehat A$ is thus the spectrum
of a quotient (II.6.5.4 of {cite}`Blackadar2006`), and so a Baire space by
{prf:ref}`thm-lim-prim-baire`; hence $\widehat A$ is hereditarily Baire.
:::

:::{prf:proposition} Proposition 3.1 of {cite}`LupiniPreliminary2026`
:label: prop-lim-representation-weights

Let $A$ be a separable C*-algebra of type I and $a\in A_+$. Then the element weight $w_a$
is a weight on $\widehat A$. If $h\in A$ is strictly positive, then $w_h=w_A$; in
particular the dimension function $w_A$ is a weight.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.elementWeight_isWeight`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Sections.lean#L50-L62).
:::

:::{prf:proof}

The space $\widehat A$ is second countable by {prf:ref}`lem-lim-spectrum-fell-space`.
Applied to a sequence with a nonempty set of limits, which is a net indexed by
$\mathbb N$, {prf:ref}`thm-lim-trace-estimate` gives

$$
\sum_{t\in F}\operatorname{Tr}\pi_t(b)\leq\liminf_i\operatorname{Tr}\pi_{t_i}(b),\qquad b\in A_+,
$$

for every finite set $F$ of limits of a sequence $(t_i)$; for a sequence without limits
the weight inequality is trivial. Put $f_m(s)=\min\{1,ms\}$ for $s\geq0$. Then
$f_m(a)\in A_+$, and in each irreducible representation the operators $\pi(f_m(a))$
increase strongly to the support projection of $\pi(a)$; their traces increase to
$w_a([\pi])$ and never exceed it. Hence

$$
\sum_{t\in F}\operatorname{Tr}\pi_t(f_m(a))\leq\liminf_i\operatorname{Tr}\pi_{t_i}(f_m(a))
\leq\liminf_iw_a(t_i).
$$

Letting $m$ tend to infinity and taking the supremum over finite $F$ gives the weight
inequality for $w_a$. A strictly positive element has support projection equal to the
identity in every nondegenerate representation, so $w_h=w_A$, and strictly positive
elements exist by {prf:ref}`thm-lim-strictly-positive`. That the dimension function
is a weight is also classical; see (Corollary 1 to Theorem 2.2, p. 388 of {cite}`Fell1960`).
:::

:::{prf:definition} Local sections, Definition 3.2 of {cite}`LupiniPreliminary2026`
:label: def-lim-local-section

Let $A$ be a separable C*-algebra of type I and $t\in\widehat A$. A *local section*
at $t$ is a pair $(U,a)$ where $U$ is an open neighbourhood of $t$ and $a\in A_+$
satisfies $0<w_a(s)<\infty$ for all $s\in U$. Then $(U,w_a|_U)$ is a preliminary space,
and the *rank* and the *length* of the section are

$$
\operatorname{rk}(U,a)=\operatorname{rk}(U,w_a|_U),\qquad o(U,a)=o(U,w_a|_U).
$$

Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.LocalSection`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L219-L223); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.sectionRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L229-L232); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.sectionLength`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L237-L238).
:::

The next lemma replaces a local section by an element with prescribed support. It
realises the weight exactly, not merely up to pointwise domination, which matters
because ranks are not monotone in the weight ({prf:ref}`rem-lim-no-monotonicity`).

:::{prf:lemma} Hereditary realisation, Lemma 3.3 of {cite}`LupiniPreliminary2026`
:label: lem-lim-hereditary-realisation

Let $A$ be a separable C*-algebra of type I, let $(U,a)$ be a local section, and put
$B=I_U\cap\operatorname{Her}(a)$. Then $B$ is preliminary, and there is a homeomorphism
of $\widehat B$ onto $U$ under which the kernel of each irreducible representation of $B$
is the intersection with $B$ of the kernel of the corresponding point of $U$ and
$w_B=w_a|_U$. For every strictly positive element $b$ of $B$, regarded as an element of
$A$,

$$
w_b|_U=w_a|_U,\qquad w_b|_{\widehat A\setminus U}=0.
$$

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.hereditary_section`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Sections.lean#L81-L95).
:::

:::{prf:proof}

Write $I=I_U$ and let $J_a$ be the ideal generated by $a$. Since $\pi_s(a)\neq0$ for all
$s\in U$, the ideal correspondence gives $I\subseteq J_a$, and the correspondence between
hereditary subalgebras and ideals shows that $B$ is a full hereditary C*-subalgebra of
$I$ (II.5.3.5 of {cite}`Blackadar2006`). Lupini notes that $E=\overline{BI}$ is a
$B$–$I$ imprimitivity bimodule, with inner products ${}_B\langle x,y\rangle=xy^*$ and
$\langle x,y\rangle_I=x^*y$, so that $B$ and $I$ are Morita equivalent; the resulting
correspondence of irreducible representations, {prf:ref}`thm-lim-hereditary-induction`,
identifies $\widehat B$ with $\widehat I=U$.

Let $[\pi]\in U$. Every element of $\operatorname{Her}(a)$ has range in
$\overline{\pi(a)H_\pi}$. The restriction of $\pi$ to $I$ is nondegenerate, and if
$(e_i)$ is an approximate unit of $I$, then $ae_ia\in B$ and $\pi(ae_ia)\to\pi(a^2)$
strongly. Hence the essential space of $\pi|_B$ contains the range of $\pi(a)^2$, whose
closure is $\overline{\pi(a)H_\pi}$ by {prf:ref}`lem-lim-range-square`; so the essential
space of $\pi|_B$ is $\overline{\pi(a)H_\pi}$. The representation of $B$ on this space is
irreducible (II.6.1.9 of {cite}`Blackadar2006`), and its dimension is $w_a([\pi])$, which is
finite. Thus all irreducible representations of $B$ are finite-dimensional, $B$ is
preliminary (and of type I by {prf:ref}`rem-lim-class-inclusions`), and $w_B=w_a|_U$. A
strictly positive $b\in B$ has the whole essential space as its support, so
$w_b=w_a$ on $U$; outside $U$ the ideal $I$, and with it $b$, vanishes.
:::

(sec-lim-pedersen)=
## Pedersen rank and length

Applying the derivative to the dimension function gives strata on which the dimension is
locally constant. Their homogeneous pieces form an ideal filtration of a preliminary
algebra, which prepares the characterisation of preliminary algebras in
[](#sec-lim-characterisations).

:::{prf:definition} Pedersen rank and length, Definition 4.1 of {cite}`LupiniPreliminary2026`
:label: def-lim-pedersen

Let $A$ be a separable preliminary C*-algebra, so that $(\widehat A,w_A)$ is a
preliminary space. The *Pedersen length* and the *Pedersen rank* of $A$ are

$$
\ell_P(A)=o(\widehat A,w_A),\qquad\operatorname{rk}_P(A)=\operatorname{rk}(\widehat A,w_A).
$$

At a point $t\in\widehat A$ put

$$
\ell_P(t,A)=o_{w_A}(t),\qquad\operatorname{rk}_P(t,A)=\omega\,\ell_P(t,A)+w_A(t).
$$

The derivatives of $(\widehat A,w_A)$ form the *Pedersen derivative* of $A$.

Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.pedersenRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L243-L244); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.pedersenLength`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L249-L250); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.pointPedersenOrder`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L255-L256); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.pointPedersenRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L262-L263).
:::

The Pedersen invariants use the dimension function itself, not a supremum over the
element weights; {prf:ref}`ex-lim-diagonal-element` shows that the two can differ.

:::{prf:definition} Element-weight rank, Section 4.1 of {cite}`LupiniPreliminary2026`
:label: def-lim-element-weight-rank

Let $A$ be a separable C*-algebra of type I and let $a\in A_+$ have finite weight $w_a$.
The *element-weight rank* and *element-weight length* of $a$ are

$$
\operatorname{rk}(w_a)=\operatorname{rk}(X_{w_a},w_a|_{X_{w_a}}),\qquad
o(w_a)=o(X_{w_a},w_a|_{X_{w_a}}),
$$

computed on the open support $X_{w_a}$ of $w_a$.

Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.elementWeightRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L269-L269); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.elementWeightLength`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L274-L274).
:::

:::{prf:proposition} Proposition 4.2 of {cite}`LupiniPreliminary2026`
:label: prop-lim-element-hereditary

Let $A$ be a separable C*-algebra of type I and let $a\in A_+$ have finite weight $w_a$.
Then

$$
\operatorname{rk}(w_a)=\operatorname{rk}_P(\operatorname{Her}(a)),\qquad
o(w_a)=\ell_P(\operatorname{Her}(a)).
$$

If $A$ is preliminary and $h\in A$ is strictly positive, then
$\operatorname{rk}(w_h)=\operatorname{rk}_P(A)$ and $o(w_h)=\ell_P(A)$.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.elementWeight_rank_eq_hereditary`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Sections.lean#L103-L130).
:::

:::{prf:proof}

Put $U=X_{w_a}$. Every irreducible representation outside $U$ annihilates $a$ and hence
$\operatorname{Her}(a)$, so $\operatorname{Her}(a)=I_U\cap\operatorname{Her}(a)$, and
$(U,a)$ is a local section at each point of $U$. The hereditary representation
correspondence of {prf:ref}`lem-lim-hereditary-realisation` identifies
$\widehat{\operatorname{Her}(a)}$ with $X_{w_a}$ and its dimension function with $w_a$.
{prf:ref}`def-lim-pedersen` gives the first assertion. For a strictly positive
$h$ one has $\operatorname{Her}(h)=A$.
:::

:::{prf:proposition} Proposition 4.3 of {cite}`LupiniPreliminary2026`
:label: prop-lim-pedersen-locality

Let $A$ be a separable preliminary C*-algebra and $I$ an ideal of $A$. Under the
identification of the spectrum of $I$ with the open set $\widehat I\subseteq\widehat A$,
the point Pedersen orders and ranks of $I$ are the restrictions of those of $A$.
Moreover,

$$
\ell_P(I),\ \ell_P(A/I)\leq\ell_P(A),\qquad
\operatorname{rk}_P(I),\ \operatorname{rk}_P(A/I)\leq\operatorname{rk}_P(A).
$$

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.pedersen_locality`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Sections.lean#L138-L164).
:::

:::{prf:proof}

By {prf:ref}`lem-lim-spectrum-fell-space`, the spectra of $I$ and $A/I$ are the open set
$\widehat I$ and its closed complement, both Fell spaces, and restriction to an ideal and
passage to a quotient preserve the dimensions of the representations. Apply
{prf:ref}`lem-lim-locality`, its first part for $I$ and its second part for $A/I$.
:::

:::{prf:proposition} Proposition 4.4 of {cite}`LupiniPreliminary2026`
:label: prop-lim-homogeneous-filtration

Let $A$ be a separable preliminary C*-algebra, $X=\widehat A$ and $\delta=\ell_P(A)$.
There is an increasing family $(I_\alpha)_{\alpha\leq\delta}$ of ideals of $A$ with
$I_0=0$, $I_\delta=A$ and $I_\lambda=\overline{\bigcup_{\alpha<\lambda}I_\alpha}$ for limit
ordinals $\lambda\leq\delta$, such that for every $\alpha<\delta$ the spectrum of
$I_{\alpha+1}/I_\alpha$ is $\sigma_\alpha(X,w_A)$, with the same dimensions, and
$I_{\alpha+1}/I_\alpha$ is a $c_0$-direct sum of countably many homogeneous algebras.
Furthermore, $\ell_P(A)=1$ if and only if $A\neq0$ and $w_A$ is locally constant.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.homogeneous_filtration`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Sections.lean#L174-L315).
:::

:::{prf:proof}

Let $I_\alpha$ be the ideal corresponding to the open set $X\setminus\partial_\alpha X$.
At a limit ordinal these open sets are the union of the earlier ones, which corresponds
to the closure of the union of the ideals. The spectrum of $I_{\alpha+1}/I_\alpha$ is
$\sigma_\alpha X$, on which the dimension function is locally constant by
{prf:ref}`lem-lim-exhaustion`. Its level sets are therefore disjoint clopen subsets of
$\sigma_\alpha X$, countably many, and their ideals in $I_{\alpha+1}/I_\alpha$ are
homogeneous and pairwise orthogonal; by {prf:ref}`lem-lim-orthogonal-norm` the norm of a
finite sum of elements from distinct such ideals is the largest of their norms, so the
subquotient is the $c_0$-direct sum of these ideals. Finally, $\ell_P(A)=1$ means that
$X\neq\varnothing$ and $\partial_1X=\varnothing$, that is, $A\neq0$ and $w_A$ is locally
constant everywhere.
:::

(sec-lim-fell)=
## Fell rank

The Fell rank minimises the ranks of local sections near each point of the spectrum,
giving an invariant adapted to liminarity. A rank-one reduction restricts its possible
values.

:::{prf:definition} Fell rank, Definition 4.5 of {cite}`LupiniPreliminary2026`
:label: def-lim-fell-rank

Let $A$ be a separable C*-algebra of type I. For $t\in\widehat A$ put

$$
\operatorname{rk}_F(t,A)=\inf\{\operatorname{rk}(U,a):(U,a)\text{ is a local section at }t\},
\qquad
\operatorname{rk}_F(A)=\sup_{t\in\widehat A}\operatorname{rk}_F(t,A).
$$

An empty infimum is $\infty$, a symbol larger than every ordinal, and any supremum
involving $\infty$ is $\infty$. The Fell rank of the zero algebra is $0$. Since section
ranks are ordinals, nonempty infima are attained.

Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.fellRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L288-L290); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.pointFellRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L280-L283).
:::

:::{prf:definition} Fell ordinal forms, Theorem 1.3 of {cite}`LupiniPreliminary2026`
:label: def-lim-fell-forms

Let

$$
\mathcal F=\{\omega\alpha+1:\alpha<\omega_1\}\cup
\{\omega\lambda:0<\lambda<\omega_1,\ \lambda\text{ a limit ordinal}\}.
$$

Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.fellOrdinalForms`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/RealizationCore.lean#L235-L237).
:::

:::{prf:remark} Fell's condition, Section 4.2 of {cite}`LupiniPreliminary2026`
:label: rem-lim-fell-condition

A C*-algebra $A$ satisfies *Fell's condition* if every $t\in\widehat A$ has a
neighbourhood $V$ and an element $p\in A_+$ such that $\pi_s(p)$ is a rank-one projection
for every $s\in V$ (IV.1.4.17 of {cite}`Blackadar2006`). For a separable type I algebra this
is equivalent to $\operatorname{rk}_F(A)\leq1$. If $A\neq0$ and $\operatorname{rk}_F(A)\leq1$,
the attained minimum gives at each $t$ a section $(U,a)$ of rank one, so $w_a=1$ on $U$;
for $0<\varepsilon<\|\pi_t(a)\|$ the set $V=U\cap\{s:\|\pi_s(a)\|>\varepsilon\}$ is an
open neighbourhood of $t$, and for a continuous $f\colon[0,\|a\|]\to[0,1]$ with $f(0)=0$
and $f=1$ on $[\varepsilon,\|a\|]$, each $\pi_s(f(a))$ with $s\in V$ is a rank-one
projection, since the positive rank-one operator $\pi_s(a)$ has its only nonzero
eigenvalue above $\varepsilon$; the same normalisation appears in
(Remark 11 of {cite}`EndersShulman2022`). Conversely, local rank-one projections give
sections of rank one. Thus nonzero algebras satisfy Fell's condition exactly when their
Fell rank is one.

Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.FellCondition`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/FellCondition.lean#L168-L171); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.LiminaryCharacterization20261113.fellCondition_iff_fellRank_le_one`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/FellCondition.lean#L204-L254); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.LiminaryCharacterization20261113.fellCondition_iff_fellRank_eq_one`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/FellCondition.lean#L258-L263).
:::

:::{prf:proposition} Proposition 4.6 of {cite}`LupiniPreliminary2026`
:label: prop-lim-fell-locality

Let $A$ be a separable C*-algebra of type I and $I$ an ideal of $A$. Then $I$ is of
type I, and under the identification of the spectrum of $I$ with $\widehat I$ the Fell
point ranks of $I$ agree with those of $A$. If $A$ is preliminary, then

$$
\operatorname{rk}_F(t,A)\leq\operatorname{rk}_P(t,A)\quad(t\in\widehat A),\qquad
\operatorname{rk}_F(A)\leq\operatorname{rk}_P(A).
$$

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.fell_locality`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/FellLocality.lean#L316-L333).
:::

:::{prf:proof}

The ideal $I$ is of type I by {prf:ref}`rem-lim-class-inclusions`. A local section
formed in $I$ is a local section in $A$, with the same weight. Conversely, given a local
section $(U,a)$ in $A$ at a point of $\widehat I$, restrict it to the open set
$U\cap\widehat I$ and use {prf:ref}`lem-lim-hereditary-realisation`, with a strictly
positive element of the separable algebra $I_{U\cap\widehat I}\cap\operatorname{Her}(a)$
given by {prf:ref}`thm-lim-strictly-positive`, to realise the restricted weight exactly
by an element of $I$; by {prf:ref}`lem-lim-locality`, restriction to an open set does
not increase the rank. For the second assertion let $h$ be a strictly positive element
of $A$, so $w_h=w_A$ by {prf:ref}`prop-lim-representation-weights`. By
{prf:ref}`lem-lim-rank-neighbourhood` every $t$ has an open neighbourhood $U$ with
$\operatorname{rk}(U,w_A|_U)=\operatorname{rk}_P(t,A)$, and $(U,h)$ is a local section at
$t$. Taking the supremum over $t$ gives the global bound.
:::

:::{prf:lemma} Rank-one reduction, Lemma 4.7 of {cite}`LupiniPreliminary2026`
:label: lem-lim-rank-one-reduction

Let $A$ be a separable C*-algebra of type I, let $(U,a)$ be a local section at $t$, and
let $\alpha=o_{w_a|_U}(t)$. Then $\operatorname{rk}_F(t,A)\leq\omega\alpha+1$.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.rank_one_reduction`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/FellLocality.lean#L381-L461).
:::

:::{prf:proof}

By {prf:ref}`lem-lim-hereditary-realisation`, $(U,w_a|_U)$ is the dimension-weighted
spectrum of the preliminary algebra $B=I_U\cap\operatorname{Her}(a)$; we work inside $B$
and identify $\widehat B$ with $U$. Let $F=\partial_\alpha(\widehat B,w_B)$ and let $J$ be
the ideal of $B$ with spectrum $\widehat B\setminus F$, so that $F$ is the spectrum of
$B/J$.

The point $t$ lies in $\sigma_\alpha(\widehat B,w_B)$, so it has a relatively open
neighbourhood in $F$ on which the dimension is constantly $n=w_B(t)$; the corresponding
ideal of $B/J$ is $n$-homogeneous. By {prf:ref}`thm-lim-fell-local-triviality`, a
smaller open neighbourhood $V$ of $t$ in $F$ has ideal isomorphic to $C_0(V,M_n)$ (see
also (IV.1.4.14–IV.1.4.17 of {cite}`Blackadar2006`)). Multiplying a constant rank-one
projection by a nonnegative function in $C_c(V)$ that is positive at $t$ gives an
element $p\in(B/J)_+$ whose ranks on $F$ are zero or one, with rank one at $t$.

Choose a positive lift $c\in B$ of $p$ and a strictly positive element $j$ of $J$, by
{prf:ref}`thm-lim-strictly-positive`, with $j=0$ if $J=0$; put $b=c+j$. Outside $F$
the image of $j$ in each finite-dimensional irreducible representation has full support,
so $w_b=w_B$ there; on $F$ the weight $w_b$ is zero or one. Let $U_b$ be the open support
of $w_b$, which contains $t$. On the open set $U_b\setminus F$ we have $w_b=w_B$, so
{prf:ref}`lem-lim-locality`, applied first to $(U_b,w_b)$ and then to
$(\widehat B,w_B)$, gives

$$
\partial_\alpha(U_b,w_b)\cap(U_b\setminus F)=\partial_\alpha(U_b\setminus F,w_B)
=(U_b\setminus F)\cap\partial_\alpha(\widehat B,w_B)=\varnothing .
$$

Thus $\partial_\alpha(U_b,w_b)\subseteq F$, where the weight is constantly one; the next
derivative is empty and $\operatorname{rk}(U_b,w_b)\leq\omega\alpha+1$. Since $b$
vanishes outside $U$, the pair $(U_b,b)$, with $b\in B\subseteq A$, is a local section at
$t$ of rank at most $\omega\alpha+1$.
:::

:::{prf:corollary} Corollary 4.8 of {cite}`LupiniPreliminary2026`
:label: cor-lim-fell-point-form

Let $A$ be a separable C*-algebra of type I. Every Fell point rank
$\operatorname{rk}_F(t,A)$ that is an ordinal equals $\omega\alpha+1$ for some
$\alpha<\omega_1$. Every nonzero countable global Fell rank $\operatorname{rk}_F(A)$ lies
in $\mathcal F$.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.fell_point_form`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/T4.lean#L113-L131).
:::

:::{prf:proof}

Let $(U,a)$ be a local section at $t$ of rank $\operatorname{rk}_F(t,A)$. By
{prf:ref}`lem-lim-rank-neighbourhood` it may be shrunk to a section of rank
$\omega\alpha+n$, where $\alpha=o_{w_a|_U}(t)$ is countable by
{prf:ref}`lem-lim-exhaustion` and $n=w_a(t)\geq1$; by minimality this is the Fell point
rank. {prf:ref}`lem-lim-rank-one-reduction` gives a section of rank at most
$\omega\alpha+1$, so minimality forces $n=1$. For the global statement, take the supremum
of the ranks $\omega\alpha_t+1$. If the ordinals $\alpha_t$ have a maximum, this gives
the first form. Otherwise their supremum is a nonzero limit ordinal $\lambda$, countable
because the global rank is, and the supremum is $\omega\lambda$.
:::

(sec-lim-characterisations)=
## The characterisations

The ranks now translate into structural descriptions: liminary algebras are the type I
algebras of countable Fell rank, and preliminary algebras are those with a continuous
filtration whose layers are countable direct sums of homogeneous algebras. Compactness
of the spectrum restricts the possible values, and bounds on the Fell rank cut out
ideals that locate the largest liminary ideal.

:::{prf:definition} Fell level sets, proof of Theorem 5.1 and Proposition 5.5 of {cite}`LupiniPreliminary2026`
:label: def-lim-fell-level-sets

Let $A$ be a separable C*-algebra of type I and $\gamma<\omega_1$. Put
$F_\gamma(A)=\{t\in\widehat A:\operatorname{rk}_F(t,A)\leq\gamma\}$ and
$I_\gamma(A)=I_{F_\gamma(A)}$.

Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.fellLevelSet`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L296-L300); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.fellLevelIdeal`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Spectra.lean#L305-L308).
:::

:::{prf:theorem} Theorem 5.1 of {cite}`LupiniPreliminary2026`
:label: thm-lim-liminary-tfae

For a separable C*-algebra $A$ of type I the following are equivalent:

- (1) $A$ is liminary;

- (2) every point of $\widehat A$ admits a local section;

- (3) $\operatorname{rk}_F(A)<\omega_1$.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.ccr_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/T5.lean#L22-L33).
:::

:::{prf:proof}

Suppose that $A$ is liminary and fix $t\in\widehat A$. Then $\pi_t(A)=\mathcal K(H_t)$,
and a rank-one projection in it lifts to some $z\in A_+$. Let $f$ be a continuous
nonnegative function vanishing on $[0,1/2]$ with $f(1)=1$. Every $\pi_s(z)$ is compact,
and $\pi_s(f(z))$ has finite rank: with $g(x)=\min\{1,2|x|\}$ the operator
$g(\pi_s(z))$ is compact and $g(\pi_s(z))\pi_s(f(z))=\pi_s(f(z))$, so
{prf:ref}`lem-lim-compact-fixed-range` applies. At $t$ the operator $\pi_t(f(z))$ is a
rank-one projection, so the open support of $w_{f(z)}$ together with $f(z)$ is a local
section at $t$. This proves (1)$\Rightarrow$(2).

Conversely, a local section $(U,a)$ gives the full hereditary preliminary subalgebra
$B=I_U\cap\operatorname{Her}(a)$ of {prf:ref}`lem-lim-hereditary-realisation`. In each
irreducible representation of $I_U$ the essential space of $B$ is finite-dimensional,
so the image of $B$ consists of finite-rank operators; since $B$ generates $I_U$ as an
ideal, the image of $I_U$ consists of compact operators, and $I_U$ is liminary. If such
neighbourhoods $U$ cover $\widehat A$, the corresponding ideals generate $A$, and every
irreducible representation of $A$, mapping each of these ideals into the compact
operators, maps $A$ into them. This proves (2)$\Rightarrow$(1).

For $\gamma<\omega_1$ the set $F_\gamma(A)$ is open: a section witnessing
$\operatorname{rk}_F(t,A)\leq\gamma$ is a section at every point of its domain, with the
same rank bound. Under (2) every Fell point rank is a countable ordinal by
{prf:ref}`lem-lim-exhaustion`, so these sets cover $\widehat A$. Second countability
gives a countable subcover $(F_{\gamma_i}(A))_i$, and for the countable ordinal
$\gamma=\sup_i\gamma_i$ we get $\operatorname{rk}_F(A)\leq\gamma$. Finally (3) implies (2)
by the definition of the Fell rank.
:::

:::{prf:theorem} Theorem 1.1 of {cite}`LupiniPreliminary2026`
:label: thm-lim-liminary-countable-fell

A separable C*-algebra $A$ of type I is liminary if and only if $\operatorname{rk}_F(A)$
is a countable ordinal.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.intro_ccr`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/T1.lean#L19-L30).
:::

:::{prf:proof}

This is the equivalence of (1) and (3) in {prf:ref}`thm-lim-liminary-tfae`.
:::

:::{prf:theorem} Theorem 5.2 of {cite}`LupiniPreliminary2026`
:label: thm-lim-preliminary-filtration

For a separable C*-algebra $A$ the following are equivalent:

- (1) $A$ is preliminary;

- (2) there are a countable ordinal $\delta$ and an increasing family
$(I_\alpha)_{\alpha\leq\delta}$ of ideals of $A$ with

$$
I_0=0,\qquad I_\delta=A,\qquad
I_\lambda=\overline{\bigcup_{\alpha<\lambda}I_\alpha}\quad(\lambda\leq\delta\text{ a limit}),
$$

such that each $I_{\alpha+1}/I_\alpha$ is a $c_0$-direct sum of countably many
$n$-homogeneous algebras with finite $n\geq1$, allowed to vary between summands.

When these conditions hold, the Pedersen length and the Pedersen rank of $A$ are
countable, the Pedersen derivative supplies a filtration as in (2) with
$\delta=\ell_P(A)$, and

$$
\ell_P(A)=\min\{\delta<\omega_1:\text{a filtration as in (2) exists}\}.
$$

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.preliminary_iff_filtration`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/T6.lean#L456-L489).
:::

:::{prf:proof}

If $A$ is preliminary, then $A$ is of type I by {prf:ref}`rem-lim-class-inclusions`,
$(\widehat A,w_A)$ is a preliminary space by
{prf:ref}`prop-lim-representation-weights`, and {prf:ref}`lem-lim-exhaustion`
gives countable Pedersen length and rank; {prf:ref}`prop-lim-homogeneous-filtration`
supplies the filtration.

Conversely, suppose that a filtration as in (2) exists and let $\pi$ be an irreducible
representation of $A$. There is a least $\beta\leq\delta$ with $\pi(I_\beta)\neq0$. It is
not $0$, and it is not a limit ordinal, since continuity of the chain would make $\pi$
vanish on $I_\beta$ if it vanished on all earlier ideals; so $\beta=\alpha+1$. The
restriction of $\pi$ to $I_{\alpha+1}$ is irreducible and nondegenerate on the same
Hilbert space (II.6.1.6–II.6.1.9 of {cite}`Blackadar2006`) and vanishes on $I_\alpha$, so it
induces an irreducible representation of $I_{\alpha+1}/I_\alpha$. An irreducible
representation of a $c_0$-direct sum is nonzero on exactly one summand, which is
$n$-homogeneous for some finite $n$; hence $\dim H_\pi=n<\infty$, and $A$ is preliminary.

For the minimality, put $X=\widehat A$ and let $U_\alpha\subseteq X$ be the open set
corresponding to $I_\alpha$, for a filtration as in (2). We show by induction that
$\partial_\alpha(X,w_A)\subseteq X\setminus U_\alpha$ for $\alpha\leq\delta$. This is clear
for $\alpha=0$. For the successor step, $U_{\alpha+1}\setminus U_\alpha$ is open in
$X\setminus U_\alpha$ and has locally constant dimension function, because its algebra
$I_{\alpha+1}/I_\alpha$ is a direct sum of homogeneous algebras. By the induction
hypothesis, every point of $\partial_\alpha(X,w_A)$ in this layer is a point of local
constancy of the restricted weight, and so it is removed at the next derivative. At a
limit $\lambda$, continuity of the chain gives $U_\lambda=\bigcup_{\alpha<\lambda}U_\alpha$,
and intersecting the earlier inclusions proves the claim. Since $U_\delta=X$, we get
$\ell_P(A)\leq\delta$, and the filtration given by the Pedersen derivative attains
equality.
:::

:::{prf:remark} Remark 5.3 of {cite}`LupiniPreliminary2026`
:label: rem-lim-pedersen-infinity

The Pedersen invariants are defined here for preliminary algebras. Extending them to
algebras of type I by assigning the value $\infty$ when $w_A$ is not finite makes
countability of either invariant equivalent to preliminarity.

Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.extendedPedersenLength`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/FellCondition.lean#L269-L272); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.extendedPedersenRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/FellCondition.lean#L276-L279); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.extendedPedersen_countable_iff_preliminary`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/FellCondition.lean#L285-L295).
:::

For an arbitrary separable C*-algebra, {prf:ref}`thm-lim-liminary-tfae` therefore
says that it is liminary exactly when it is of type I and has countable Fell rank, while
{prf:ref}`thm-lim-preliminary-filtration` characterises preliminarity directly by a
continuous ideal filtration.

:::{prf:proposition} Compact spectra, Proposition 5.4 of {cite}`LupiniPreliminary2026`
:label: prop-lim-compact-spectrum

Let $A\neq0$ be a separable C*-algebra with compact primitive ideal space.

- (1) If $A$ is preliminary, then for some countable ordinal $\alpha$ and some
integer $d\geq1$,

$$
\ell_P(A)=\alpha+1,\qquad\operatorname{rk}_P(A)=\omega\alpha+d;
$$

the last Pedersen derivative $\partial_\alpha(\widehat A,w_A)$ is compact, and $d$ is the
largest dimension of an irreducible representation in it.

- (2) If $A$ is liminary, then $A$ is of type I, its global Fell rank is attained at
a point, that is, $\operatorname{rk}_F(A)=\operatorname{rk}_F(t,A)$ for some
$t\in\widehat A$, and $\operatorname{rk}_F(A)=\omega\beta+1$ for some countable ordinal
$\beta$.

In particular, these conclusions hold for nonzero separable unital C*-algebras.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.compact_spectrum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/CompactSpectrum.lean#L166-L195).
:::

:::{prf:proof}

For (1), let $\delta=\ell_P(A)$, countable by {prf:ref}`lem-lim-exhaustion`. If $\delta$
were a limit ordinal, the nonempty closed sets $\partial_\gamma\widehat A$, $\gamma<\delta$,
would have the finite intersection property in the compact space $\widehat A$, and their
intersection $\partial_\delta\widehat A$ could not be empty. Since $A\neq0$, therefore
$\delta=\alpha+1$. The last derivative $F=\partial_\alpha\widehat A$ is nonempty and
compact, and its dimension function is locally constant, so its disjoint open level sets
have a finite subcover; thus the dimension on $F$ has a finite maximum $d$, and
{prf:ref}`lem-lim-last-stratum` gives the rank formula.

For (2), $A$ is of type I by {prf:ref}`rem-lim-class-inclusions`, and
{prf:ref}`thm-lim-liminary-tfae` makes every Fell point rank countable. For each $t$
choose a section $(U_t,a_t)$ with $\operatorname{rk}(U_t,a_t)=\operatorname{rk}_F(t,A)$;
then every $s\in U_t$ satisfies $\operatorname{rk}_F(s,A)\leq\operatorname{rk}_F(t,A)$.
Compactness gives a finite subcover $U_{t_1},\ldots,U_{t_k}$, whence
$\operatorname{rk}_F(A)=\max_i\operatorname{rk}_F(t_i,A)$, and
{prf:ref}`cor-lim-fell-point-form` gives the form $\omega\beta+1$. The primitive
ideal space of a unital C*-algebra is compact (II.6.5.7 of {cite}`Blackadar2006`).
:::

The existence of a largest liminary ideal is classical (IV.1.3.9 of {cite}`Blackadar2006`); the
next proposition describes it by bounds on the Fell rank.

:::{prf:proposition} Proposition 5.5 of {cite}`LupiniPreliminary2026`
:label: prop-lim-fell-ideals

Let $A$ be a separable C*-algebra of type I and $\gamma<\omega_1$. The set $F_\gamma(A)$
is open, and $I_\gamma(A)$ is the largest ideal of $A$ of Fell rank at most $\gamma$. It
is the closed ideal generated by the positive elements $b$ with finite weight $w_b$ and
$\operatorname{rk}(w_b)\leq\gamma$. The closed ideal generated by all $I_\gamma(A)$,
$\gamma<\omega_1$, is the largest liminary ideal of $A$.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.fell_ideals`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/CompactSpectrum.lean#L427-L480).
:::

:::{prf:proof}

The set $F_\gamma(A)$ is open by the argument in the proof of
{prf:ref}`thm-lim-liminary-tfae`. By {prf:ref}`prop-lim-fell-locality`, ideals
of $A$ are of type I and their Fell point ranks are those of $A$, so an ideal has Fell
rank at most $\gamma$ exactly when its spectrum lies in $F_\gamma(A)$; this proves the
first assertion. A positive element $b$ with finite weight and
$\operatorname{rk}(w_b)\leq\gamma$ gives a section at every point of its open support,
which therefore lies in $F_\gamma(A)$, so $b\in I_\gamma(A)$. Conversely, by
{prf:ref}`lem-lim-hereditary-realisation` a section of rank at most $\gamma$ can be
replaced by an element whose support and weight are exactly those of the section, and
the supports of these elements cover $F_\gamma(A)$.

Each $I_\gamma(A)$ is liminary by {prf:ref}`thm-lim-liminary-tfae`, and a closed sum of
liminary ideals is liminary by the representation argument in that proof. Every liminary
ideal has countable Fell rank by the same theorem, and so lies in some $I_\gamma(A)$ by
the first assertion.
:::

(sec-lim-finite)=
## Finite Pedersen rank

A bound on the dimensions of irreducible representations does not prevent dimension
drops, and the ranks of individual elements can behave differently from the dimension
function. The finite-rank criterion and the examples below separate these phenomena.

:::{prf:proposition} Proposition 6.1 of {cite}`LupiniPreliminary2026`
:label: prop-lim-finite-pedersen

Let $A$ be a nonzero separable preliminary C*-algebra and $n\geq1$. Then
$\operatorname{rk}_P(A)\leq n$ if and only if $\ell_P(A)=1$ and $\dim\pi\leq n$ for every
irreducible representation $\pi$ of $A$. These conditions are also equivalent to a
decomposition

$$
A\cong\bigoplus_{d=1}^nA_d,\qquad A_d=0\text{ or }A_d\text{ is }d\text{-homogeneous}.
$$

In particular, nonzero commutative separable C*-algebras have Pedersen rank one. If all
irreducible representations of $A$ have dimension at most $n$, then

$$
\ell_P(A)\leq n,\qquad\operatorname{rk}_P(A)\leq\omega(n-1)+1.
$$

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.finite_pedersen`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/FiniteRanks.lean#L353-L394).
:::

:::{prf:proof}

{prf:ref}`prop-lim-finite-range`, applied to $w_A$, shows that
$\operatorname{rk}_P(A)\leq n$ if and only if $w_A$ is locally constant and bounded by
$n$, which by {prf:ref}`prop-lim-homogeneous-filtration` is the first equivalence.
If $w_A$ is locally constant and bounded by $n$, its level sets
$X_d=\{t:w_A(t)=d\}$, $1\leq d\leq n$, are disjoint clopen subsets covering
$\widehat A$. Their ideals $A_d$ are pairwise orthogonal, each nonzero $A_d$ is
$d$-homogeneous, and by {prf:ref}`lem-lim-orthogonal-norm` they give the stated finite
direct sum. Conversely, such a decomposition makes $w_A$ locally constant and bounded by
$n$. Irreducible representations of commutative algebras are one-dimensional, so
$w_A=1$. For the last bounds apply {prf:ref}`prop-lim-finite-range` to the list
$1,\ldots,n$, allowing unused values.
:::

:::{prf:theorem} Theorem 1.2 of {cite}`LupiniPreliminary2026`
:label: thm-lim-finite-pedersen-intro

Let $A$ be a nonzero separable preliminary C*-algebra and $n\geq1$. Then
$\operatorname{rk}_P(A)\leq n$ if and only if the dimension function $w_A$ is locally
constant and bounded by $n$.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.intro_finite`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/T2.lean#L21-L35).
:::

:::{prf:proof}

By {prf:ref}`prop-lim-finite-pedersen`, $\operatorname{rk}_P(A)\leq n$ if and only
if $\ell_P(A)=1$ and $w_A\leq n$, and by {prf:ref}`prop-lim-homogeneous-filtration`,
for nonzero $A$, $\ell_P(A)=1$ if and only if $w_A$ is locally constant.
:::

Equivalently, $A$ is a finite direct sum of homogeneous algebras of dimensions at most
$n$. This is stronger than $n$-subhomogeneity in the classical sense, which only bounds
the dimensions of irreducible representations by $n$ (IV.1.4.1 of {cite}`Blackadar2006`).

:::{prf:example} Example 6.2 of {cite}`LupiniPreliminary2026`
:label: ex-lim-diagonal-element

Let $X=\{0\}\cup\{1/n:n\geq1\}$ and $A=C(X,M_2)$. Its dimension function is constantly
$2$, so

$$
\ell_P(A)=1,\qquad\operatorname{rk}_P(A)=2,\qquad\operatorname{rk}_F(A)=1.
$$

For $a(t)=\operatorname{diag}(1,t)$, however, $w_a(0)=1$ and $w_a(1/n)=2$; the first
derivative of $(X,w_a)$ is $\{0\}$ and the second is empty, so $o(w_a)=2$ and
$\operatorname{rk}(w_a)=\omega+1$. Accordingly, $\operatorname{Her}(a)$ has Pedersen length
$2$ and Pedersen rank $\omega+1$
({prf:ref}`prop-lim-element-hereditary`). This distinguishes the Pedersen rank from
element-weight ranks, and shows that a hereditary subalgebra can have larger Pedersen
rank than its ambient algebra.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.sequenceMatrices_ranks`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Examples.lean#L152-L185); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.elementWeight_sequenceDiagonal`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Examples.lean#L128-L143); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.sequenceDiagonal_ranks`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Examples.lean#L190-L212).
:::

:::{prf:example} Example 6.3 of {cite}`LupiniPreliminary2026`
:label: ex-lim-scalar-drop

For the same $X$ let $B=\{f\in C(X,M_2):f(0)\in\mathbb C1_2\}$. Its irreducible
representations are the two-dimensional evaluations at the points $1/n$ and the scalar
character at $0$, and its spectrum is $X$: the central scalar functions separate these
points, and the ideal of functions vanishing at $0$ is $\bigoplus_nM_2$. Thus

$$
\ell_P(B)=2,\qquad\operatorname{rk}_P(B)=\omega+1.
$$

This unital algebra is $2$-subhomogeneous in the classical sense. Its Fell rank is also
$\omega+1$: a positive element that is nonzero at $0$ is invertible in all sufficiently
late matrix fibres, so its weight there is $2$, while its weight at $0$ is $1$; each
isolated point admits a section of rank one.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.scalarLimitSpectrum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Examples.lean#L470-L471); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.dimensionWeight_scalarLimit`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Examples.lean#L475-L483); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.scalarLimit_pedersen`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Examples.lean#L490-L494); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.scalarLimit_fellRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Examples.lean#L585-L658).
:::

:::{prf:remark} Remark 6.4 of {cite}`LupiniPreliminary2026`
:label: rem-lim-product

The inequality $\operatorname{rk}(w_{bc})\leq\min\{\operatorname{rk}(w_b),\operatorname{rk}(w_c)\}$
can fail for commuting positive elements $b$ and $c$ with finite weights. In
{prf:ref}`ex-lim-diagonal-element`, take $b=a$ and $c=1$; then
$\operatorname{rk}(w_{bc})=\omega+1>2=\operatorname{rk}(w_c)$.
{prf:ref}`prop-lim-element-hereditary` compares an element only with the hereditary
algebra it generates.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.exists_rank_mul_gt_min`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Examples.lean#L218-L257).
:::

(sec-lim-realisations)=
## Realising the possible ranks

Having restricted the possible values, we construct algebras that attain them. Countable
direct sums and matrix amplification are the elementary operations, and scalar
unitisation creates the successive derivative stages. A final construction separates the
Pedersen rank from the Fell rank by keeping local rank-one sections available.

:::{prf:lemma} Lemma 7.1 of {cite}`LupiniPreliminary2026`
:label: lem-lim-sums-amplification

Let $(A_i)_{i\in N}$ be a countable family of separable preliminary C*-algebras. Then

$$
\ell_P\Big(\bigoplus_iA_i\Big)=\sup_i\ell_P(A_i),\qquad
\operatorname{rk}_P\Big(\bigoplus_iA_i\Big)=\sup_i\operatorname{rk}_P(A_i),\qquad
\operatorname{rk}_F\Big(\bigoplus_iA_i\Big)=\sup_i\operatorname{rk}_F(A_i).
$$

Let $A$ be a separable preliminary C*-algebra and $d\geq1$. Matrix amplification
preserves the Pedersen derivative, under the canonical homeomorphism of the spectra of
$M_d(A)$ and $A$, and the Pedersen length. If $\ell_P(A)=\alpha+1$ and the largest
dimension on the last stratum $\sigma_\alpha(\widehat A,w_A)$ is $m<\infty$, then

$$
\operatorname{rk}_P(M_d(A))=\omega\alpha+dm .
$$

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.sums_and_amplification`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/NonunitalMatrixSpectrum.lean#L635-L685).
:::

:::{prf:proof}

The spectrum of a $c_0$-direct sum is the disjoint union of the spectra of the summands,
each clopen, with the same dimensions; each summand is an ideal of the sum. Apply
{prf:ref}`lem-lim-locality` for the first two equalities and
{prf:ref}`prop-lim-fell-locality` for the third. Matrix amplification multiplies
the dimension function by $d$. This injective transformation of the values preserves all
loci of local constancy and hence all derivatives, and
{prf:ref}`lem-lim-last-stratum` gives the rank.
:::

:::{prf:definition} Realisation algebras, Section 7.2, equations (6) and (7) of {cite}`LupiniPreliminary2026`
:label: def-lim-realisation-algebras

For each ordinal $0<\alpha<\omega_1$ choose a nondecreasing sequence
$(\beta_n)_{n\geq1}=(\beta_n(\alpha))_{n\geq1}$ of ordinals $\beta_n<\alpha$ with

$$
\sup_n(\beta_n+1)=\alpha;
$$

for $\alpha=\beta+1$ one may take the constant sequence $\beta_n=\beta$, and for limit
$\alpha$ a cofinal sequence. Define unital C*-algebras by recursion on $\alpha<\omega_1$:

$$
A_0=\mathbb C,\qquad D_n=M_2(A_{\beta_n}),\qquad
A_\alpha=\Big(\bigoplus_{n\geq1}D_n\Big)^\sim\quad(\alpha>0).
$$

For $\alpha>0$ let $\infty_\alpha$ be the quotient character of $A_\alpha$, and let
$\infty_0$ be the unique character of $A_0=\mathbb C$.

Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.realizationAlgebra`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/RealizationCore.lean#L101-L104); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.CofinalChoice`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/RealizationCore.lean#L73-L79); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.distinguishedPoint`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/RealizationCore.lean#L186-L189).
:::

:::{prf:lemma} Lemma 7.2 of {cite}`LupiniPreliminary2026`
:label: lem-lim-unitisation-spectrum

Let $(D_n)_{n\geq1}$ be nonzero separable unital preliminary C*-algebras with compact
Hausdorff spectra $X_n$. Then the spectrum of $(\bigoplus_nD_n)^\sim$ is homeomorphic to
the one-point compactification

$$
X=\{\infty\}\cup\bigsqcup_nX_n,
$$

with the quotient character corresponding to $\infty$. The dimension at $\infty$ is $1$,
on $X_n$ it is the dimension function of $D_n$, and every neighbourhood of $\infty$
contains all but finitely many of the sets $X_n$.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.unitization_spectrum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/Realization.lean#L22-L69).
:::

:::{prf:proof}

An irreducible representation either annihilates the direct-sum ideal, and is then the
quotient character, or restricts nontrivially to exactly one summand and is the unital
extension of one of its irreducible representations. Each $X_n$ is compact and clopen.
Elements have components $\lambda1_{D_n}+x_n$ with $\|x_n\|\to0$; if $\lambda\neq0$,
these components are invertible for all sufficiently large $n$. Hence basic open
neighbourhoods of the quotient character contain all sufficiently late whole components.
Conversely, the complement of a finite union of components is open, as one sees using
the sum of their central unit projections. Together with the topologies of the
components, these are exactly the neighbourhoods of the one-point compactification.
:::

:::{prf:theorem} Theorem 7.3 of {cite}`LupiniPreliminary2026`
:label: thm-lim-successor-realisation

For each $\alpha<\omega_1$, the algebra $A_\alpha$ is a separable unital preliminary AF
algebra with countable compact Hausdorff spectrum, and

$$
\ell_P(A_\alpha)=\alpha+1,\qquad
\operatorname{rk}_P(A_\alpha)=\operatorname{rk}_F(A_\alpha)=\omega\alpha+1.
$$

Moreover $\partial_\alpha(\widehat{A_\alpha},w_{A_\alpha})=\{\infty_\alpha\}$; the
distinguished character $\infty_\alpha$ has point Pedersen order $\alpha$ and Fell rank
$\omega\alpha+1$. These algebras are scattered.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.successor_realization`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/T7.lean#L29-L155).
:::

:::{prf:proof}

We use transfinite induction on $\alpha$, including the identity
$\partial_\alpha(\widehat{A_\alpha},w_{A_\alpha})=\{\infty_\alpha\}$ in the induction
hypothesis. The assertions for $A_0=\mathbb C$ are immediate. Matrix amplification,
countable direct sums and scalar unitisation preserve AF algebras, and
{prf:ref}`lem-lim-unitisation-spectrum` gives preliminarity and the description of the
spectrum at the next stage; this compact, second countable Hausdorff spectrum is
metrisable, and it is countable as a countable union of countable sets.

For scatteredness, let $h$ be a self-adjoint element of a unital C*-algebra. Every
$\lambda$ in the spectrum of $h$ is an eigenvalue in some irreducible representation:
extend evaluation at $\lambda$ on $C^*(1,h)$ to a pure state and take its irreducible GNS
representation, whose cyclic vector is a $\lambda$-eigenvector because the state vanishes
on $(h-\lambda1)^2$. Since representations preserve inverses, the spectrum of $h$ is the
union of the spectra of its irreducible images, which here is a countable union of finite
sets. By {prf:ref}`thm-lim-scattered-criterion` the algebras $A_\alpha$ are scattered.

Now let $\alpha>0$, $X=\widehat{A_\alpha}$ and $X_n=\widehat{D_n}$. The dimension
function on $X_n$ is twice that of $\widehat{A_{\beta_n}}$, so by induction and
{prf:ref}`lem-lim-sums-amplification` its length is $\beta_n+1$ and its last stratum is
the single distinguished point, now of dimension $2$. By {prf:ref}`lem-lim-locality`,
$\partial_\gamma X\cap X_n=\partial_\gamma X_n$. For $\gamma<\alpha$, infinitely many of
these component derivatives are nonempty, by the choice of $(\beta_n)$ and its
monotonicity, and all their dimensions are at least $2$. Every neighbourhood of
$\infty_\alpha$ contains all but finitely many components, so the dimension function,
which takes the value $1$ at $\infty_\alpha$, is not locally constant there on
$\partial_\gamma X$. By induction the point $\infty_\alpha$ survives through stage
$\alpha$, at which all the component derivatives are empty:

$$
\partial_\alpha X=\{\infty_\alpha\},\qquad\partial_{\alpha+1}X=\varnothing .
$$

This proves the formulas for the length and the Pedersen rank.

For the Fell rank, let $(U,a)$ be any local section at $\infty_\alpha$. The components of
$a$ are $\lambda1_{D_n}+x_n$ with $\lambda>0$ and $\|x_n\|\to0$, so they are positive and
invertible for all sufficiently large $n$. Hence there is a neighbourhood $V\subseteq U$
consisting of $\infty_\alpha$ and all sufficiently late whole components, on which
$w_a=w_{A_\alpha}$. By {prf:ref}`lem-lim-locality`,

$$
\operatorname{rk}(U,a)\geq\operatorname{rk}(V,a)\geq
\operatorname{rk}_{w_{A_\alpha}|_V}(\infty_\alpha)=\omega\alpha+1 .
$$

This holds for every section, and the upper bound follows from
$\operatorname{rk}_F(A_\alpha)\leq\operatorname{rk}_P(A_\alpha)$
({prf:ref}`prop-lim-fell-locality`).
:::

:::{prf:corollary} Corollary 7.4 of {cite}`LupiniPreliminary2026`
:label: cor-lim-all-pedersen

Every nonzero countable ordinal is the Pedersen rank of a separable preliminary AF
algebra with countable Hausdorff spectrum. Every nonzero countable successor ordinal is
also the Pedersen length of a unital such algebra, and every nonzero countable limit
ordinal is the Pedersen length of a countable direct sum of such algebras.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.all_pedersen_ranks`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/T8.lean#L21-L34).
:::

:::{prf:proof}

Write a countable successor ordinal as $\eta=\omega\alpha+d$ with $1\leq d<\omega$. The
algebra $M_d(A_\alpha)$ has largest dimension $d$ on its last stratum, so its Pedersen
rank is $\eta$ by {prf:ref}`thm-lim-successor-realisation` and
{prf:ref}`lem-lim-sums-amplification`. For a nonzero countable limit ordinal $\eta$,
choose successor ordinals $\eta_n<\eta$ cofinal in it, realise each as above and take
the direct sum, whose rank is $\eta$ by {prf:ref}`lem-lim-sums-amplification`. The same
direct-sum argument applies to the lengths $\ell_P(A_\alpha)=\alpha+1$.
:::

:::{prf:corollary} Corollary 7.5 of {cite}`LupiniPreliminary2026`
:label: cor-lim-all-fell

The nonzero countable Fell ranks of separable C*-algebras of type I are exactly the
elements of $\mathcal F$, and each of them is the Fell rank of a separable preliminary AF
algebra with countable Hausdorff spectrum.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.all_fell_ranks`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/T9.lean#L99-L115).
:::

:::{prf:proof}

{prf:ref}`cor-lim-fell-point-form` gives the restriction, and
{prf:ref}`thm-lim-successor-realisation` realises $\omega\alpha+1$. For a nonzero
countable limit ordinal $\lambda$, choose $\alpha_n<\lambda$ cofinal in it; by
{prf:ref}`lem-lim-sums-amplification` the direct sum $\bigoplus_nA_{\alpha_n}$ has Fell
rank $\sup_n(\omega\alpha_n+1)=\omega\lambda$.
:::

:::{prf:corollary} Unital realisations, Corollary 7.6 of {cite}`LupiniPreliminary2026`
:label: cor-lim-unital-realisations

Among nonzero separable unital preliminary C*-algebras, the possible Pedersen lengths and
the possible Pedersen ranks are exactly the nonzero countable successor ordinals. Among
nonzero separable unital liminary C*-algebras, the possible Fell ranks are exactly the
ordinals $\omega\alpha+1$ with $\alpha<\omega_1$. Every one of these values is realised by
a unital preliminary AF algebra with countable compact Hausdorff spectrum.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.unital_realizations`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/T10.lean#L34-L104).
:::

:::{prf:proof}

{prf:ref}`prop-lim-compact-spectrum` proves the restrictions. For each
$\alpha<\omega_1$, {prf:ref}`thm-lim-successor-realisation` gives the length $\alpha+1$
and the Fell rank $\omega\alpha+1$ on $A_\alpha$, which is liminary by
{prf:ref}`rem-lim-class-inclusions`. Every nonzero countable successor ordinal is
$\omega\alpha+d$ with $1\leq d<\omega$, and is the Pedersen rank of $M_d(A_\alpha)$ by
{prf:ref}`lem-lim-sums-amplification`. These examples remain unital preliminary AF
algebras with the asserted spectra.
:::

:::{prf:theorem} Theorem 1.3 of {cite}`LupiniPreliminary2026`
:label: thm-lim-realisation-intro

Every nonzero countable ordinal is the Pedersen rank of a separable preliminary AF
algebra. The nonzero countable Fell ranks of separable C*-algebras of type I are exactly
the elements of

$$
\mathcal F=\{\omega\alpha+1:\alpha<\omega_1\}\cup
\{\omega\lambda:0<\lambda<\omega_1,\ \lambda\text{ a limit ordinal}\},
$$

and all of them occur on separable preliminary AF algebras with countable Hausdorff
spectrum. For every $\alpha<\omega_1$ there is a unital such algebra $A$ with
$\ell_P(A)=\alpha+1$ and $\operatorname{rk}_P(A)=\operatorname{rk}_F(A)=\omega\alpha+1$.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.intro_realization`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/T3.lean#L18-L40).
:::

:::{prf:proof}

The three assertions are {prf:ref}`cor-lim-all-pedersen`,
{prf:ref}`cor-lim-all-fell` and {prf:ref}`thm-lim-successor-realisation`, applied
to the algebras $A_\alpha$ built from one choice of the sequences $(\beta_n(\alpha))$.
:::

The construction starts with $\mathbb C$ and iterates scalar unitisation of countable
direct sums of matrix amplifications; a distinguished character survives to the
prescribed derivative stage and forces the required Fell rank. In these examples the two
ranks often coincide. The last construction separates them, by realising a prescribed
dimension function in a hereditary subalgebra of a continuous field of compact
operators: local rank-one sections keep the Fell rank equal to one, while the dimension
derivative can have arbitrarily large countable rank.

:::{prf:proposition} Proposition 7.7 of {cite}`LupiniPreliminary2026`
:label: prop-lim-fell-one-realisation

Let $X$ be a nonempty locally compact, second countable Hausdorff space and let
$w\colon X\to\{1,2,\ldots\}$ be lower semicontinuous. Let $\mathcal K$ be the compact
operators on $\ell^2$. There is a preliminary hereditary C*-subalgebra $B$ of
$C_0(X,\mathcal K)$ with spectrum homeomorphic to $X$, dimension function $w$ and Fell
rank one. If $X$ is zero-dimensional, that is, has a base of clopen sets, then $B$ is AF.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.fell_one_realization`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/FellOneRealization.lean#L314-L332).
:::

:::{prf:proof}

The compact operators form a C*-algebra because adjoints of compact operators are compact
({prf:ref}`lem-lim-adjoint-compact`). For $k\geq1$ let $U_k=\{x:w(x)\geq k\}$, an open set.
Choose $f_k\in C_0(X)_+$ positive exactly on $U_k$ with $\|f_k\|\leq2^{-k}$; such
functions exist because $U_k$ is locally compact and second countable: take a strictly
positive function in $C_0(U_k)$ and extend it by zero. The diagonal field

$$
a(x)=\operatorname{diag}(f_1(x),f_2(x),\ldots)
$$

belongs to $C_0(X,\mathcal K)$, since its finite diagonal truncations converge
uniformly, and has rank $w(x)$ at $x$. Let $B=\operatorname{Her}(a)$. The hereditary
representation correspondence ({prf:ref}`thm-lim-hereditary-induction`, as in the
proof of {prf:ref}`lem-lim-hereditary-realisation`) identifies the spectrum of $B$ with
$X$ and its dimension function with $w$.

At $x_0\in X$ choose a constant vector $v$ with $a(x_0)v\neq0$ and a function
$\varphi\in C_c(X)_+$ that is positive at $x_0$. The element
$b(x)=\varphi(x)\,a(x)\theta_{v,v}a(x)$ belongs to $B$ and has rank one on an open
neighbourhood of $x_0$. Thus every point has Fell rank one.

Suppose now that $X$ is zero-dimensional, and let $(e_{ij})$ be the standard matrix
units of $\mathcal K$. First,

$$
B=\overline{\operatorname{span}}\{ge_{ij}:g\in C_c(U_{\max(i,j)}),\ i,j\geq1\}.
$$

For such $g$, both $f_i$ and $f_j$ are positive and bounded away from zero on its compact
support, so dividing $g$ by $f_if_j$ expresses $ge_{ij}$ as $aca$ for a compactly
supported matrix field $c$. Conversely, for $c\in C_0(X,\mathcal K)$ the finite diagonal
truncations of $a$ converge in norm, the coefficients of the corresponding truncations of
$aca$ lie in $C_0(U_{\max(i,j)})$, and compactly supported functions are dense there.

Given finitely many fields from the displayed span, approximate all their coefficients
by functions constant on finitely many compact open sets, with each support contained in
the prescribed $U_{\max(i,j)}$. Take a common finite refinement $V_1,\ldots,V_s$ of these
sets by disjoint compact open sets. For each cell $V_l$ on which some coefficient is
nonzero let $n_l$ be the largest matrix index occurring there; the nesting of the sets
$U_k$ gives $V_l\subseteq U_{n_l}$, so all the approximants lie in the finite-dimensional
C*-subalgebra

$$
\bigoplus_{l=1}^s\{1_{V_l}T:T\in M_{n_l}(\mathbb C)\}\subseteq B .
$$

Choosing the coefficient errors small enough gives a simultaneous norm approximation of
the original fields, so $B$ is AF in the sense of
{prf:ref}`def-lim-constructions`; being separable, it is the closure of an
increasing sequence of finite-dimensional C*-subalgebras (II.8.3.24 of {cite}`Blackadar2006`).
:::

:::{prf:corollary} Corollary 7.8 of {cite}`LupiniPreliminary2026`
:label: cor-lim-independent-pedersen

Every nonzero countable ordinal is the Pedersen rank of a separable preliminary AF
algebra of Fell rank one. These algebras can be chosen with countable Hausdorff
spectrum.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.independent_pedersen`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/T11.lean#L21-L94).
:::

:::{prf:proof}

The spectra of the algebras in {prf:ref}`cor-lim-all-pedersen` are countable,
locally compact, second countable Hausdorff spaces, and they are zero-dimensional: their
components are clopen, the distinguished point has a base of clopen complements of finite
unions of compact components, and induction proves the assertion for $A_\alpha$; matrix
amplification leaves the spectrum unchanged, and countable disjoint unions preserve
zero-dimensionality. The dimension function $w$ of such a realisation is positive, finite
and lower semicontinuous ({prf:ref}`prop-lim-representation-weights`). Apply
{prf:ref}`prop-lim-fell-one-realisation` to the spectrum $X$ with this weight. The
resulting algebra is separable: by
{prf:ref}`lem-lim-one-point-second-countable` the one-point compactification of $X$ is
second countable, hence compact metrisable, so $C_0(X)$ and $C_0(X,\mathcal K)$ are
separable. Its dimension-weighted spectrum is that of the original realisation, so its
Pedersen derivative, length and rank are unchanged, while its Fell rank is one.
:::

The classes $\{A:\operatorname{rk}_F(A)\leq\omega\alpha+1\}$, $\alpha<\omega_1$, therefore
increase strictly with $\alpha$ and exhaust the separable liminary algebras; bounds on the
Pedersen rank, or on the Pedersen length, likewise exhaust the separable preliminary
algebras, and their finite levels retain the local constancy conditions of
{prf:ref}`prop-lim-finite-pedersen` (Section 7 of {cite}`LupiniPreliminary2026`).

% formalisation-note
The formalisation is in the directory
`Papers/LiminaryCharacterization20261113/` of the PaperFormalizer toolkit
([commit bb588ee](https://github.com/eulogica/PaperFormalizerToolkit/tree/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113)),
built with Lean 4.33.0 and Mathlib, and follows version 6 of the arXiv paper
{cite}`LupiniPreliminary2026`, last revised on 13 November 2026. All numbered definitions,
lemmas, propositions, theorems, corollaries, examples and remarks of the paper are
formalised, and so are equation (4) and the equivalence of Fell rank one with Fell's
condition. The formal statements differ from the paper in a few conventions: the type I
property is the GCR condition $\mathcal K(H_\pi)\subseteq\pi(A)$, preliminary algebras are
required to be of type I (which is automatic, {prf:ref}`rem-lim-class-inclusions`), AF
algebras are defined by local approximation, and
{prf:ref}`thm-lim-scattered-criterion`, {prf:ref}`cor-lim-fell-point-form`,
{prf:ref}`prop-lim-compact-spectrum`, {prf:ref}`prop-lim-fell-ideals` and the
results of [](#sec-lim-realisations) are stated for algebras in the lowest
universe, which contains a copy of every separable algebra.

The formalisation assumes nothing beyond Lean and Mathlib. It declares no axiom, and none
of its theorems takes a published result as a hypothesis: the six results of
[](#sec-lim-cited) are proved in it. Each linked declaration depends only on
Lean's three standard axioms, propositional extensionality, choice and the soundness of
quotients, as `#print axioms` confirms. The
operator facts of [](#sec-lim-conventions) are proved in the foundations of the
toolkit, where they are available to other formalisations.
