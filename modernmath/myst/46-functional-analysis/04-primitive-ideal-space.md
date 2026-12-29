---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-prm-primitive-ideals)=
# Pure states, ideals and the primitive ideal space

A commutative C*-algebra $C_0(X)$ determines the locally compact Hausdorff space $X$: the points of $X$ are the irreducible representations $f\mapsto f(x)$, and the open subsets of $X$ correspond to the closed ideals of $C_0(X)$. For a noncommutative C*-algebra $A$ the irreducible representations, or their kernels, still form a topological space. How much of the topology of a locally compact Hausdorff space survives? The space need not be Hausdorff, and points need not be closed: the algebra $\mathcal{K}(H)+\mathbb{C}1$ on an infinite-dimensional Hilbert space $H$ has exactly two primitive ideals, $0$ and $\mathcal{K}(H)$, and the closure of the first is the whole space. Yet the space is always $T_0$, locally compact and a Baire space, and it has a countable base when $A$ is separable.

This entry proves these facts (II.6.5 of {cite}`Blackadar2006`), (Section 3.3 of {cite}`Dixmier1977`). The tool that connects ideals with representations is the notion of pure state. The entry begins with quotients of C*-algebras, constructs irreducible representations from pure states, and then studies the topology. It is background for the study of the rank functions of a C*-algebra on its spectrum in [](#sec-lim-liminary-preliminary) and [](#sec-fmr-ranks-moore-groups).

Inner products are linear in the first variable. An *ideal* is a two-sided ideal, irreducible representations are nondegenerate and act on nonzero Hilbert spaces, and the spectrum $\widehat A$ and the primitive ideal space $\operatorname{Prim}(A)$ are those of {prf:ref}`def-lim-spectrum`.

This entry contains:

- [](#sec-prm-quotients): quotients by closed ideals ({prf:ref}`thm-prm-quotient`);

- [](#sec-prm-pure-states): pure states and irreducible representations ({prf:ref}`thm-prm-pure-states`), and representations that attain the norm of a quotient ({prf:ref}`thm-prm-norm-attained`);

- [](#sec-prm-ideals): the correspondence between closed ideals and open sets of representations ({prf:ref}`thm-prm-ideals-open-sets`);

- [](#sec-prm-topology): separation, compactness and countability of the primitive ideal space ({prf:ref}`thm-prm-topology`);

- [](#sec-prm-baire): the Baire property ({prf:ref}`thm-prm-baire`);

- [](#sec-prm-kernel-map): comparison of the spectrum with the primitive ideal space, algebras of type I, and algebras with finite-dimensional irreducible representations.

(sec-prm-quotients)=
## Quotients

For a closed ideal $I$ of a C*-algebra $A$ we write $\|a+I\|=\inf\{\|a-b\|:b\in I\}$ for the norm of the quotient Banach space $A/I$.

:::{prf:theorem} Quotients of C*-algebras, II.5.1.1 and II.5.1.2 of {cite}`Blackadar2006`
:label: thm-prm-quotient

Let $I$ be a closed two-sided ideal of a C*-algebra $A$, not assumed to be stable under scalars or adjoints.

- (a) $I$ is a linear subspace of $A$, and $b^*\in I$ for every $b\in I$.

- (b) $A/I$, with the product and the involution induced by $A$ and the norm $\|a+I\|$, is a C*-algebra, and $q\colon A\to A/I$, $q(a)=a+I$, is a surjective $*$-homomorphism with kernel $I$.

- (c) Every $*$-homomorphism $\varphi\colon A\to B$ into a C*-algebra that vanishes on $I$ is $\psi\circ q$ for a unique $*$-homomorphism $\psi\colon A/I\to B$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.smul_mem_closedTwoSidedIdeal`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/ClosedIdealStructure.lean#L23-L33); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.star_mem_closedTwoSidedIdeal`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/ClosedIdealStructure.lean#L43-L102); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.sq_infDist_closedIdeal_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/ClosedIdealDistance.lean#L33-L104); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.closedIdealQuotient_nonUnitalCStarAlgebra`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/ClosedIdealQuotient.lean#L175-L176); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.norm_mk_closedIdealQuotient`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/ClosedIdealQuotient.lean#L120-L122); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.closedIdealQuotientMap`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/ClosedIdealQuotient.lean#L180-L186); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.ClosedStarIdeal.quotientMap_surjective`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/NonUnitalCStarQuotients.lean#L153-L159); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.ClosedStarIdeal.quotientMap_ker`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/NonUnitalCStarQuotients.lean#L182-L195); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.ClosedStarIdeal.factorThroughQuotient`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/NonUnitalCStarQuotients.lean#L202-L246).
:::

:::{prf:proof}

(a) Let $(e_\lambda)$ be an approximate unit of $A$. For $b\in I$ and $z\in\mathbb{C}$ we have $zb=\lim_\lambda b(ze_\lambda)\in I$. For the adjoint and $t>0$ let $u_t\in A$ be obtained from $b^*b$ by the function $s\mapsto s/(t+s)$ on $[0,\infty)$. It is a limit of polynomials in $b^*b$ without constant term, so $u_t\in I$. Computing in the unitisation of $A$,

$$
\|b-bu_t\|^2=\|(1-u_t)b^*b(1-u_t)\|\leq\sup_{s\geq0}\frac{t^2s}{(t+s)^2}\leq t .
$$

So $bu_t\to b$ and $u_tb^*\to b^*$ as $t\to0$, and $u_tb^*\in I$.

(b) By (a) the operations of $A$ induce operations on $A/I$, the quotient norm is submultiplicative and the involution is isometric. Only the inequality $\|a+I\|^2\leq\|a^*a+I\|$ has to be shown. By (a), $I$ is a C*-algebra; let $(e_\lambda)$ be an approximate unit of $I$. For $b\in I$, computing in the unitisation of $A$,

$$
\|a-ae_\lambda\|^2=\|(1-e_\lambda)a^*a(1-e_\lambda)\|\leq\|a^*a-b\|+\|(1-e_\lambda)b(1-e_\lambda)\|,
$$

and the last term tends to $0$. As $ae_\lambda\in I$, the left-hand side is at least $\|a+I\|^2$. So $\|a+I\|^2\leq\|a^*a-b\|$ for every $b\in I$.

(c) The map $\psi(a+I)=\varphi(a)$ is well defined, and it is the only possibility because $q$ is surjective.
:::

(sec-prm-pure-states)=
## Pure states

An irreducible representation of $C_0(X)$ is evaluation at a point, which is an extreme point of the set of positive functionals of norm at most one. For general C*-algebras the extreme points correspond to irreducible representations with a chosen vector.

:::{prf:definition} Quasi-states and pure states
:label: def-prm-pure-state

A *quasi-state* of a C*-algebra $A$ is a positive linear functional on $A$ of norm at most one. The set $Q(A)$ of quasi-states carries the weak* topology, the topology of pointwise convergence on $A$. A *pure state* of $A$ is a nonzero extreme point of the convex set $Q(A)$. For a representation $\pi$ of $A$ and $\xi\in H_\pi$, the *vector functional* of $\xi$ is $\omega_{\pi,\xi}(a)=\langle\pi(a)\xi,\xi\rangle$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.quasiStateSpace`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/QuasiStateBasic.lean#L27-L29); Defined in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.IsPureState`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/QuasiStateBasic.lean#L36-L37); Defined in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.HilbertRepresentation.vectorFunctional`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/LiminaryCharacterization20261113/Helpers/IrreducibleIntertwiners.lean#L199-L207).
:::

The set $Q(A)$ is closed in the dual unit ball, so it is compact by the Banach–Alaoglu theorem. Quasi-states satisfy the Cauchy–Schwarz inequality $|f(b^*a)|^2\leq f(a^*a)f(b^*b)$, and with an approximate unit in place of $b$ it gives $|f(a)|^2\leq f(a^*a)$. A *face* of $Q(A)$ is a convex subset $F$ such that $f,g\in F$ whenever $f,g\in Q(A)$ and $sf+(1-s)g\in F$ for some $0<s<1$. An extreme point of a face of $Q(A)$ is an extreme point of $Q(A)$. The following lemma produces pure states with prescribed values.

:::{prf:lemma}
:label: lem-prm-peak-states

Let $(e_n)_{n\in\mathbb{N}}$ be elements of $A$ with $\|e_n\|\leq1$ such that for every $N$ there is a quasi-state $f$ with $f(e_n)=1$ for all $n<N$. Then there is a pure state $f$ with $f(e_n)=1$ for all $n$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.exists_isPureState_forall_eq_one`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/PrimitiveSpectrumBaire.lean#L32-L80).
:::

:::{prf:proof}

Let $F_n=\{f\in Q(A):f(e_n)=1\}$. Since $|f(e_n)|\leq1$ for every quasi-state and $1$ is an extreme point of the closed unit disc, $F_n$ is a face of $Q(A)$, and it is weak* closed. The intersection $F=\bigcap_nF_n$ is a face, and it is nonempty because $Q(A)$ is compact and finite intersections are nonempty. By the Krein–Milman theorem $F$ has an extreme point $f$. It is an extreme point of $Q(A)$, and it is not zero since $f(e_0)=1$.
:::

:::{prf:theorem} Pure states and irreducible representations, 2.5.4 of {cite}`Dixmier1977`
:label: thm-prm-pure-states

Let $A$ be a C*-algebra.

- (a) If $f$ is a pure state of $A$, then $\|f\|=1$ and the Gelfand–Naimark–Segal representation of $f$ is irreducible.

- (b) If $\pi$ is an irreducible representation of $A$ and $\xi\in H_\pi$ is a unit vector, then $\omega_{\pi,\xi}$ is a pure state.

- (c) If $\pi$ and $\sigma$ are irreducible representations of $A$, $\xi\in H_\pi$ and $\eta\in H_\sigma$ are unit vectors and $\omega_{\pi,\xi}=\omega_{\sigma,\eta}$, then there is a unitary $U\colon H_\pi\to H_\sigma$ with $U\xi=\eta$ and $U\pi(a)=\sigma(a)U$ for all $a\in A$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.exists_cyclicRepresentation_of_quasiState`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/CyclicStateRepresentation.lean#L30-L69); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.HilbertRepresentation.isIrreducible_of_isPureState`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/PureStateRepresentation.lean#L31-L132); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.HilbertRepresentation.vectorFunctional_mem_extremePoints`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/LiminaryCharacterization20261113/Helpers/IrreducibleIntertwiners.lean#L344-L379); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.HilbertRepresentation.exists_vectorFunctional_ne_zero`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/LiminaryCharacterization20261113/Helpers/IrreducibleIntertwiners.lean#L330-L340); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.IrreducibleRepresentation.exists_unitaryIntertwiner_of_vectorFunctional_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/CyclicIntertwiner.lean#L33-L95).
:::

:::{prf:proof}

(a) The functional $f=\|f\|\,(f/\|f\|)+(1-\|f\|)\,0$ is extreme and nonzero, so $\|f\|=1$. Let $\pi$ be its Gelfand–Naimark–Segal representation, with cyclic unit vector $x$, and let $V$ be a closed invariant subspace with orthogonal projection $P$, which commutes with $\pi(A)$ because $V^\perp$ is invariant too. Put $t=\|Px\|^2$. If $0<t<1$, then $f=tf_1+(1-t)f_2$, where $f_1$ and $f_2$ are the vector functionals of the unit vectors $t^{-1/2}Px$ and $(1-t)^{-1/2}(1-P)x$. So $f_1=f$, which means that $\langle\pi(a)x,Px-tx\rangle=0$ for all $a$; hence $Px=tx$, and $P^2=P$ gives $t\in\{0,1\}$, a contradiction. If $t=0$, then $P\pi(a)x=\pi(a)Px=0$ for all $a$ and $P=0$; if $t=1$, then $(1-P)x=0$ and in the same way $P=1$.

(b) Let $\omega=\omega_{\pi,\xi}$ and suppose $\omega=sf+(1-s)g$ with $f,g\in Q(A)$ and $0<s<1$. Then $sf(a^*a)\leq\omega(a^*a)=\|\pi(a)\xi\|^2$, so by the Cauchy–Schwarz inequality $(\pi(a)\xi,\pi(b)\xi)\mapsto sf(b^*a)$ is a well-defined bounded form on the dense subspace $\pi(A)\xi$. It is given by a bounded operator $T$ on $H_\pi$ with $\langle T\pi(a)\xi,\pi(b)\xi\rangle=sf(b^*a)$. For $c\in A$ both $\langle T\pi(c)\pi(a)\xi,\pi(b)\xi\rangle$ and $\langle\pi(c)T\pi(a)\xi,\pi(b)\xi\rangle$ are equal to $sf(b^*ca)$, so $T$ commutes with $\pi(A)$ and is a scalar by {prf:ref}`thm-cpd-schur`. So $f(b^*a)=r\,\omega(b^*a)$ for a number $r$ and all $a$ and $b$, and with an approximate unit in place of $b$ we get $f=r\omega$. In the same way $g=r'\omega$. Here $\|\omega\|=1$, since $\pi(e_\lambda)\xi\to\xi$ for an approximate unit $(e_\lambda)$. So $0\leq r,r'\leq1$, and $sr+(1-s)r'=1$ gives $r=r'=1$.

(c) For $a,b\in A$, $\langle\pi(a)\xi,\pi(b)\xi\rangle=\omega_{\pi,\xi}(b^*a)=\langle\sigma(a)\eta,\sigma(b)\eta\rangle$. So $\pi(a)\xi\mapsto\sigma(a)\eta$ is a well-defined isometry between dense subspaces, which extends to a unitary $U$ with $U\pi(a)=\sigma(a)U$. Applying it to $\pi(e_\lambda)\xi\to\xi$ gives $U\xi=\eta$.
:::

:::{prf:lemma} Intertwining operators
:label: lem-prm-intertwiners

Let $\pi$ and $\sigma$ be irreducible representations of a C*-algebra $A$ and $V\colon H_\pi\to H_\sigma$ a bounded operator with $V\pi(a)=\sigma(a)V$ for all $a\in A$. If $V\neq0$, then $\pi$ and $\sigma$ are unitarily equivalent.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.HilbertRepresentation.exists_eq_smul_one_of_commute`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/LiminaryCharacterization20261113/Helpers/IrreducibleIntertwiners.lean#L36-L104); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.HilbertRepresentation.exists_inner_map_eq_mul_inner`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/LiminaryCharacterization20261113/Helpers/IrreducibleIntertwiners.lean#L108-L143); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.HilbertRepresentation.eq_zero_of_intertwines`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/LiminaryCharacterization20261113/Helpers/IrreducibleIntertwiners.lean#L147-L187).
:::

:::{prf:proof}

Taking adjoints, $V^*\sigma(a)=\pi(a)V^*$. So $V^*V$ commutes with $\pi(A)$ and $VV^*$ with $\sigma(A)$, and {prf:ref}`thm-cpd-schur` gives $V^*V=c1$ and $VV^*=d1$ with $c,d>0$. From $dV=VV^*V=cV$ we get $c=d$, and $c^{-1/2}V$ is unitary.
:::

:::{prf:theorem} Representations attaining the quotient norm
:label: thm-prm-norm-attained

Let $I$ be a closed ideal of a C*-algebra $A$ and $a\in A$ with $a\notin I$. There is an irreducible representation $\pi$ of $A$ that vanishes on $I$ and satisfies $\|\pi(a)\|=\|a+I\|$. In particular, taking $I=0$, every nonzero $a\in A$ satisfies $\|\pi(a)\|=\|a\|$ for some irreducible representation $\pi$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.isExtreme_idealNormAttainingQuasiStates`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/PureStateNormAttainment.lean#L42-L60); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.exists_isPureState_eq_infDist_sq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/PureStateNormAttainment.lean#L66-L82); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.exists_primitiveQuotientNorm_eq_infDist`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/PrimitiveNormAttainment.lean#L35-L81); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.eq_zero_of_forall_out_eq_zero`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/LiminaryCharacterization20261113/Helpers/SpectrumNorms.lean#L62-L74).
:::

:::{prf:proof}

Put $c=a+I$, a nonzero element of the C*-algebra $A/I$, and $r=\|c\|^2=\|c^*c\|$. Then $r$ belongs to the spectrum of $c^*c$ in the unitisation $B$ of $A/I$, and evaluation at $r$ is a unital functional of norm one on $C^*(c^*c,1)\cong C(\sigma(c^*c))$. Extend it to a functional of norm one on $B$ by the Hahn–Banach theorem. A functional on a unital C*-algebra whose norm is one and whose value at the unit is one is positive. Its restriction to $A/I$, composed with the quotient map, is a quasi-state $f_0$ of $A$ that vanishes on $I$, with $f_0(a^*a)=r$.

Let $F$ be the set of quasi-states $f$ of $A$ that vanish on $I$ and satisfy $f(a^*a)=r$. It is convex, weak* compact and nonempty. It is a face of $Q(A)$. Indeed suppose $sf+(1-s)g\in F$ with $f,g\in Q(A)$ and $0<s<1$. For $b\in I$ the numbers $f(b^*b)$ and $g(b^*b)$ are nonnegative and their combination is $0$, so both vanish, and $|f(b)|^2\leq f(b^*b)=0$; the same holds for $g$. A quasi-state that vanishes on $I$ satisfies $f(a^*a)=f((a-b)^*(a-b))\leq\|a-b\|^2$ for all $b\in I$, hence $f(a^*a)\leq r$. So $f(a^*a)=g(a^*a)=r$. By the Krein–Milman theorem $F$ has an extreme point $f$, and $f$ is a pure state.

The representation $\pi$ of $f$, with cyclic unit vector $x$, is irreducible by {prf:ref}`thm-prm-pure-states`. For $b\in I$ and $y\in A$ we have $\|\pi(b)\pi(y)x\|^2=f((by)^*(by))=0$, so $\pi(b)=0$. Hence $\pi$ factors through $A/I$ and $\|\pi(a)\|\leq\|a+I\|$, while $\|\pi(a)x\|^2=f(a^*a)=\|a+I\|^2$.
:::

(sec-prm-ideals)=
## Closed ideals and open sets

:::{prf:lemma} Primitive ideals are prime
:label: lem-prm-prime

Let $\pi$ be an irreducible representation of a C*-algebra $A$ and $u,v\in A$ with $\pi(uyv)=0$ for all $y\in A$. Then $\pi(u)=0$ or $\pi(v)=0$. Consequently, if $J_1$ and $J_2$ are ideals of $A$ with $J_1J_2\subseteq\ker\pi$, then $J_1\subseteq\ker\pi$ or $J_2\subseteq\ker\pi$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.IrreducibleHilbertRepresentation.eq_zero_or_eq_zero`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HereditaryIdeals.lean#L167-L202); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.IrreducibleRepresentation.kernel_infPrime`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/Representation.lean#L170-L196); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.PrimitiveSpectrum.infPrime`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/PrimitiveSpectrumBasic.lean#L54-L57).
:::

:::{prf:proof}

The set $V=\{\xi\in H_\pi:\pi(u)\pi(y)\xi=0\text{ for all }y\in A\}$ is a closed invariant subspace, and it contains $\pi(v)H_\pi$. If $\pi(v)\neq0$, then $V=H_\pi$, so $\pi(u)$ vanishes on $\pi(A)H_\pi$, which spans a dense subspace; hence $\pi(u)=0$.
:::

For a subset $J$ of $A$ let $h(J)=\{P\in\operatorname{Prim}(A):J\subseteq P\}$ be its *hull*. For a family of ideals, $\bigcap_ih(J_i)=h(\sum_iJ_i)$, and $h(J_1)\cup h(J_2)=h(J_1J_2)$ by {prf:ref}`lem-prm-prime`. So the hulls are the closed sets of a topology, the Jacobson topology of {prf:ref}`def-lim-spectrum`. For a closed ideal $I$ recall that $\widehat I=\{[\pi]\in\widehat A:\pi(I)\neq0\}$, and that $I_U$, for $U\subseteq\widehat A$, is the ideal of all $a\in A$ with $\pi_t(a)=0$ for every $t\notin U$ ({prf:ref}`def-lim-ideals-hereditary`).

:::{prf:theorem} Closed ideals and open sets, II.6.5.3 of {cite}`Blackadar2006`
:label: thm-prm-ideals-open-sets

Let $A$ be a C*-algebra.

- (a) An element $a$ of $A$ belongs to a closed ideal $I$ if and only if $\pi(a)=0$ for every irreducible representation $\pi$ of $A$ that vanishes on $I$. Thus $I$ is the intersection of the primitive ideals containing it.

- (b) $I\mapsto\widehat I$ is an order-preserving bijection from the closed ideals of $A$ onto the open subsets of $\widehat A$, with inverse $U\mapsto I_U$. Similarly, $I\mapsto\{P\in\operatorname{Prim}(A):I\not\subseteq P\}$ is a bijection onto the open subsets of $\operatorname{Prim}(A)$.

- (c) $\|\pi(a)\|=\|a+\ker\pi\|$ for every representation $\pi$ of $A$ and every $a\in A$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.mem_closedStarIdeal_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HereditaryIdeals.lean#L141-L152); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.blackadarClosedIdealHullKernelStatement`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/CitedHereditary.lean#L116-L121); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.isOpen_idealOpenSet`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/LiminaryCharacterization20261113/Helpers/SpectrumFellSpace.lean#L46-L49); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.idealOfSet_idealOpenSet_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/LiminaryCharacterization20261113/Helpers/SpectrumFellSpace.lean#L54-L69); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.idealOpenSet_idealOfSet_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/LiminaryCharacterization20261113/Helpers/IdealOpenSets.lean#L144-L150); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.isClosed_primitiveSpectrum_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/PrimitiveSpectrumTopology.lean#L45-L72); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.HilbertRepresentation.norm_hom_eq_infDist_kernel`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/RepresentationNorm.lean#L130-L132).
:::

:::{prf:proof}

(a) If $a\notin I$, {prf:ref}`thm-prm-norm-attained` gives an irreducible representation that vanishes on $I$ and not on $a$.

(b) The open subsets of $\widehat A$ are by definition the sets $\{[\pi]:\pi(J)\neq0\}$ for ideals $J$, and replacing $J$ by its closure does not change the set; so $I\mapsto\widehat I$ is onto. The ideal $I_{\widehat I}$ consists of the elements annihilated by all irreducible representations that vanish on $I$, so $I_{\widehat I}=I$ by (a). Hence the map is injective and $U\mapsto I_U$ is its inverse. Both maps preserve inclusions. The kernel map $\widehat A\to\operatorname{Prim}(A)$ is onto and $\widehat I$ is the preimage of $\{P:I\not\subseteq P\}$, so the second claim follows from the first.

(c) By {prf:ref}`thm-prm-quotient`, $\pi$ induces an injective $*$-homomorphism of $A/\ker\pi$, and injective $*$-homomorphisms are isometric.
:::

(sec-prm-topology)=
## Separation, compactness and countability

The function $x\mapsto|f(x)|$ of an element $f\in C_0(X)$ is continuous and vanishes at infinity. Its analogue on $\operatorname{Prim}(A)$ is $P\mapsto\|a+P\|$. It is lower semicontinuous, and it still vanishes at infinity in the sense that the sets on which it is at least $r>0$ are compact, although they need not be closed.

:::{prf:proposition} Norm functions, 3.3.2 and 3.3.7 of {cite}`Dixmier1977`
:label: prop-prm-norm-functions

Let $A$ be a C*-algebra and $a\in A$.

- (a) For $r\geq0$ the set $\{P\in\operatorname{Prim}(A):\|a+P\|>r\}$ is open. The sets $\{P:\|a+P\|>0\}$, $a\in A$, form a base of the topology of $\operatorname{Prim}(A)$.

- (b) For $r>0$ the set $\{P\in\operatorname{Prim}(A):\|a+P\|\geq r\}$ is compact.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.isOpen_primitiveQuotientNorm_gt`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/PrimitiveSpectrumTopology.lean#L82-L116); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.isTopologicalBasis_primitiveQuotientNorm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/PrimitiveSpectrumTopology.lean#L125-L147); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.isCompact_primitiveQuotientNorm_ge`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/PrimitiveSpectrumCompactness.lean#L39-L75).
:::

:::{prf:proof}

(a) Let $c\in A$ be obtained from $a^*a$ by the function $s\mapsto\max(s-r^2,0)$. For an irreducible representation $\pi$ with kernel $P$, $\pi(c)$ is obtained from $\pi(a)^*\pi(a)$ by the same function, so $\pi(c)\neq0$ if and only if $\|\pi(a)\|^2>r^2$. By {prf:ref}`thm-prm-ideals-open-sets`(c) this means that $\|a+P\|>r$. So the set in question is $\{P:c\notin P\}$, which is open. An open set $\{P:J\not\subseteq P\}$ is the union of the sets $\{P:\|a+P\|>0\}$ with $a\in J$.

(b) Let $K$ be the set and suppose that it is covered by open sets $\{P:J_i\not\subseteq P\}$, $i\in I$, with ideals $J_i$. Let $J$ be the closure of $\sum_iJ_i$. If $\|a+J\|\geq r$, then {prf:ref}`thm-prm-norm-attained` gives an irreducible representation $\pi$ that vanishes on $J$ with $\|\pi(a)\|=\|a+J\|\geq r$; then $\ker\pi$ belongs to $K$ and to none of the open sets. So $\|a+J\|<r$, and there are a finite set $F\subseteq I$ and $b\in\sum_{i\in F}J_i$ with $\|a-b\|<r$. If $P\in K$, then $b\notin P$, as otherwise $\|a+P\|\leq\|a-b\|<r$. So $J_i\not\subseteq P$ for some $i\in F$.
:::

:::{prf:theorem} Topology of the primitive ideal space, II.6.5.6 and II.6.5.7 of {cite}`Blackadar2006`
:label: thm-prm-topology

Let $A$ be a C*-algebra. The space $\operatorname{Prim}(A)$ is $T_0$, and it is locally compact in the sense that every point has a base of compact neighbourhoods. If $A$ is separable, then $\operatorname{Prim}(A)$ is second countable.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.primitiveSpectrum_t0Space`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/PrimitiveSpectrumBasic.lean#L65-L68); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.primitiveSpectrum_locallyCompactSpace`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/PrimitiveSpectrumCompactness.lean#L84-L94); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.primitiveSpectrum_secondCountableTopology`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/PrimitiveSpectrumCompactness.lean#L103-L122).
:::

:::{prf:proof}

If $P\neq Q$ are primitive ideals, say $P\not\subseteq Q$, then the open set $\{R:P\not\subseteq R\}$ contains $Q$ and not $P$. So the space is $T_0$.

Let $P$ be a point of an open set $U=\{R:J\not\subseteq R\}$, and choose $a\in J$ with $a\notin P$. Let $\|a+P\|=2r>0$. Then $P\in\{R:\|a+R\|>r\}\subseteq\{R:\|a+R\|\geq r\}\subseteq U$, where the first set is open and the second is compact by {prf:ref}`prop-prm-norm-functions`.

Let $D$ be a countable dense subset of $A$. We claim that the open sets $\{R:\|d+R\|>r\}$ with $d\in D$ and rational $r>0$ form a base. By {prf:ref}`prop-prm-norm-functions` it suffices to find, for $a\in A$ and $P$ with $\|a+P\|>0$, such a set that contains $P$ and is contained in $\{R:\|a+R\|>0\}$. Choose a rational $r>0$ with $2r<\|a+P\|$ and $d\in D$ with $\|a-d\|<r$. Then $\|d+P\|>r$, and $\|d+R\|>r$ implies $\|a+R\|>0$.
:::

(sec-prm-baire)=
## The Baire property

A locally compact Hausdorff space is a Baire space: one shrinks compact neighbourhoods into successive dense open sets and takes a point of the intersection. In $\operatorname{Prim}(A)$ compact sets need not be closed, and a decreasing sequence of nonempty compact sets may have empty intersection. The remedy is to carry out the construction with elements of $A$ and to find the point of the intersection as the kernel of a pure state.

:::{prf:lemma}
:label: lem-prm-localisation

Let $U$ be an open subset of $\operatorname{Prim}(A)$, $P\in U$ and $d\in A$ with $d\notin P$. There is $y\in dA$ with $\|y\|=1$ such that $Q\in U$ for every $Q\in\operatorname{Prim}(A)$ with $yy^*\notin Q$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.exists_localised_multiple`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/PrimitiveSpectrumBaire.lean#L157-L192).
:::

:::{prf:proof}

Let $U=\{Q:J\not\subseteq Q\}$ with an ideal $J$, and choose $c\in J$ with $c\notin P$. By {prf:ref}`lem-prm-prime` there is $x\in A$ with $dxc\notin P$. Let $y=dxc/\|dxc\|$. If $yy^*\notin Q$, then $c\notin Q$, so $J\not\subseteq Q$.
:::

:::{prf:theorem} Baire property, II.6.5.14 of {cite}`Blackadar2006`
:label: thm-prm-baire

For every C*-algebra $A$, separable or not, $\operatorname{Prim}(A)$ and $\widehat A$ are Baire spaces: the intersection of countably many dense open sets is dense.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.primitiveSpectrum_baireSpace`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/PrimitiveSpectrumBaire.lean#L288-L334); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.spectrum_baireSpace`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/LiminaryCharacterization20261113/Helpers/ClosedSpectrumBaire.lean#L148-L151); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.blackadar_primitive_spectrum_baire`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/LiminaryCharacterization20261113/Helpers/ClosedSpectrumBaire.lean#L156-L162).
:::

:::{prf:proof}

A subset of $\widehat A$ is open if and only if it is the preimage of an open subset of $\operatorname{Prim}(A)$, and the kernel map is onto, so it suffices to consider $\operatorname{Prim}(A)$. Let $U_0,U_1,\dots$ be dense open sets and $W$ a nonempty open set. Define continuous functions on $[0,1]$ by

$$
h(t)=\max(0,2t-1),\qquad g(t)=\max\bigl(0,\min(1,4t-1)\bigr).
$$

Then $gh=h$, and both functions vanish near $0$, so $h(b),g(b)\in bA$ for every $b\in A$ with $0\leq b$ and $\|b\|\leq1$.

*Construction.* We choose elements $y_n\in A$ of norm one and put $b_n=y_ny_n^*$, so that $b_n\geq0$ and $\|b_n\|=1$. By {prf:ref}`lem-prm-localisation`, applied to $W$, a point $P\in W$ and any $d\notin P$, there is $y_0$ such that $b_0\notin Q$ implies $Q\in W$. Given $b_n$, the number $1$ belongs to the spectrum of $b_n$ and $h(1)=1$, so $h(b_n)\neq0$. The set of all $Q$ with $h(b_n)\notin Q$ is open, and nonempty by {prf:ref}`thm-prm-norm-attained`, so it contains a point of $U_n$. {prf:ref}`lem-prm-localisation`, applied to $U_n$, this point and $d=h(b_n)$, gives $y_{n+1}\in h(b_n)A$ of norm one such that $b_{n+1}\notin Q$ implies $Q\in U_n$.

*Cut-offs.* Let $e_n=g(b_n)$, a self-adjoint element of norm at most one. As $b_{n+1}\in h(b_n)A$ and $gh=h$, $e_nb_{n+1}=b_{n+1}$. Moreover $b_{n+k+1}\in h(b_{n+k})A\subseteq b_{n+k}A$, so $e_nb_m=b_m$ for all $m>n$ by induction. Taking adjoints, $b_m=e_nb_me_n\leq e_n^2$ for $m>n$.

*A pure state.* Let $N\in\mathbb{N}$. By {prf:ref}`thm-prm-norm-attained` there is an irreducible representation $\pi$ with $\|\pi(b_N)\|=1$; passing to a weak* limit of vector functionals of unit vectors $\xi$ with $\langle\pi(b_N)\xi,\xi\rangle\to1$, we find a quasi-state $f$ with $f(b_N)=1$. For $n<N$ we get $1=f(b_N)\leq f(e_n^2)\leq1$. So the elements $e_n^2$ satisfy the hypothesis of {prf:ref}`lem-prm-peak-states`, and there is a pure state $f$ with $f(e_n^2)=1$ for all $n$.

*Conclusion.* Let $\pi$ be the representation of $f$, which is irreducible by {prf:ref}`thm-prm-pure-states`, and $P=\ker\pi$. If $b_n\in P$, then $e_n=g(b_n)\in P$ and $f(e_n^2)=0$, a contradiction. So $b_n\notin P$ for every $n$, and hence $P\in W$ and $P\in U_n$ for every $n$.
:::

:::{prf:corollary} Closed subspaces and Fell spaces, II.6.5.4 and II.6.5.14 of {cite}`Blackadar2006`
:label: cor-prm-fell-space

Let $A$ be a C*-algebra. Every closed subspace of $\operatorname{Prim}(A)$ or of $\widehat A$ is a Baire space. If $A$ is separable, then $\operatorname{Prim}(A)$ is a Fell space.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.closed_spectrum_subspace_baire`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/LiminaryCharacterization20261113/Helpers/ClosedSpectrumBaire.lean#L176-L193); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.spectrum_fellHereditarilyBaire`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/LiminaryCharacterization20261113/Helpers/ClosedSpectrumBaire.lean#L198-L201); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.primitiveSpectrum_isFellSpace`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/PrimitiveSpectrum.lean#L82-L95); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.separableCStarDualTopology_source`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/CitedPrimitiveSpectrumSource.lean#L77-L91).
:::

:::{prf:proof}

Let $I$ be a closed ideal of $A$. By {prf:ref}`thm-prm-quotient`, composition with the quotient map is a bijection from the irreducible representations of $A/I$ onto those of $A$ that vanish on $I$, and the kernels satisfy $J/I\subseteq P/I$ if and only if $J\subseteq P$, for ideals $J\supseteq I$. So $\operatorname{Prim}(A/I)$ is homeomorphic to the closed set $h(I)$, and every closed subset of $\operatorname{Prim}(A)$ is of this form; the same argument applies to the spectra. These spaces are Baire spaces by {prf:ref}`thm-prm-baire`. The last claim follows with {prf:ref}`thm-prm-topology`.
:::

(sec-prm-kernel-map)=
## The kernel map

Two inequivalent irreducible representations may have the same kernel, and they are then not separated by the topology of $\widehat A$. For algebras of type I ({prf:ref}`def-lim-classes`) this does not happen. Among separable algebras only those of type I have this property ({prf:ref}`thm-gli-type-one`).

:::{prf:lemma}
:label: lem-prm-inducing

Let $p\colon X\to Y$ be a surjective map of topological spaces such that the open subsets of $X$ are the preimages of the open subsets of $Y$. Then $p$ is open. If $X$ is second countable, or locally compact, or has the property that all its closed subspaces are Baire spaces, then so does $Y$. If $X$ is a $T_0$ space, then $p$ is a homeomorphism.

Formalised in part in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.isOpenQuotientMap_of_isInducing`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/CitedPrimitiveSpectrumSource.lean#L25-L28); Formalised in part in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.fellSpace_of_isInducing`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/CitedPrimitiveSpectrumSource.lean#L34-L47); Formalised in part in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.baireSpace_of_surjective_isInducing`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/LiminaryCharacterization20261113/Helpers/ClosedSpectrumBaire.lean#L30-L86); Formalised in part in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.PrimitiveSpectrumBridge.kernel_injective_of_t0`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/PrimitiveKernelTopology.lean#L84-L89); Formalised in part in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.PrimitiveSpectrumBridge.kernelHomeomorph_of_t0`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/PrimitiveKernelTopology.lean#L94-L100).
:::

:::{prf:proof}

If $U=p^{-1}(V)$ is open, then $p(U)=V$ because $p$ is onto. So $p$ is open and induces a bijection between the open subsets of $Y$ and those of $X$. The images of the members of a base form a base, the image of a compact neighbourhood is a compact neighbourhood, and for a closed set $C\subseteq Y$ a sequence of dense open subsets of $C$ has preimages that are dense and open in $p^{-1}(C)$, so that their intersection is dense. If $p(x)=p(y)$, then $x$ and $y$ belong to the same open sets; in a $T_0$ space this gives $x=y$.
:::

:::{prf:theorem} Algebras of type I, IV.1.3.6 of {cite}`Blackadar2006`
:label: thm-prm-type-one

Let $A$ be a C*-algebra of type I. Irreducible representations of $A$ with the same kernel are unitarily equivalent, and the kernel map $\widehat A\to\operatorname{Prim}(A)$ is a homeomorphism. If $A$ is separable, then $\widehat A$ is a Fell space.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.unitaryEquivalent_of_kernel_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/UnitaryEquivalence.lean#L100-L121); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.unitaryDualKernel_isHomeomorph`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/PrimitiveSpectrum.lean#L57-L66); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.eq_of_algebraKernel_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HereditaryDual.lean#L25-L33); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.separableCStarDualTopology_source`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/CitedPrimitiveSpectrumSource.lean#L77-L91).
:::

:::{prf:proof}

Let $\pi$ and $\sigma$ be irreducible representations with the same kernel, and $\xi\in H_\pi$ a unit vector. Since $A$ is of type I there is $e\in A$ such that $\pi(e)$ is the projection $\theta_{\xi,\xi}$ onto $\mathbb{C}\xi$. Then $e^*-e$, $e^2-e$ and $eae-\omega_{\pi,\xi}(a)e$, for $a\in A$, belong to $\ker\pi=\ker\sigma$. So $\sigma(e)$ is a projection, nonzero because $e\notin\ker\pi$, and $\sigma(e)\sigma(a)\sigma(e)=\omega_{\pi,\xi}(a)\sigma(e)$. For a unit vector $\eta$ in the range of $\sigma(e)$ we get $\omega_{\sigma,\eta}(a)=\langle\sigma(eae)\eta,\eta\rangle=\omega_{\pi,\xi}(a)$ for all $a\in A$, and $\pi$ and $\sigma$ are equivalent by {prf:ref}`thm-prm-pure-states`(c). So the kernel map is injective. By the definition of the topology of $\widehat A$ it is a homeomorphism. The last claim follows from {prf:ref}`cor-prm-fell-space`.
:::

:::{prf:theorem} Finite-dimensional irreducible representations, IV.1.3.3 of {cite}`Blackadar2006`
:label: thm-prm-finite-dimensional

Let $\pi$ be an irreducible representation of a C*-algebra $A$ on a finite-dimensional space. Then $\pi(A)=B(H_\pi)$. Consequently, a C*-algebra all of whose irreducible representations are finite dimensional is of type I.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.finiteDimensional_representation_surjective`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/LiminaryCharacterization20261113/Helpers/FiniteRepresentationImage.lean#L129-L162); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.isTypeI_of_finiteWeight`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/LiminaryCharacterization20261113/Helpers/FiniteRepresentationImage.lean#L168-L176); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.blackadar_finiteIrreducibles_are_liminal`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/AlgebraWeights.lean#L90-L93).
:::

:::{prf:proof}

The algebra $B=\pi(A)$ is a $*$-subalgebra of $B(H_\pi)$, closed because the space is finite dimensional, and not zero. It contains nonzero projections, namely spectral projections of its self-adjoint elements for nonzero eigenvalues, which are polynomials without constant term in these elements. Let $p\in B$ be a nonzero projection of the smallest possible rank. For $s=s^*\in pBp$, the spectral projections of $s$ for nonzero eigenvalues are in $pBp$ and have rank at most that of $p$, so $s$ is a multiple of $p$. Hence $pBp=\mathbb{C}p$. If $u$ and $v$ were orthogonal unit vectors in the range of $p$, then $\langle\pi(a)u,v\rangle=\langle p\pi(a)pu,v\rangle=0$ for all $a\in A$, and $\pi(A)u$ would be a nonzero invariant subspace orthogonal to $v$. So $p=\theta_{u,u}$ for a unit vector $u$, and $B$ contains $\pi(a)p\pi(b)^*=\theta_{\pi(a)u,\pi(b)u}$ for all $a,b\in A$. Since $\pi(A)u=H_\pi$, it contains all operators of rank one and is equal to $B(H_\pi)$.
:::

% formalisation-note
Every result of this entry is proved in Lean in the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f) (commit `105b2cf`, Lean 4.33.0 with Mathlib), except that the topology of the hulls and the inheritance statements of {prf:ref}`lem-prm-inducing` are split over several declarations. Pure states, quotients and the primitive ideal space are in `Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace`; intertwining operators and vector functionals are in `IrreducibleIntertwiners` and the correspondence of ideals and open sets in `IdealOpenSets` and `SpectrumFellSpace`, all in `Papers/LiminaryCharacterization20261113/Helpers`; the statements about type I algebras in the form used for Moore groups are in `Papers/PedersenFellMooreRanks/Helpers`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In Lean inner products are linear in the second variable, a space is locally compact if every point has a base of compact neighbourhoods, and {prf:ref}`thm-prm-finite-dimensional` is proved from the simplicity of a matrix algebra instead of minimal projections. The converse of {prf:ref}`thm-prm-type-one` for separable algebras, which says that an algebra is of type I if the kernel map is injective, is a theorem of Glimm. It is proved in [](#sec-gli-same-kernel).
