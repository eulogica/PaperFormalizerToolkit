---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-gli-same-kernel)=
# Inequivalent representations with the same kernel

An irreducible representation of a commutative C*-algebra is determined, up to unitary equivalence, by its kernel, because it is evaluation at a point and the kernel consists of the functions that vanish there. For which C*-algebras does this remain true? If $A$ is of type I, that is, if the image of every irreducible representation contains the compact operators, then irreducible representations with the same kernel are equivalent ({prf:ref}`thm-prm-type-one`). A simple C*-algebra has only one primitive ideal, namely $0$. So all its irreducible representations have the same kernel, and one asks how many inequivalent ones there are.

Glimm proved that for separable algebras type I is also necessary {cite}`Glimm1961`: a separable C*-algebra whose irreducible representations are determined by their kernels is of type I (IV.1.5.7 of {cite}`Blackadar2006`). For instance, a simple separable C*-algebra with a unit and of infinite dimension has inequivalent irreducible representations ({prf:ref}`ex-gli-simple`). The definition of type I refers to compact operators, while the condition on kernels does not mention operators at all.

The proof given here compares a given representation with one that it constructs. Let $\rho$ be a faithful irreducible representation of a separable C*-algebra $A$ on $H$, and suppose that $\rho(A)$ does not contain all compact operators. Then $\rho(d)$ has rank larger than one for every nonzero $d\in A$, and Kadison's transitivity theorem yields two nonzero right multiples $d_1$ and $d_2$ of $d$ with $d_1^*d_2=0$ ({prf:ref}`lem-gli-multiples`). The ranges of $\rho(d_1)$ and $\rho(d_2)$ are orthogonal, so a given unit vector cannot be close to both of them, and we may choose one of the two that avoids this vector. We repeat this for each member of a dense sequence of vectors of $H$, and obtain a nested sequence of elements of $A$ that shrinks towards a pure state. No vector of $H$ defines this state. A second requirement at each step ensures that the representation of the pure state is faithful.

Inner products are linear in the first variable, and we use the notation of [](#sec-prm-primitive-ideals). In particular $\widehat A$ is the spectrum and $\operatorname{Prim}(A)$ the primitive ideal space of a C*-algebra $A$ ({prf:ref}`def-lim-spectrum`), $\theta_{p,q}$ is the operator $x\mapsto\langle x,q\rangle p$, and $\mathcal{K}(H)$ is the algebra of compact operators on $H$.

This entry contains:

- [](#sec-gli-orthogonal): operators that vanish on a hyperplane, and orthogonal multiples of an element ({prf:ref}`lem-gli-multiples`);

- [](#sec-gli-nested): pure states defined by nested sequences ({prf:ref}`lem-gli-nested`);

- [](#sec-gli-inequivalent): a second representation ({prf:ref}`thm-gli-inequivalent`), and the characterisation of separable algebras of type I by kernels ({prf:ref}`thm-gli-type-one`).

(sec-gli-orthogonal)=
## Orthogonal multiples

Irreducible representations are those of {prf:ref}`def-kte-irreducible`. The image of a faithful irreducible representation contains either all compact operators or no nonzero compact operator at all. We need the following part of this fact.

:::{prf:lemma} Operators that vanish on a hyperplane
:label: lem-gli-hyperplane

Let $\rho$ be a faithful irreducible representation of a C*-algebra $A$ on $H$. If there are $b\in A$ with $b\neq0$ and $y\in H$ such that $\rho(b)$ vanishes on the orthogonal complement of $y$, then $\mathcal{K}(H)\subseteq\rho(A)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_apply_eq_of_isCompactOperator`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/PedersenFellMooreRanks/Helpers/InequivalentRepresentation.lean#L156-L185).
:::

:::{prf:proof}

As $\rho(b)\neq0$, we have $y\neq0$, and we may assume that $\|y\|=1$. Then $\rho(b)=\theta_{z,y}$ with $z=\rho(b)y\neq0$. Let $p,q\in H$. By {prf:ref}`cor-kte-algebraic` there are $a_1,a_2\in A$ with $\rho(a_1)z=p$ and $\rho(a_2)y=q$. Then

$$
\rho(a_1ba_2^*)=\rho(a_1)\theta_{z,y}\rho(a_2)^*=\theta_{p,q}.
$$

So $\rho(A)$ contains all operators of rank one, hence all operators of finite rank. An injective $*$-homomorphism of C*-algebras is isometric, so $\rho(A)$ is closed. The operators of finite rank are dense in $\mathcal{K}(H)$, so $\mathcal{K}(H)\subseteq\rho(A)$.
:::

For an element $d$ of a C*-algebra $A$ we write $dA=\{da:a\in A\}$.

:::{prf:lemma} Orthogonal multiples
:label: lem-gli-multiples

Let $\rho$ be an irreducible representation of a C*-algebra $A$ on $H$, and let $d\in A$ be an element such that $\rho(d)\neq0$ and $\rho(d)$ does not vanish on the orthogonal complement of any vector of $H$. Then there are nonzero $d_1,d_2\in dA$ with $d_1^*d_2=0$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_orthogonal_multiples`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/PedersenFellMooreRanks/Helpers/InequivalentRepresentation.lean#L97-L151).
:::

:::{prf:proof}

As $\rho(d)^*\neq0$, there is $\eta\in H$ such that $y=\rho(d)^*\eta$ is a unit vector. By assumption there is $w\in H$ with $\langle w,y\rangle=0$ and $\rho(d)w\neq0$. {prf:ref}`thm-kte-transitivity` gives a self-adjoint $a\in A$ with $\rho(a)y=w$. The element $c=dad^*$ is self-adjoint, and

$$
\rho(c)\eta=\rho(d)w\neq0,\qquad\langle\rho(c)\eta,\eta\rangle=\langle w,y\rangle=0 .
$$

Let $c=c_+-c_-$ with positive elements $c_+$ and $c_-$ and $c_+c_-=0$. Both are nonzero. Indeed, if $c_-=0$, then $c=x^*x$ for some $x\in A$, and $0=\langle\rho(c)\eta,\eta\rangle=\|\rho(x)\eta\|^2$ implies $\rho(c)\eta=\rho(x)^*\rho(x)\eta=0$, which is false. If $c_+=0$, the same argument applies to $-c$.

Put $d_1=cc_+=c_+^2$ and $d_2=cc_-=-c_-^2$. These elements belong to $dA$ because $c$ does. They are not zero, since $\|c_\pm^2\|=\|c_\pm\|^2$. Finally, $d_1^*d_2=-c_+^2c_-^2=0$.
:::

:::{prf:lemma} Two orthogonal contractions
:label: lem-gli-contractions

Let $S$ and $T$ be self-adjoint operators on a Hilbert space with $\|S\|\leq1$, $\|T\|\leq1$ and $ST=0$. Then $\|Sx\|^2+\|Tx\|^2\leq\|x\|^2$ for every vector $x$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.norm_sq_add_norm_sq_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/PedersenFellMooreRanks/Helpers/InequivalentRepresentation.lean#L45-L82).
:::

:::{prf:proof}

Let $s=\|Sx\|^2+\|Tx\|^2$ and $z=S^2x+T^2x$. Then $s=\langle z,x\rangle\leq\|z\|\|x\|$. The vectors $S^2x$ and $T^2x$ are orthogonal, because $\langle S^2x,T^2x\rangle=\langle TS^2x,Tx\rangle$ and $TS=(ST)^*=0$. So $\|z\|^2=\|S^2x\|^2+\|T^2x\|^2\leq s$. Hence $s^2\leq s\|x\|^2$, and $s\leq\|x\|^2$.
:::

(sec-gli-nested)=
## Nested sequences

If $K_0\supseteq K_1\supseteq\dots$ are nonempty compact subsets of a Hausdorff space, they have a common point. The noncommutative analogue replaces the sets by positive elements and the point by a pure state. It was used in the proof that primitive ideal spaces are Baire spaces ({prf:ref}`thm-prm-baire`). We isolate the two steps that are needed here.

:::{prf:lemma} Cut-offs
:label: lem-gli-cutoff

Let $y$ be an element of norm one of a C*-algebra $A$ and $b=yy^*$. There are a self-adjoint element $e$ with $\|e\|\leq1$ and an element $d\neq0$ such that $e,d\in bA$ and $ed=d$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.exists_cutoff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/PrimitiveSpectrumBaire.lean#L196-L220).
:::

:::{prf:proof}

We have $b\geq0$ and $\|b\|=1$, so $1$ belongs to the spectrum of $b$. For $t\in[0,1]$ let

$$
h(t)=\max(0,2t-1),\qquad g(t)=\max\bigl(0,\min(1,4t-1)\bigr),
$$

and put $e=g(b)$ and $d=h(b)$. Since $gh=h$, $ed=d$. Since $h(1)=1$, $d\neq0$. Both functions vanish near $0$, so they are of the form $t\mapsto tk(t)$ with $k$ continuous and $k(0)=0$. So $e,d\in bA$.
:::

:::{prf:lemma} Pure states of nested sequences
:label: lem-gli-nested

Let $A$ be a C*-algebra. For $n\in\mathbb{N}$ let $b_n=y_ny_n^*$ with $y_n\in A$ and $\|y_n\|=1$, and let $e_n\in A$ be self-adjoint with $\|e_n\|\leq1$. If $e_nb_{n+1}=b_{n+1}$ and $b_{n+1}\in b_nA$ for all $n$, then there is a pure state $f$ of $A$ with $f(e_n^2)=1$ for all $n$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.exists_isPureState_of_nested`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/PrimitiveSpectrumBaire.lean#L225-L270).
:::

:::{prf:proof}

By induction $b_m\in b_{n+1}A$ for $m>n$, so $e_nb_m=b_m$. Taking adjoints we get $b_me_n=b_m$, and $b_m=e_nb_me_n\leq e_n^2$.

Let $N\in\mathbb{N}$. By {prf:ref}`thm-prm-norm-attained` there is an irreducible representation $\pi$ with $\|\pi(b_N)\|=1$. A weak* limit of vector functionals of unit vectors $\xi$ with $\langle\pi(b_N)\xi,\xi\rangle\to1$ is a quasi-state $f$ with $f(b_N)=1$. For $n<N$ we get $1=f(b_N)\leq f(e_n^2)\leq1$. So the elements $e_n^2$ satisfy the hypothesis of {prf:ref}`lem-prm-peak-states`, which gives the pure state.
:::

(sec-gli-inequivalent)=
## Glimm's theorem

:::{prf:theorem} A second representation
:label: thm-gli-inequivalent

Let $A$ be a separable C*-algebra and $\rho$ a faithful irreducible representation of $A$ on $H$ with $\mathcal{K}(H)\not\subseteq\rho(A)$. Then $A$ has a faithful irreducible representation that is not unitarily equivalent to $\rho$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_faithful_not_unitaryEquivalent`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/PedersenFellMooreRanks/Helpers/InequivalentRepresentation.lean#L208-L348); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_apply_eq_of_isCompactOperator`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/PedersenFellMooreRanks/Helpers/InequivalentRepresentation.lean#L156-L185).
:::

:::{prf:proof}

*Preparations.* The zero ideal $0=\ker\rho$ is a point of $\operatorname{Prim}(A)$. It belongs to every nonempty open subset: such a set has the form $\{Q:J\not\subseteq Q\}$ with an ideal $J\neq0$. By {prf:ref}`thm-prm-topology` $\operatorname{Prim}(A)$ has a countable base. Let $U_0,U_1,\dots$ be a sequence that contains all nonempty members of such a base. The space $H$ is separable, because $H=\rho(A)v$ for every nonzero vector $v$ by {prf:ref}`cor-kte-algebraic`. Let $x_0,x_1,\dots$ be a dense sequence in $H$.

By {prf:ref}`lem-gli-hyperplane`, for $d\neq0$ the operator $\rho(d)$ does not vanish on the orthogonal complement of any vector. So {prf:ref}`lem-gli-multiples` applies to every nonzero element of $A$.

*Construction.* We choose elements $y_n\in A$ of norm one. For $b_n=y_ny_n^*$ let $e_n$ and $d_n$ be the elements of {prf:ref}`lem-gli-cutoff`. The element $y_0$ is arbitrary. The elements will satisfy

- (i) $b_{n+1}\in d_nA$,

- (ii) if $Q\in\operatorname{Prim}(A)$ and $b_{n+1}\notin Q$, then $Q\in U_n$,

- (iii) $\|\rho(e_{n+1})x_n\|^2\leq\frac12\|x_n\|^2$.

Suppose that $y_n$ has been chosen. {prf:ref}`lem-gli-multiples` gives nonzero $c_1,c_2\in d_nA$ with $c_1^*c_2=0$. By {prf:ref}`lem-prm-localisation`, applied to $U_n$, the point $0\in U_n$ and $c_i$, there are $z_i\in c_iA$ of norm one such that $z_iz_i^*\notin Q$ implies $Q\in U_n$. Let $g_i$ be the self-adjoint element that {prf:ref}`lem-gli-cutoff` assigns to $z_iz_i^*$. As $g_i\in z_iz_i^*A$ and $z_1^*z_2\in Ac_1^*c_2A=0$, we have $g_1g_2=g_1^*g_2\in Az_1z_1^*z_2z_2^*A=0$. So {prf:ref}`lem-gli-contractions` gives $\|\rho(g_1)x_n\|^2+\|\rho(g_2)x_n\|^2\leq\|x_n\|^2$, and at least one of the two terms is at most $\frac12\|x_n\|^2$. For this index $i$ we put $y_{n+1}=z_i$, so that $e_{n+1}=g_i$.

*The representation.* By (i) and $e_nd_n=d_n$ we have $e_nb_{n+1}=b_{n+1}$, and $b_{n+1}\in d_nA\subseteq b_nA$. {prf:ref}`lem-gli-nested` gives a pure state $f$ with $f(e_n^2)=1$ for all $n$. Let $\sigma$ be its representation, which is irreducible by {prf:ref}`thm-prm-pure-states`, and $\xi\in H_\sigma$ the unit vector with $f(a)=\langle\sigma(a)\xi,\xi\rangle$. Then $\|\sigma(e_n)\xi\|=1$ for all $n$.

*It is faithful.* Since $e_{n+1}\in b_{n+1}A$ and $\sigma(e_{n+1})\neq0$, $b_{n+1}\notin\ker\sigma$. By (ii) $\ker\sigma\in U_n$ for every $n$. Let $a\in A$ with $a\neq0$. The set $\{Q:\|a+Q\|>0\}$ is open by {prf:ref}`prop-prm-norm-functions` and contains the point $0$, so it contains some $U_n$, and therefore the point $\ker\sigma$. This means that $\sigma(a)\neq0$.

*It is not equivalent to $\rho$.* Suppose that $V\colon H\to H_\sigma$ is a unitary operator with $V\rho(a)=\sigma(a)V$ for all $a\in A$. The unit vector $\zeta=V^*\xi$ satisfies $\|\rho(e_n)\zeta\|=1$ for all $n$. Choose $n$ with $\|\zeta-x_n\|<\frac1{10}$. Then $\|\rho(e_{n+1})x_n\|>\frac9{10}$ and $\|x_n\|<\frac{11}{10}$, so

$$
\tfrac{81}{100}<\|\rho(e_{n+1})x_n\|^2\leq\tfrac12\|x_n\|^2<\tfrac{121}{200}
$$

by (iii), a contradiction.
:::

:::{prf:theorem} Glimm, IV.1.5.7 of {cite}`Blackadar2006`
:label: thm-gli-type-one

For a separable C*-algebra $A$ the following are equivalent.

- (a) $A$ is of type I.

- (b) Irreducible representations of $A$ with the same kernel are unitarily equivalent.

- (c) The kernel map $\widehat A\to\operatorname{Prim}(A)$ is a homeomorphism.

- (d) The spectrum $\widehat A$ is a $T_0$ space.

The implications from (a) to the other three and the equivalence of (b), (c) and (d) hold for all C*-algebras.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.typeI_iff_primitiveKernel_injective`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/PedersenFellMooreRanks/Helpers/TypeIKernelCharacterization.lean#L52-L55); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.typeI_primitiveKernel_injective`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/PedersenFellMooreRanks/Helpers/TypeIKernelCharacterization.lean#L23-L26); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.isTypeIAlgebra_of_primitiveKernel_injective`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/PedersenFellMooreRanks/Helpers/InequivalentRepresentation.lean#L352-L397); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.typeIPrimitiveKernelHomeomorph`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/PedersenFellMooreRanks/Helpers/TypeIKernelCharacterization.lean#L34-L42); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.PrimitiveSpectrumBridge.primitive_t0`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/PedersenFellMooreRanks/Helpers/PrimitiveKernelTopology.lean#L47-L62); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.PrimitiveSpectrumBridge.kernel_injective_of_t0`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/PedersenFellMooreRanks/Helpers/PrimitiveKernelTopology.lean#L84-L89); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.PrimitiveSpectrumBridge.kernelHomeomorph_of_t0`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/PedersenFellMooreRanks/Helpers/PrimitiveKernelTopology.lean#L94-L100).
:::

:::{prf:proof}

{prf:ref}`thm-prm-type-one` contains the implications from (a) to (b) and (c). A subset of $\widehat A$ is open if and only if it is the preimage of an open subset of $\operatorname{Prim}(A)$, and the kernel map is onto. So if it is injective, it is a homeomorphism, and (b) implies (c). As $\operatorname{Prim}(A)$ is a $T_0$ space by {prf:ref}`thm-prm-topology`, (c) implies (d). By {prf:ref}`lem-prm-inducing` (d) implies that the kernel map is injective, which is (b).

Let $A$ be separable and suppose that (b) holds and (a) does not. Then there is an irreducible representation $\pi$ of $A$ on $H$ with $\mathcal{K}(H)\not\subseteq\pi(A)$. Let $q\colon A\to A/\ker\pi$ be the quotient map. By {prf:ref}`thm-prm-quotient` $A/\ker\pi$ is a C*-algebra, and $\pi=\rho\circ q$ for a faithful irreducible representation $\rho$ with $\rho(A/\ker\pi)=\pi(A)$. The algebra $A/\ker\pi$ is separable. By {prf:ref}`thm-gli-inequivalent` it has a faithful irreducible representation $\sigma$ that is not equivalent to $\rho$. The irreducible representations $\pi=\rho\circ q$ and $\sigma\circ q$ of $A$ have the same kernel, and they are not equivalent. This contradicts (b).
:::

:::{prf:example} Simple algebras
:label: ex-gli-simple

Let $A$ be a simple separable C*-algebra with a unit and of infinite dimension, for example the infinite tensor product $\bigotimes_{n\in\mathbb{N}}M_2(\mathbb{C})$. Every irreducible representation $\rho$ of $A$ is faithful. Its space $H$ has infinite dimension, because $\rho$ is injective. If $\rho(A)$ contained $\mathcal{K}(H)$, then $\rho^{-1}(\mathcal{K}(H))$ would be a nonzero closed ideal and thus equal to $A$, and $\rho(1)=1$ would be a compact operator, which is impossible. So by {prf:ref}`thm-gli-inequivalent` no irreducible representation of $A$ is equivalent to all the others.
:::

% formalisation-note
Every theorem and lemma of this entry is proved in Lean in the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/96140d9a32b898f5e01d5fa6dd5d6972c599f55c) (commit `96140d9`, Lean 4.33.0 with Mathlib); {prf:ref}`ex-gli-simple` is not formalised. The lemmas of [](#sec-gli-nested) are in the file `PrimitiveSpectrumBaire` of `Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace`, and the other results in the files `InequivalentRepresentation`, `TypeIKernelCharacterization` and `PrimitiveKernelTopology` of `Papers/PedersenFellMooreRanks/Helpers`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In Lean inner products are linear in the second variable, and in the formal version of {prf:ref}`thm-gli-inequivalent` the hypothesis is that no nonzero element is represented by an operator that vanishes on the orthogonal complement of a vector; {prf:ref}`lem-gli-hyperplane` connects it with the hypothesis given here. The irreducible representations considered are those on Hilbert spaces in the universe of $A$. Until December 2026 the formalisation of {cite}`CodenottiLupiniMilizia2026` assumed the implication from (b) to (a) of {prf:ref}`thm-gli-type-one` as an axiom ({prf:ref}`lem-fmr-type-i-kernels`).
