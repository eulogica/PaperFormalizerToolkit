---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-upm-upper-multiplicity)=
# Upper multiplicity of irreducible representations

Consider continuous functions $f$ on $[0,1]$ with values in the $2\times2$ matrices, and let $A$ be the C*-algebra of those for which $f(0)$ is a scalar matrix $\lambda1$. For $t>0$ the evaluation $\pi_t(f)=f(t)$ is an irreducible representation on $\mathbb{C}^2$, and $\pi_0(f)=\lambda$ is one on $\mathbb{C}$. As $t\to0$ the representations $\pi_t$ converge to $\pi_0$, and each of them approximates two copies of $\pi_0$. If one requires instead only that $f(0)$ is diagonal, the representations $\pi_t$ converge to the two characters $f\mapsto f(0)_{11}$ and $f\mapsto f(0)_{22}$, and approximate one copy of each. How can one count, for an irreducible representation $\pi$ of an arbitrary C*-algebra, the copies of $\pi$ that nearby irreducible representations contain approximately?

Archbold answered this by the upper multiplicity of $\pi$ {cite}`Archbold1994`. One fixes a pure state $\varphi$ given by a unit vector of $H_\pi$, and counts orthonormal vectors in nearby representations whose vector functionals are close to $\varphi$. In the first example above the upper multiplicity of $\pi_0$ is two, in the second it is one. This entry proves the two facts that make the notion useful. The number does not depend on the choice of $\varphi$ (Lemma 2.1 of {cite}`Archbold1994`). And it can be read off from the ranks of the operators $\sigma(a)$, for a single positive element $a$ of the algebra and $\sigma$ near $\pi$ (Theorem 2.5 of {cite}`ArchboldSomersetSpielberg1997`). The first fact rests on the transitivity theorem for unitary elements, the second on excision; both are proved in [](#sec-kte-irreducible-representations). In the study of the rank functions of group C*-algebras ([](#sec-fmr-ranks-moore-groups)) the second fact bounds the Fell rank, and for Moore groups the upper multiplicity is computed in [](#sec-akm-archbold-kaniuth).

Inner products are linear in the first variable. For a representation $\rho$ of $A$ and $v\in H_\rho$, $\omega_{\rho,v}(x)=\langle\rho(x)v,v\rangle$ is the vector functional of $v$ ({prf:ref}`def-prm-pure-state`), and $\widetilde\rho$ is the extension of $\rho$ to the unitisation $\widetilde A$. The spectrum $\widehat A$ carries the topology of {prf:ref}`def-lim-spectrum`. The *rank* of a bounded operator is the dimension of the closure of its range, a natural number or $\infty$.

This entry contains:

- [](#sec-upm-definition): the definition through pure states, and a form of it that is easier to apply ({prf:ref}`prop-upm-working-form`);

- [](#sec-upm-independence): independence of the pure state ({prf:ref}`thm-upm-independence`);

- [](#sec-upm-ranks): the description by ranks of positive elements ({prf:ref}`thm-upm-ranks`).

(sec-upm-definition)=
## Definition

A basic weak* neighbourhood of a functional $\varphi$ on $A$ is given by a finite subset $F$ of $A$ and a number $\tau>0$: it consists of the functionals $\psi$ with $|\varphi(x)-\psi(x)|<\tau$ for all $x\in F$. We call the pair $N=(F,\tau)$ a *test*.

:::{prf:definition} Upper multiplicity, {cite}`Archbold1994`
:label: def-upm-upper-multiplicity

Let $\pi$ be an irreducible representation of a C*-algebra $A$, $\xi\in H_\pi$ a unit vector and $\varphi=\omega_{\pi,\xi}$. For a test $N=(F,\tau)$ and an irreducible representation $\rho$ of $A$ let $d(\rho,\varphi,N)\in\{0,1,2,\dots,\infty\}$ be the supremum of the natural numbers $n$ for which there are orthonormal vectors $v_1,\dots,v_n\in H_\rho$ with

$$
|\varphi(x)-\omega_{\rho,v_i}(x)|<\tau\qquad(x\in F,\ i=1,\dots,n).
$$

It depends only on the class $[\rho]\in\widehat A$. The *upper multiplicity* of $\varphi$ is

$$
M_U(\varphi)=\inf_N\ \inf_{U}\ \sup_{[\rho]\in U}d(\rho,\varphi,N),
$$

where $U$ runs over the open neighbourhoods of $[\pi]$ in $\widehat A$ and $N$ over all tests.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.vectorStateValue`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/UpperMultiplicity.lean#L37-L39); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.PureStateRepresentative`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/UpperMultiplicity.lean#L59-L62); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.PureStateNeighborhood`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/UpperMultiplicity.lean#L87-L90); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.PureStateOrthogonalApproximation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/UpperMultiplicity.lean#L98-L105); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.pureStateApproximationDimension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/UpperMultiplicity.lean#L161-L166); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.pureStateDualDimension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/UpperMultiplicity.lean#L212-L219); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.pureStateNeighborhoodLimsup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/UpperMultiplicity.lean#L240-L246); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.upperMultiplicityOfPureState`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/UpperMultiplicity.lean#L264-L266).
:::

For a fixed test $N$, the inner infimum is the upper limit of $d(\rho,\varphi,N)$ as $[\rho]\to[\pi]$. The vector $\xi$ itself shows that $d(\pi,\varphi,N)\geq1$, so it is at least one.

:::{prf:lemma}
:label: lem-upm-at-least-one

$M_U(\varphi)\geq1$ for every pure state $\varphi=\omega_{\pi,\xi}$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.one_le_upperMultiplicityOfPureState`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/UpperMultiplicity.lean#L269-L273).
:::

:::{prf:proof}

Every neighbourhood $U$ of $[\pi]$ contains $[\pi]$, and $d(\pi,\varphi,N)\geq1$ for every test $N$.
:::

:::{prf:proposition} Working form
:label: prop-upm-working-form

Let $\varphi=\omega_{\pi,\xi}$ be as in {prf:ref}`def-upm-upper-multiplicity`.

- (a) Let $n\in\mathbb{N}$. If for every test $N=(F,\tau)$ and every open neighbourhood $U$ of $[\pi]$ there are $[\rho]\in U$ and orthonormal vectors $v_1,\dots,v_n\in H_\rho$ with $|\varphi(x)-\omega_{\rho,v_i}(x)|<\tau$ for all $x\in F$ and all $i$, then $M_U(\varphi)\geq n$.

- (b) Let $m\in\mathbb{N}$. If $M_U(\varphi)>m$, then for every test $N=(F,\tau)$ there are an irreducible representation $\rho$ of $A$ and orthonormal vectors $v_0,\dots,v_m\in H_\rho$ with $|\varphi(x)-\omega_{\rho,v_i}(x)|<\tau$ for all $x\in F$ and all $i$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.le_upperMultiplicityOfPureState`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/UpperMultiplicityBounds.lean#L24-L37); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_approximation_of_lt_upperMultiplicity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/UpperMultiplicityBounds.lean#L52-L73).
:::

:::{prf:proof}

(a) The hypothesis says that $\sup_{[\rho]\in U}d(\rho,\varphi,N)\geq n$ for all $N$ and $U$. (b) Taking $U=\widehat A$ we get $\sup_{[\rho]\in\widehat A}d(\rho,\varphi,N)>m$, so $d(\rho,\varphi,N)>m$ for some $\rho$. A subfamily of an orthonormal family is orthonormal, so there is a family with exactly $m+1$ members.
:::

(sec-upm-independence)=
## Independence of the pure state

If $\varphi$ and $\psi$ are pure states given by two unit vectors $\xi$ and $\eta$ of the same irreducible representation $\pi$, then $\psi(x)=\varphi(u^*xu)$ for a unitary $u$ of $\widetilde A$, by the theorem of Glimm and Kadison. The unitary acts in every representation of $A$ at the same time, and so it transports the approximating vectors of $\varphi$ to those of $\psi$.

:::{prf:theorem} Independence of the state, Lemma 2.1 of {cite}`Archbold1994`
:label: thm-upm-independence

Let $\pi$ and $\pi'$ be unitarily equivalent irreducible representations of a C*-algebra $A$, and $\xi\in H_\pi$ and $\eta\in H_{\pi'}$ unit vectors. Then $M_U(\omega_{\pi,\xi})=M_U(\omega_{\pi',\eta})$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.upperMultiplicityOfPureState_eq_of_unitary`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/UpperMultiplicity.lean#L370-L376); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_neighborhood_of_unitaryEquivalent`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/UpperMultiplicity.lean#L316-L340).
:::

:::{prf:proof}

Let $\varphi=\omega_{\pi,\xi}$ and $\psi=\omega_{\pi',\eta}$, and let $V\colon H_\pi\to H_{\pi'}$ be a unitary with $V\pi(x)=\pi'(x)V$ for all $x\in A$. By {prf:ref}`thm-kte-unitary-transitivity`(b) there is a unitary $u\in\widetilde A$ with $\widetilde{\pi'}(u)V\xi=\eta$. {prf:ref}`lem-kte-conjugation` gives

$$
\psi(x)=\omega_{\pi',V\xi}(u^*xu)=\varphi(u^*xu)\qquad(x\in A).
$$

Let $N=(F,\tau)$ be a test, and $N'=(\{u^*xu:x\in F\},\tau)$. Let $\rho$ be an irreducible representation and $v_1,\dots,v_n\in H_\rho$ orthonormal vectors with $|\varphi(u^*xu)-\omega_{\rho,v_i}(u^*xu)|<\tau$ for all $x\in F$. By {prf:ref}`lem-kte-conjugation` the vectors $\widetilde\rho(u)v_i$ are orthonormal, and $\omega_{\rho,\widetilde\rho(u)v_i}(x)=\omega_{\rho,v_i}(u^*xu)$. So $|\psi(x)-\omega_{\rho,\widetilde\rho(u)v_i}(x)|<\tau$ for $x\in F$. This proves $d(\rho,\varphi,N')\leq d(\rho,\psi,N)$ for every $\rho$. As $[\pi]=[\pi']$, taking suprema and infima gives $M_U(\varphi)\leq M_U(\psi)$. The other inequality follows by symmetry.
:::

:::{prf:definition} Upper multiplicity of a representation
:label: def-upm-representation

The *upper multiplicity* $M_U(\pi)\in\{1,2,\dots,\infty\}$ of an irreducible representation $\pi$ of a C*-algebra is $M_U(\omega_{\pi,\xi})$ for any unit vector $\xi\in H_\pi$. It depends only on the class $[\pi]\in\widehat A$.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.upperMultiplicity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/UpperMultiplicity.lean#L382-L384); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.upperMultiplicity_eq_of_unitary`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/UpperMultiplicity.lean#L394-L400); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.upperMultiplicity_eq_of_unitVector`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/UpperMultiplicityRank.lean#L143-L145).
:::

(sec-upm-ranks)=
## Ranks of positive elements

Suppose that a positive element $a$ satisfies $\pi(a)\neq0$ and that $\sigma(a)$ has rank at most $k$ for all $\sigma$ near $\pi$. Let $\xi$ be a unit eigenvector of $\pi(a)$ with eigenvalue $\mu\neq0$. Vectors of $H_\sigma$ whose vector functionals are close to that of $\xi$ at $a$ and $a^2$ are approximate eigenvectors of $\sigma(a)$ for the eigenvalue $\mu$. The next lemma says that an operator of rank at most $k$ has at most $k$ orthonormal vectors of this kind.

:::{prf:lemma} Approximate eigenvectors
:label: lem-upm-approximate-eigenvectors

Let $T$ be a bounded operator of rank at most $k$ on a Hilbert space, $x_1,\dots,x_n$ orthonormal vectors, $\mu\in\mathbb{C}$ and $e\geq0$ with $\|Tx_i-\mu x_i\|\leq e$ for all $i$. If $(k+1)e<|\mu|$, then $n\leq k$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.le_of_orthonormal_approximate_eigenvectors`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/UpperMultiplicityRank.lean#L52-L103).
:::

:::{prf:proof}

Suppose that $n\geq k+1$. The restriction of $T$ to the span of $x_1,\dots,x_{k+1}$ is not injective, so there is $v=\sum_{i=1}^{k+1}c_ix_i\neq0$ with $Tv=0$. As $|c_i|\leq\|v\|$,

$$
|\mu|\,\|v\|=\Bigl\|\sum_{i=1}^{k+1}c_i(\mu x_i-Tx_i)\Bigr\|\leq(k+1)e\,\|v\|<|\mu|\,\|v\| ,
$$

a contradiction.
:::

:::{prf:lemma} Two estimates
:label: lem-upm-eigenvectors

- (a) A nonzero self-adjoint operator of finite rank has a unit eigenvector for a nonzero eigenvalue.

- (b) Let $\sigma$ be a representation of a C*-algebra $A$, $v\in H_\sigma$ a unit vector, $a\in A$, $\mu\in\mathbb{C}$ and $\tau\geq0$. If $|\mu-\omega_{\sigma,v}(a)|\leq\tau$ and $\bigl||\mu|^2-\omega_{\sigma,v}(a^*a)\bigr|\leq\tau$, then $\|\sigma(a)v-\mu v\|^2\leq\tau(1+2|\mu|)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_unit_eigenvector`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/UpperMultiplicityRank.lean#L107-L137); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.norm_sub_smul_sq_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/UpperMultiplicityRank.lean#L150-L176).
:::

:::{prf:proof}

(a) Let $T$ be the operator and $W$ its range, a nonzero space of finite dimension. The restriction of $T$ to $W$ has an eigenvector. If its eigenvalue were zero, the vector would belong to the kernel of $T$, which is the orthogonal complement of $W$.

(b) We have $\|\sigma(a)v\|^2=\omega_{\sigma,v}(a^*a)\leq|\mu|^2+\tau$ and $\operatorname{Re}\bigl(\overline\mu\,\omega_{\sigma,v}(a)\bigr)\geq|\mu|^2-|\mu|\tau$. So

$$
\|\sigma(a)v-\mu v\|^2=\|\sigma(a)v\|^2-2\operatorname{Re}\bigl(\overline\mu\,\omega_{\sigma,v}(a)\bigr)+|\mu|^2\leq\tau+2|\mu|\tau .
$$
:::

:::{prf:theorem} Upper multiplicity and ranks, Theorem 2.5 of {cite}`ArchboldSomersetSpielberg1997`
:label: thm-upm-ranks

Let $\pi$ be an irreducible representation of a C*-algebra $A$ and $k$ a positive integer. The following conditions are equivalent:

- (i) $M_U(\pi)\leq k$;

- (ii) there are $a\in A_+$ with $\pi(a)\neq0$ and an open neighbourhood $V$ of $[\pi]$ in $\widehat A$ such that $\operatorname{rank}\sigma(a)\leq k$ for every $[\sigma]\in V$;

- (iii) there are $a\in A_+$ and an open neighbourhood $U$ of $[\pi]$ in $\widehat A$ such that $1\leq\operatorname{rank}\sigma(a)\leq k$ for every $[\sigma]\in U$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.upperMultiplicity_le_of_rank_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/UpperMultiplicityRank.lean#L181-L241); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_rank_le_of_upperMultiplicity_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/UpperMultiplicityRank.lean#L246-L281); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.archboldSomersetSpielberg_theorem_2_5_upperMultiplicity_rank_characterization`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/T8.lean#L41-L56); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.upperMultiplicityCharacterization_proved`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/T8.lean#L102-L126).
:::

:::{prf:proof}

(ii) and (iii) are equivalent: if $a$ and $V$ are as in (ii), then $U=\{[\sigma]\in V:\sigma(a)\neq0\}$ is open and contains $[\pi]$; the converse is clear.

(ii)$\Rightarrow$(i). The operator $\pi(a)$ is self-adjoint, nonzero and of finite rank. By {prf:ref}`lem-upm-eigenvectors`(a) there are a unit vector $\xi\in H_\pi$ and $\mu\neq0$ with $\pi(a)\xi=\mu\xi$. Let $\varphi=\omega_{\pi,\xi}$. Then $\varphi(a)=\mu$ and $\varphi(a^*a)=|\mu|^2$. Consider the test $N=(\{a,a^*a\},\tau)$ with

$$
\tau=\frac{|\mu|^2}{2(k+1)^2(1+2|\mu|)} .
$$

Let $[\sigma]\in V$, and let $v_1,\dots,v_n\in H_\sigma$ be orthonormal vectors with $|\varphi(x)-\omega_{\sigma,v_i}(x)|<\tau$ for $x\in\{a,a^*a\}$. By {prf:ref}`lem-upm-eigenvectors`(b), $\|\sigma(a)v_i-\mu v_i\|\leq e$ with $e=|\mu|/(\sqrt2(k+1))$. Since $(k+1)e<|\mu|$, {prf:ref}`lem-upm-approximate-eigenvectors` gives $n\leq k$. So $d(\sigma,\varphi,N)\leq k$ for every $[\sigma]\in V$, and $M_U(\pi)=M_U(\varphi)\leq k$ by {prf:ref}`thm-upm-independence`.

(i)$\Rightarrow$(ii). Let $\xi\in H_\pi$ be a unit vector and $\varphi=\omega_{\pi,\xi}$. The infima in the definition of $M_U(\varphi)$ are infima of sets of elements of $\{0,1,\dots,\infty\}$, so they are attained: there are a test $N=(F,\tau)$ and an open neighbourhood $V$ of $[\pi]$ with $d(\sigma,\varphi,N)\leq k$ for every $[\sigma]\in V$. By {prf:ref}`thm-kte-excision` there is $b\in A$ with $\pi(b^*b)\neq0$ such that every unit vector $v$ in the closure of the range of $\sigma(b^*b)$, for any representation $\sigma$ of $A$, satisfies $|\varphi(x)-\omega_{\sigma,v}(x)|<\tau$ for all $x\in F$. Let $a=b^*b\in A_+$. If $\sigma(a)$ had rank greater than $k$ for some $[\sigma]\in V$, the closure of its range would contain $k+1$ orthonormal vectors, and all of them would satisfy these inequalities. Then $d(\sigma,\varphi,N)\geq k+1$, a contradiction.
:::

:::{prf:example}
:label: ex-upm-matrix-functions

Let $A_1$ be the algebra of continuous functions $f\colon[0,1]\to M_2(\mathbb{C})$ for which $f(0)$ is a scalar matrix $\lambda1$, and $\pi_0(f)=\lambda$. If $a\in(A_1)_+$ and $\pi_0(a)\neq0$, then $a(0)$ is invertible, so $a(t)$ has rank two for all small $t$. Every neighbourhood of $\pi_0$ contains the evaluations at all sufficiently small $t$. Hence $M_U(\pi_0)\geq2$ by {prf:ref}`thm-upm-ranks`, and the constant function $1$ shows that $M_U(\pi_0)=2$. For $t>0$ the evaluation at $t$ has upper multiplicity one, as one sees from a positive function $a$ that is a projection of rank one near $t$ and vanishes near $0$.

Let $A_2$ be the algebra of continuous functions $f\colon[0,1]\to M_2(\mathbb{C})$ for which $f(0)$ is diagonal, and let $\pi(f)=f(0)_{11}$. The constant function $a$ whose value is the projection onto the first coordinate belongs to $A_2$. It has rank one under all evaluations at $t>0$ and under $\pi$, and rank zero under $f\mapsto f(0)_{22}$. So $M_U(\pi)=1$.
:::

% formalisation-note
Every theorem, proposition and lemma of this entry is proved in Lean in the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks) (commit `acd74a4`, Lean 4.33.0 with Mathlib), in the files `UpperMultiplicity`, `UpperMultiplicityBounds` and `UpperMultiplicityRank` of `Papers/PedersenFellMooreRanks/Helpers` and in `T8` of `Papers/PedersenFellMooreRanks`; {prf:ref}`ex-upm-matrix-functions` is not formalised. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In Lean inner products are linear in the second variable, a pure state is recorded as a unit vector in an irreducible representation, and the irreducible representations considered are those on Hilbert spaces of a fixed universe. In earlier versions of the formalisation of {cite}`CodenottiLupiniMilizia2026` the independence of the state and the description by ranks were axioms ({prf:ref}`lem-fmr-upper-multiplicity-states` and {prf:ref}`thm-fmr-upper-multiplicity`).
