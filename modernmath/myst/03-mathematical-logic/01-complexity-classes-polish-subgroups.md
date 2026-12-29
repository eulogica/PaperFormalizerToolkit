---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-cps-complexity-classes-polish-subgroups)=
# Complexity classes of Polish subgroups

Lupini determined which Borel complexity classes the nonopen Polish subgroups of Polish groups can have, and showed that the class is read off from the Solecki rank and from the position of the subgroup in its last two Solecki subgroups.

A subgroup $H$ of a Polish group $G$ is a Polish subgroup when it carries a Polish group topology with the Borel sets inherited from $G$, as the range of a continuous homomorphism of Polish groups does. Its complexity class in $G$ is also the potential class of its coset relation, so the classification describes the potential classes of the orbit relations of translation actions. For example, inside $\mathbb{R}^{\mathbb{N}}$ the summable sequences form a Polish subgroup of complexity class $\boldsymbol{\Sigma}^0_2$, the null sequences of bounded variation one of class $D(\boldsymbol{\Pi}^0_2)$, and the convergent sequences one of class $\boldsymbol{\Pi}^0_3$ ({prf:ref}`lem-cps-basic-sequence-classes`); and there is a Banach subspace of $\ell_2$ of class $\boldsymbol{\Sigma}^0_3$ ({prf:ref}`cor-cps-sigma3-banach-subspace`), whose coset relation answers a question of Hjorth, Kechris and Louveau (p. 68 of {cite}`HKL1998`).

The results come from Lupini's paper {cite}`LupiniPolishSubgroupsArXiv2026`, the second arXiv version of a corrected and extended form of the article {cite}`LupiniJEMS2026` that incorporates its Corrigendum {cite}`LupiniCorrigendum2026`; all locators below refer to that arXiv version. The paper builds on Solecki's canonical approximation of a Polish subgroup by Polish subgroups {cite}`Solecki1999`, on the theorem of Farah and Solecki relating its length to the least multiplicative class {cite}`FarahSolecki2006`, on the work of Hjorth, Kechris and Louveau on potential classes {cite}`HKL1998`, and, for operator ranges, on Saint Raymond's canonical models {cite}`SaintRaymond1976` and on Banakh, Dobrowolski and Plichko {cite}`BDP2000`. The same paper is expounded, with complete proofs, in the ModernMath entries [Polish subgroups](https://modernmath.com/mathematical-logic/polish-subgroups/), [Complexity classes of Polish subgroups](https://modernmath.com/mathematical-logic/complexity-classes/) and [Operator ranges](https://modernmath.com/mathematical-logic/operator-ranges/); the present entry follows the statements of the Lean formalisation and gives shorter proofs. Throughout, $\mathbb{N}=\{1,2,\ldots\}$, $\omega=\{0,1,\ldots\}$, cosets are left cosets, no normality is assumed unless stated, and ordinal sums are taken in the displayed order, so that $1+\lambda=\lambda$ for an infinite limit ordinal $\lambda$.

This entry contains:

- Polish subgroups, complexity classes, potential complexity and the Borel index, the single fractional index that records the complexity class ([](#sec-cps-polish-subgroups-borel-index));

- the category arguments and Vaught transforms used throughout ([](#sec-cps-category-vaught));

- the identification of the complexity class of a Borel subgroup with the potential class of its coset relation ([](#sec-cps-potential-coset));

- Solecki subgroups and the Solecki rank ([](#sec-cps-solecki-subgroups));

- the transfer of Borel classes between a Solecki subgroup and the ambient group, and the characterisation of the Solecki subgroups as the least subgroups of given multiplicative class ([](#sec-cps-complexity-solecki));

- the local criteria for difference classes and the classification theorem, {prf:ref}`thm-cps-classification-by-stages` ([](#sec-cps-classification));

- Borel maps of coset spaces, and the Solecki subgroups they preserve ([](#sec-cps-coset-maps));

- the equality of the Saint Raymond rank and the Solecki rank ([](#sec-cps-saint-raymond-rank));

- realisations by groups of convergent, summable and bounded-variation sequences indexed by trees ([](#sec-cps-sequence-groups));

- the indices of coset relations classifiable by countable structures ([](#sec-cps-countable-structures));

- Fréchet and Banach subspaces ([](#sec-cps-frechet-banach));

- operator ranges of every successor additive class ([](#sec-cps-additive-ranges));

- operator ranges of the limit-successor difference classes and the complete list of Banach realisations ([](#sec-cps-limit-difference));

- Banach tree spaces with all their Solecki subgroups computed ([](#sec-cps-banach-tree-spaces));

- the four classification theorems for Polish subgroups, non-Archimedean Polish subgroups, Fréchet ranges and Banach ranges ([](#sec-cps-classification-theorems)).

The results are formalised in Lean in the PaperFormalizer toolkit, and each statement links to its declaration.

(sec-cps-polish-subgroups-borel-index)=
## Polish subgroups, potential complexity and the Borel index

Polish subgroups are the subgroups whose coset spaces behave like orbit spaces of Polish group actions. Their intrinsic topology is unique by the automatic continuity of Borel homomorphisms, which also makes every inclusion between Polish subgroups continuous.

:::{prf:theorem} Automatic continuity, Theorem 9.10 of {cite}`Kechris1995`
:label: thm-cps-automatic-continuity

Let $G$ and $H$ be topological groups such that $G$ is a Baire space and $H$ is separable. Every Baire-measurable homomorphism from $G$ to $H$ is continuous.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.kechris_automatic_continuity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/DeliveryCategoryBindings.lean#L21-L22); Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.Literature.kechrisAutomaticContinuity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Foundations/AutomaticContinuity.lean#L51-L84).
:::

:::{prf:proof}

Let $f$ be the homomorphism, $W$ an open neighbourhood of the identity in $H$, and $V$ an open neighbourhood of the identity with $VV^{-1}\subseteq W$. Since $H$ is separable, countably many translates $Vh_n$ cover $H$, and since $G$ is a Baire space, one of the sets $A_n=f^{-1}(Vh_n)$ is not meagre. It has the Baire property, so $A_nA_n^{-1}$ is a neighbourhood of the identity by Pettis's theorem (Theorem 9.9 of {cite}`Kechris1995`), and $f(A_nA_n^{-1})\subseteq VV^{-1}\subseteq W$. So $f$ is continuous at the identity, and hence everywhere.
:::

:::{prf:definition} Polish subgroups, Section 2 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: def-cps-polish-subgroup

Let $G$ be a Polish group. A subgroup $H$ of $G$ is a *Polish subgroup* of $G$ if it is Borel in $G$ and there is a Polish group topology on $H$ whose Borel sets are the traces on $H$ of the Borel subsets of $G$. Such a topology is unique, by {prf:ref}`thm-cps-automatic-continuity`; it is the *intrinsic topology* of $H$, it can be strictly finer than the subspace topology, and $H$ is always regarded as a Polish group with it. Equivalently, $H$ is the range of a continuous homomorphism from a Polish group to $G$. In the descriptive set theory literature these subgroups are called *Polishable*. For a subset $A$ of $H$, $\overline{A}^{\,G}$ denotes its closure in $G$.

The *coset relation* of a subgroup $H\leq G$ is the equivalence relation

$$
x\mathrel{E_H^G}y\quad\Longleftrightarrow\quad x^{-1}y\in H .
$$

If $H$ is a Polish subgroup, $E_H^G$ is the orbit relation of the continuous action $h\cdot x=xh^{-1}$ of $H$ on $G$. A Polish group is *non-Archimedean* if its identity has a neighbourhood basis of open subgroups, and *CLI* if it admits a compatible complete left-invariant metric.

Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.PolishSubgroup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Foundations/PolishSubgroup.lean#L23-L31).
:::

:::{prf:lemma} Lemma 2.1 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-countable-intersection

Let $G$ be a Polish group and let $(G_n)_{n\in\omega}$ be a sequence of Polish subgroups of $G$. Then $G_\omega=\bigcap_{n\in\omega}G_n$ is a Polish subgroup of $G$, and it is non-Archimedean if every $G_n$ is. Suppose moreover that the family $(G_n)_{n\in\omega}$ is downward directed: for all $m,n\in\omega$ there is $k\in\omega$ with $G_k\subseteq G_m\cap G_n$. If $A\subseteq G_\omega$ is dense in $G_n$ for every $n\in\omega$, then $A$ is dense in $G_\omega$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.PolishSubgroup.countable_intersection_polish`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Foundations/IntersectionLemma.lean#L39-L51).
:::

:::{prf:proof}

The group $G_\omega$ is the image of the closed subgroup $Z=\{(x_n)_n\in\prod_nG_n:x_n=x_{n+1}\text{ for all }n\}$ of $\prod_nG_n$ under the continuous injective homomorphism $(x_n)_n\mapsto x_0$, so it is a Polish subgroup; $Z$, and hence $G_\omega$, is non-Archimedean when every $G_n$ is. Through $Z$, a basis of the topology of $G_\omega$ consists of the sets $B=G_\omega\cap U_1\cap\cdots\cap U_r$ with $U_i$ open in some $G_{n_i}$. If $x\in B$, directedness gives $m$ with $G_m\subseteq G_{n_1}\cap\cdots\cap G_{n_r}$; the inclusions $G_m\to G_{n_i}$ are Borel homomorphisms of Polish groups, hence continuous by {prf:ref}`thm-cps-automatic-continuity`. So $G_m\cap U_1\cap\cdots\cap U_r$ is a nonempty open subset of $G_m$, it meets $A$ by density, and such a point lies in $B$ because $A\subseteq G_\omega$.
:::

The complexity of a Polish subgroup is measured by the usual boldface Borel classes, with closed sets at level $\boldsymbol{\Pi}^0_1$ and open sets at level $\boldsymbol{\Sigma}^0_1$.

:::{prf:definition} Complexity classes and potential complexity, Section 3 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: def-cps-complexity-class

Let $X$ be a Polish space and $1\leq\alpha<\omega_1$. The class $D(\boldsymbol{\Pi}^0_\alpha)(X)$ consists of the differences $A\setminus B$ of two sets $A,B\in\boldsymbol{\Pi}^0_\alpha(X)$; it coincides with $D(\boldsymbol{\Sigma}^0_\alpha)(X)$. The *dual* $\check\Gamma$ of a class $\Gamma$ consists of the complements of the sets in $\Gamma$. If $\Gamma$ is not selfdual, $\Gamma$ is the *complexity class* of $A\subseteq X$ if $A\in\Gamma(X)$ and $A\notin\check\Gamma(X)$. For a subset $A$ of a subspace $S$ of $X$, $\Gamma(X)|_S$ denotes the family of traces $B\cap S$ with $B\in\Gamma(X)$.

An equivalence relation $E$ on a standard Borel space $X$ is *potentially* $\Gamma$ if there is a Polish topology on $X$, generating its Borel sets, in which $E\in\Gamma(X\times X)$; equivalently, $E$ is Borel reducible to an equivalence relation in $\Gamma(Y\times Y)$ on some Polish space $Y$. This notion is due to Louveau (Definition 1, p. 152 of {cite}`Louveau1994`).

Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.BorelHierarchy.IsSigma`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Foundations/BorelHierarchy.lean#L31-L35); Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.BorelHierarchy.IsPi`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Foundations/BorelHierarchy.lean#L38-L38); Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.BorelHierarchy.IsDifferencePi`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Foundations/BorelHierarchy.lean#L41-L42); Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.PolishPointclass.Exact`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Foundations/GenericPotentialPointclass.lean#L47-L48).
:::

At a successor rank three complexity classes remain possible for a Polish subgroup, and at ranks $\sigma+1$ with $\sigma$ a successor the additive class $\boldsymbol{\Sigma}^0_{1+\sigma+1}$ is not comparable with the multiplicative class $\boldsymbol{\Pi}^0_{1+\sigma+1}$. To arrange all the classes that occur on one increasing scale, the paper (Subsection 1.2 of {cite}`LupiniPolishSubgroupsArXiv2026`) uses the fractional ordinals and cumulative pointclasses of (Sections 2.1–2.2 of {cite}`LupiniDerivationLength2026`).

:::{prf:definition} Fractional indices and the Borel index, Subsection 1.2 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: def-cps-borel-index

The ordered set $\omega_1[1/2]$ contains $\alpha$ and $\alpha+\tfrac12$ for every $\alpha<\omega_1$, with $\alpha<\alpha+\tfrac12<\alpha+1$. The ordered set $\omega_1^{\mathrm{Ph}}$ contains $\omega_1[1/2]$, the symbols $\alpha+\tfrac12+\varepsilon$ for every $\alpha<\omega_1$, and the symbols $\sigma+\tfrac12-\varepsilon$ for every countable successor $\sigma$, ordered so that, for $\lambda$ zero or a countable limit and $\sigma$ a countable successor,

$$
\lambda<\lambda+\tfrac12<\lambda+\tfrac12+\varepsilon<\lambda+1,\qquad
\sigma<\sigma+\tfrac12-\varepsilon<\sigma+\tfrac12<\sigma+\tfrac12+\varepsilon<\sigma+1 .
$$

These are formal symbols. Addition on the left by a countable ordinal $\beta$ is extended by $\beta+(\alpha+\tfrac12)=(\beta+\alpha)+\tfrac12$ and $\beta+(\alpha+\tfrac12\pm\varepsilon)=(\beta+\alpha)+\tfrac12\pm\varepsilon$. The *cumulative pointclass* $\Gamma_\xi$ of $\xi\in\omega_1^{\mathrm{Ph}}$ is given by the following list, where $\lambda$ is zero or a countable limit, $\sigma$ is a countable successor, and a union means membership in either class:

- $\Gamma_\lambda=\boldsymbol{\Pi}^0_{1+\lambda}$ and $\Gamma_\sigma=\boldsymbol{\Pi}^0_{1+\sigma+1}$;

- $\Gamma_{\lambda+1/2}=\boldsymbol{\Sigma}^0_{1+\lambda+1}$ and $\Gamma_{\lambda+1/2+\varepsilon}=D(\boldsymbol{\Pi}^0_{1+\lambda+1})$;

- $\Gamma_{\sigma+1/2-\varepsilon}=\boldsymbol{\Pi}^0_{1+\sigma+1}\cup\boldsymbol{\Sigma}^0_{1+\sigma+1}$;

- $\Gamma_{\sigma+1/2}=\Gamma_{\sigma+1/2+\varepsilon}=D(\boldsymbol{\Pi}^0_{1+\sigma+1})$.

The family $(\Gamma_\xi)_\xi$ is increasing. The *Borel index* of a Borel subset $A$ of a Polish space $X$ is

$$
\ell_{\boldsymbol{\Delta}}(A;X)=\min\{\xi\in\omega_1^{\mathrm{Ph}}:A\in\Gamma_\xi(X)\},
$$

so that $\ell_{\boldsymbol{\Delta}}(A;X)\leq\xi$ exactly when $A\in\Gamma_\xi(X)$. The value $\sigma+\tfrac12+\varepsilon$, $\sigma$ a successor, is never a least index, so the Borel index lies in

$$
\omega_1^{\boldsymbol{\Delta}}=\omega_1^{\mathrm{Ph}}\setminus\{\sigma+\tfrac12+\varepsilon:\sigma<\omega_1\text{ a successor}\}.
$$

For a Polish subgroup $H$ of a Polish group $G$ one writes $\ell_{\boldsymbol{\Delta}}(G/H)=\ell_{\boldsymbol{\Delta}}(H;G)$. Finally,

$$
\mathcal{I}_{\mathbb{Z}}=\omega_1[1/2]\cup\{\lambda+\tfrac12+\varepsilon:\lambda<\omega_1\text{ zero or a limit}\}
$$

and

$$
\mathcal{I}_{\mathrm{B}}=\omega_1^{\boldsymbol{\Delta}}\setminus\{\lambda:0<\lambda<\omega_1\text{ a limit}\}.
$$

For a nonopen Polish subgroup of Borel index $\xi$, the complexity class is $\Gamma_\xi$ itself for every index except $\sigma+\tfrac12-\varepsilon$, where it is $\boldsymbol{\Sigma}^0_{1+\sigma+1}$ ({prf:ref}`thm-cps-polish-subgroup-classification`).

Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.FractionalOrdinal`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Foundations/FractionalOrdinal.lean#L62-L64); Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.FractionalOrdinal.borelIndex`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Foundations/BorelRankExistence.lean#L109-L110); Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.FractionalOrdinal.IsDeltaIndex`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Foundations/BorelRankExistence.lean#L148-L149); Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.FractionalOrdinal.realizationIndexZ`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/SequenceRealizationIndices.lean#L14-L16); Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.FractionalOrdinal.realizationIndexB`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/SequenceRealizationIndices.lean#L20-L21); Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.CosetComplexity.cosetBorelIndex`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TTheoremPolishableComplexity.lean#L78-L81); Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.ExactFractionalPointclass`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/ExactFractionalPointclass.lean#L15-L30).
:::

(sec-cps-category-vaught)=
## Category arguments and Vaught transforms

Two category tools carry most of the arguments: a Borel map is continuous on a comeagre set, and the Vaught transforms of a Borel set under a group action keep its Borel class. The paper invokes them inside its proofs; they are stated here separately, as in the formalisation.

:::{prf:lemma} Theorem 8.38 of {cite}`Kechris1995`
:label: lem-cps-borel-continuous-comeagre

Let $X$ be a Polish space, $Y$ a second countable space and $f\colon X\to Y$ a Borel map. There is a dense $G_\delta$ subset $C$ of $X$ such that the restriction of $f$ to $C$ is continuous.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.borel_continuousOn_residual`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/DeliveryCategoryBindings.lean#L26-L31).
:::

:::{prf:lemma}
:label: lem-cps-borel-continuous-comeagre-open

Let $G$ be a Polish group, $U$ an open subset of $G$, $Y$ a second countable space and $f\colon U\to Y$ a Borel map. There is a dense $G_\delta$ subset $C$ of $U$ such that the restriction of $f$ to $C$ is continuous.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.borel_continuousOn_residual_open`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/LocalCosetBaireTrace.lean#L53-L64).
:::

:::{prf:proof}

An open subspace of a Polish space is Polish, hence a Baire space; apply {prf:ref}`lem-cps-borel-continuous-comeagre` to $U$.
:::

:::{prf:definition} Vaught transforms, Section 3.2 of {cite}`Gao2009`
:label: def-cps-vaught-transforms

Let a topological group $K$ act on a set $X$, let $U\subseteq K$ be open and $A\subseteq X$. The *Vaught transforms* of $A$ are

$$
A^{\Delta U}=\{x\in X:\{g\in U:g\cdot x\in A\}\text{ is nonmeagre}\}
$$

and

$$
A^{*U}=\{x\in X:\{g\in U:g\cdot x\notin A\}\text{ is meagre}\}.
$$

Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.VaughtTransforms.delta`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Foundations/VaughtTransforms.lean#L28-L29); Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.VaughtTransforms.star`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Foundations/VaughtTransforms.lean#L32-L33).
:::

:::{prf:lemma}
:label: lem-cps-vaught-operations

In the setting of {prf:ref}`def-cps-vaught-transforms`, for every $B\subseteq X$ and every countable family $(A_i)_{i\in I}$ of subsets of $X$,

$$
B^{*U}=X\setminus(X\setminus B)^{\Delta U},\qquad
\Bigl(\bigcap_iA_i\Bigr)^{*U}=\bigcap_iA_i^{*U},\qquad
\Bigl(\bigcup_iA_i\Bigr)^{\Delta U}=\bigcup_iA_i^{\Delta U}.
$$

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.vaught_transform_properties`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/DeliverySoleckiBindings.lean#L18-L24).
:::

:::{prf:proof}

The first identity is the definition. A countable union of subsets of $U$ is meagre exactly when each of them is, which gives the second identity for the complements and the third directly.
:::

:::{prf:theorem} Theorem 3.2.7 of {cite}`Gao2009`
:label: thm-cps-vaught-class-bound

Let a Polish group $K$ act continuously on a Polish space $X$, let $1\leq\alpha<\omega_1$, and let $V\subseteq K$ be nonempty and open. If $A\in\boldsymbol{\Sigma}^0_\alpha(X)$, then $A^{\Delta V}\in\boldsymbol{\Sigma}^0_\alpha(X)$; if $A\in\boldsymbol{\Pi}^0_\alpha(X)$, then $A^{*V}\in\boldsymbol{\Pi}^0_\alpha(X)$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.Literature.gaoVaughtTransformBound`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Foundations/VaughtBounds.lean#L82-L92).
:::

:::{prf:proof}

The second assertion follows from the first by complements, {prf:ref}`lem-cps-vaught-operations`. If $A$ is open, then $A^{\Delta V}=\bigcup_{g\in V}g^{-1}A$, because $V$ is a Baire space, and this set is open. Let $\alpha>1$, assume the assertions below $\alpha$, and write $A=\bigcup_nA_n$ with $A_n\in\boldsymbol{\Pi}^0_{\alpha_n}(X)$ and $\alpha_n<\alpha$. Then $A^{\Delta V}=\bigcup_nA_n^{\Delta V}$. A subset of $V$ with the Baire property is nonmeagre if and only if it is comeagre in a nonempty open subset of $V$; so $A_n^{\Delta V}$ is the union of the sets $A_n^{*W}$, where $W$ runs over the nonempty members of a countable basis that are contained in $V$. These sets are $\boldsymbol{\Pi}^0_{\alpha_n}$ by assumption, and $A^{\Delta V}\in\boldsymbol{\Sigma}^0_\alpha(X)$.
:::

:::{prf:lemma}
:label: lem-cps-full-vaught-bound

Let $H$ be a Polish subgroup of a Polish group $G$, acting on $G$ by $h\cdot x=xh^{-1}$, and let $1\leq\mu<\omega_1$. If $F\in\boldsymbol{\Sigma}^0_\mu(G)$, then $F^{\Delta H}\in\boldsymbol{\Sigma}^0_\mu(G)$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.limit_vaught_transform_bound`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/DeliverySoleckiBindings.lean#L57-L68).
:::

:::{prf:proof}

The action of $H$, with its intrinsic topology, on $G$ is continuous; apply {prf:ref}`thm-cps-vaught-class-bound` with $V=H$.
:::

:::{prf:lemma}
:label: lem-cps-comeagre-restriction

Let a group act on a Polish space $X$, and let $\Gamma$ be a class of sets closed under continuous preimages. If the orbit relation $E$ of the action is potentially $\Gamma$, there is a dense $G_\delta$ subset $W$ of $X$ such that $E\cap(W\times W)\in\Gamma(W\times W)$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.hkl_comeager_restriction`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/DeliveryCategoryBindings.lean#L36-L61).
:::

:::{prf:proof}

By definition there are a Polish topology on $X$ with the same Borel sets in which $E$ is in $\Gamma$; the identity map from the given topology to this one is Borel, hence continuous on a dense $G_\delta$ set $W$ by {prf:ref}`lem-cps-borel-continuous-comeagre`. Then $E\cap(W\times W)$ is the preimage of a set in $\Gamma$ under a continuous map $W\times W\to X\times X$.
:::

(sec-cps-potential-coset)=
## Potential complexity of coset relations

The complexity class of a Polish subgroup coincides with the potential complexity of its coset relation. This is the device through which Borel reductions between coset relations transfer complexity bounds, and it holds for every Borel subgroup, with one argument at all levels: category quantifiers applied to the sections of a single Borel relation.

:::{prf:proposition} Proposition 3.1 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: prop-cps-borel-subgroup-criterion

Let $K$ be a Borel subgroup of a Polish group $P$, let $1\leq\alpha<\omega_1$, and let $\Gamma$ be one of $\boldsymbol{\Sigma}^0_\alpha$, $\boldsymbol{\Pi}^0_\alpha$ and $D(\boldsymbol{\Pi}^0_\alpha)$. Then $E_K^P$ is potentially $\Gamma$ if and only if $K\in\Gamma(P)$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.CosetComplexity.potentialSigma_iff_isSigma_of_borel`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/BorelSubgroupCriterion.lean#L129-L136); Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.CosetComplexity.prop_borel_multiplicative`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/BorelSubgroupMultiplicative.lean#L75-L83); Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.CosetComplexity.potentialDifferencePi_iff_isDifferencePi_of_borel`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/BorelSubgroupCriterion.lean#L139-L146).
:::

:::{prf:proof}

If $K\in\Gamma(P)$, then $E_K^P$ is the preimage of $K$ under the continuous map $(x,y)\mapsto x^{-1}y$. Conversely, let $f\colon P\to Y$ be a Borel reduction of $E_K^P$ to an equivalence relation $F\in\Gamma(Y\times Y)$ on a Polish space $Y$. By {prf:ref}`lem-cps-borel-continuous-comeagre` there is a comeagre $G_\delta$ set $C\subseteq P$ on which $f$ is continuous, so there is $B\in\Gamma(P\times P)$ with $B\cap(C\times C)=E_K^P\cap(C\times C)$. The set $A=\{(h,x):(x,xh)\in B\}$ is in $\Gamma(P\times P)$. For fixed $h$ the set $C\cap Ch^{-1}$ is comeagre, and for $x$ in it $(h,x)\in A$ exactly when $h\in K$. Hence $K=\{h:\exists^*x\,(h,x)\in A\}=\{h:\forall^*x\,(h,x)\in A\}$, and the category quantifiers keep $\boldsymbol{\Sigma}^0_\alpha$ and $\boldsymbol{\Pi}^0_\alpha$ sets in their classes (Exercises 22.22–22.23 of {cite}`Kechris1995`). If $A=Q\setminus R$ with $Q,R\in\boldsymbol{\Pi}^0_\alpha$, the same argument gives $K=\{h:\forall^*x\,(h,x)\in Q\}\setminus\{h:\exists^*x\,(h,x)\in R\}$.
:::

:::{prf:lemma} Lemma 3.2 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-dual-difference

Let $H$ be a Polish subgroup of a Polish group $G$ and $1\leq\alpha<\omega_1$. If $H$ belongs to the dual class of $D(\boldsymbol{\Pi}^0_\alpha)$ in $G$, then $H$ is $\boldsymbol{\Pi}^0_\alpha$ or $\boldsymbol{\Sigma}^0_\alpha$ in $G$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.PolishSubgroup.dualDifference_collapse`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Foundations/DifferenceLemma.lean#L25-L32).
:::

:::{prf:proof}

Write $H=A\cup B$ with $A\in\boldsymbol{\Sigma}^0_\alpha(G)$ and $B\in\boldsymbol{\Pi}^0_\alpha(G)$, and take the Vaught transforms for the translation action of $H$ on $G$ ({prf:ref}`def-cps-vaught-transforms`). Both $A^{\Delta H}$ and $B^{*H}$ are $H$-invariant and contained in $H$, and every $x\in H$ lies in one of them, because the sets of $h\in H$ sending $x$ into $A$ and into $B$ cover $H$. Hence $H=A^{\Delta H}$ or $H=B^{*H}$, and {prf:ref}`thm-cps-vaught-class-bound` gives the classes.
:::

:::{prf:theorem} Theorem 3.3 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: thm-cps-potential-coset-complexity

Let $H$ be a Polish subgroup of a Polish group $G$.

1. $E_H^G$ is potentially $\boldsymbol{\Pi}^0_2$ if and only if $H$ is closed in $G$.
1. $E_H^G$ is potentially $\boldsymbol{\Sigma}^0_2$ if and only if $H\in\boldsymbol{\Sigma}^0_2(G)$.

1. For every $1\leq\alpha<\omega_1$ and $\Gamma\in\{\boldsymbol{\Sigma}^0_\alpha,\boldsymbol{\Pi}^0_\alpha,D(\boldsymbol{\Pi}^0_\alpha)\}$, $E_H^G$ is potentially $\Gamma$ if and only if $H\in\Gamma(G)$.

In fractional notation, for every $\xi\in\omega_1^{\mathrm{Ph}}$, $E_H^G$ is potentially $\Gamma_\xi$ if and only if $H\in\Gamma_\xi(G)$, if and only if $\ell_{\boldsymbol{\Delta}}(G/H)\leq\xi$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.CosetComplexity.theorem_polishable_complexity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TTheoremPolishableComplexity.lean#L85-L100).
:::

:::{prf:proof}

Items (2) and (3) are instances of {prf:ref}`prop-cps-borel-subgroup-criterion`. By Item (3), $E_H^G$ is potentially $\boldsymbol{\Pi}^0_2$ exactly when $H$ is $G_\delta$ in $G$, and a $G_\delta$ subgroup is closed: it is a dense $G_\delta$ subset of the Polish group $\overline{H}^{\,G}$, so any two of its cosets there are comeagre and cannot be disjoint. The fractional form follows by applying these equivalences to each cumulative pointclass; at a lower half-step the pointclass is a union, and membership, or potential membership, means membership in one of its two constituents.
:::

In case (2) the difference class cannot replace the additive one.

:::{prf:example} Bounded variation, Example 3.4 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: ex-cps-bounded-variation

Let $\mathrm{bv}_0$ be the group of the real sequences $x$ that tend to $0$ and have finite variation $\|x\|_{\mathrm{var}}=\sum_n|x_n-x_{n+1}|$. It is a Polish subgroup of $\mathbb{R}^{\mathbb{N}}$ and belongs to $D(\boldsymbol{\Pi}^0_2)(\mathbb{R}^{\mathbb{N}})$, but its coset relation is not potentially $\boldsymbol{\Sigma}^0_2$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.RealBVExample.example_bv`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/RealBVExample.lean#L58-L67); Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.RealBVExample.mem_bv0Polish_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/RealBVExample.lean#L30-L39).
:::

:::{prf:proof}

The map $(a_n)_n\mapsto(\sum_{k\geq n}a_k)_n$ is an isometric isomorphism of $\ell_1$ onto $\mathrm{bv}_0$ with the norm $\|\cdot\|_{\mathrm{var}}$, and the inclusion of $\mathrm{bv}_0$ in $\mathbb{R}^{\mathbb{N}}$ is continuous; so $\mathrm{bv}_0$ is a Polish subgroup. The sequences of finite variation form a $\boldsymbol{\Sigma}^0_2$ set, since the sets of the sequences of variation at most $C$ are closed, and all of them converge. So $\mathrm{bv}_0$ is the intersection of this set and of the $G_\delta$ set of the sequences with $\liminf_n|x_n|=0$.

Suppose that $\mathrm{bv}_0=\bigcup_jF_j$ with sets $F_j$ closed in $\mathbb{R}^{\mathbb{N}}$. By the Baire category theorem in $\mathrm{bv}_0$ there are $z\in\mathrm{bv}_0$, $c>0$ and $j$ such that $F_j$ contains $z+x$ whenever $\|x\|_{\mathrm{var}}\leq c$. The sequences $x^{(m)}$ with the value $c$ at the indices $n\leq m$ and $0$ elsewhere have variation $c$ and converge in $\mathbb{R}^{\mathbb{N}}$ to the constant sequence $c$. So $F_j$ contains $z+(c,c,\dots)$, which does not tend to $0$, a contradiction. Hence $\mathrm{bv}_0$ is not $\boldsymbol{\Sigma}^0_2$, and {prf:ref}`prop-cps-borel-subgroup-criterion` applies.
:::

The formalisation also uses the following direct consequences at the lowest levels.

:::{prf:lemma}
:label: lem-cps-potentially-open-countable

Let $H$ be a subgroup of a Polish group $G$. If $E_H^G$ is potentially $\boldsymbol{\Sigma}^0_1$, then $G/H$ is countable.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.potential_open_countably_many_classes`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/DeliveryCategoryBindings.lean#L65-L69).
:::

:::{prf:proof}

In a Polish topology on $G$, with the same Borel sets, in which $E_H^G$ is open, each coset is a section of an open set and so is open. The cosets are pairwise disjoint nonempty open sets of a separable space, so there are countably many of them.
:::

:::{prf:lemma}
:label: lem-cps-potentially-closed-smooth

Let $H$ be a Polish subgroup of a Polish group $G$. If $E_H^G$ is potentially $\boldsymbol{\Pi}^0_2$, there is a Borel map $c\colon G\to 2^{\mathbb{N}}$ with $x\mathrel{E_H^G}y$ if and only if $c(x)=c(y)$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.potential_pi2_smoothness`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/DeliveryCategoryBindings.lean#L89-L148).
:::

:::{prf:proof}

By {prf:ref}`thm-cps-potential-coset-complexity`(1), $H$ is closed, so every coset $xH$ is closed. For a countable basis $(B_n)_n$ of $G$ put $c(x)(n)=1$ if $xH$ meets $B_n$; the set of such $x$ is the open set $B_nH$. Distinct closed cosets are separated by some $B_n$, so $c$ is a Borel reduction to equality.
:::

The version of the paper followed by the formalisation also records two variants of {prf:ref}`thm-cps-potential-coset-complexity` that are not in its arXiv version: one for the orbit relation of an arbitrary continuous action, one for the restriction of a coset relation to an open set.

:::{prf:proposition}
:label: prop-cps-orbit-classes-comeagre

Let a Polish group $K$ act continuously on a Polish space $X$ with orbit relation $E$, and let $\alpha<\omega_1$.

1. If $\alpha\geq2$ and $E$ is potentially $\boldsymbol{\Pi}^0_\alpha$, then comeagre many orbits are $\boldsymbol{\Pi}^0_\alpha$ in $X$.
1. If $\alpha\geq3$ and $E$ is potentially $\boldsymbol{\Sigma}^0_\alpha$, then comeagre many orbits are $\boldsymbol{\Sigma}^0_\alpha$ in $X$.

1. If $\alpha\geq2$ and $E$ is potentially $D(\boldsymbol{\Pi}^0_\alpha)$, then comeagre many orbits are $D(\boldsymbol{\Pi}^0_\alpha)$ in $X$.
1. If $\alpha\geq3$ and $E$ is potentially in the dual class of $D(\boldsymbol{\Pi}^0_\alpha)$, then comeagre many orbits are $\boldsymbol{\Pi}^0_\alpha$ or $\boldsymbol{\Sigma}^0_\alpha$ in $X$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.PotentialOrbitComplexity.proposition_hkl`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/PolishSubgroupLemmas.lean#L78-L88).
:::

:::{prf:proof}

{prf:ref}`lem-cps-comeagre-restriction` gives a dense $G_\delta$ set $W$ on which $E$ is relatively in the given class. For comeagre many $x\in W$ the set of $g\in K$ with $g\cdot x\in W$ is comeagre, and for such $x$ the orbit $K\cdot x$ is recovered from its trace $K\cdot x\cap W$, a relatively $\boldsymbol{\Pi}^0_\alpha$, $\boldsymbol{\Sigma}^0_\alpha$, difference or dual difference set in $W$, as the transform $(\cdot)^{*K}$ or $(\cdot)^{\Delta K}$ of the corresponding pieces ({prf:ref}`def-cps-vaught-transforms`); intersecting with the $G_\delta$ set $W$ keeps these classes because $\alpha\geq2$, and $\alpha\geq3$ for the additive pieces. In the dual difference case the trace is a union of a $\boldsymbol{\Sigma}^0_\alpha$ and a $\boldsymbol{\Pi}^0_\alpha$ piece, and the orbit equals the transform of one of them, as in the proof of {prf:ref}`lem-cps-dual-difference`. {prf:ref}`thm-cps-vaught-class-bound` bounds the classes of the transforms.
:::

:::{prf:definition}
:label: def-cps-local-coset-relation

For a subgroup $H$ of a Polish group $G$ and an open set $U\subseteq G$, the *local coset relation* is the restriction $E_H^G\cap(U\times U)$ of $E_H^G$ to $U$, an equivalence relation on the Polish space $U$.

Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.localCosetRel`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/LocalCosetBaireTrace.lean#L30-L32).
:::

:::{prf:corollary}
:label: cor-cps-local-coset-complexity

Let $H$ be a Polish subgroup of a Polish group $G$, let $U\subseteq G$ be nonempty and open, let $1\leq\alpha<\omega_1$ and $\Gamma\in\{\boldsymbol{\Sigma}^0_\alpha,\boldsymbol{\Pi}^0_\alpha,D(\boldsymbol{\Pi}^0_\alpha)\}$. The local coset relation of $H$ on $U$ is potentially $\Gamma$ if and only if $H\in\Gamma(G)$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.cor_local_coset_complexity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TCorLocalCosetComplexity.lean#L88-L98).
:::

:::{prf:proof}

If $H\in\Gamma(G)$, the local relation is the preimage of $H$ under $(x,y)\mapsto x^{-1}y$ on $U\times U$. Conversely, the category argument of {prf:ref}`prop-cps-borel-subgroup-criterion`, run inside $U$ with the comeagre set of {prf:ref}`lem-cps-borel-continuous-comeagre-open`, shows that the trace of $H$ on some open neighbourhood $V$ of the identity is relatively in $\Gamma$. The translates $hV$, $h\in H$, together with the complement of $\overline{H}^{\,G}$ form an open cover of $G$ on each member of which $H$ is relatively in $\Gamma$, and such local bounds glue along a countable subcover to $H\in\Gamma(G)$.
:::

Above the limit levels the multiplicative classes collapse, by a theorem of Farah and Solecki; the paper records it as its Proposition 3.5, a reformulation of the cited corollary.

:::{prf:proposition} Farah–Solecki, Corollary 3.4 of {cite}`FarahSolecki2006`
:label: prop-cps-farah-solecki-collapse

Let $H$ be a Polish subgroup of a Polish group $G$ and let $\lambda<\omega_1$ be zero or a limit ordinal. If $H\in\boldsymbol{\Pi}^0_{1+\lambda+1}(G)$, then $H\in\boldsymbol{\Pi}^0_{1+\lambda}(G)$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.farahSoleckiLimitReduction`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/CitedGates.lean#L23-L25).
:::

(sec-cps-solecki-subgroups)=
## Solecki subgroups

Solecki's canonical approximation connects the intrinsic topology of a Polish subgroup with the Borel structure of the ambient group. Its first step rests on the following lemma.

:::{prf:lemma} Solecki, Lemma 2.3 of {cite}`Solecki1999`
:label: lem-cps-solecki-first-stage

Let $H$ be a Polish subgroup of a Polish group $G$, and let

$$
s_1^H(G)=\bigcap_V\ \bigcup_{z_0,z_1\in H}\bigl(z_0\overline{V}^{\,G}\cap\overline{V}^{\,G}z_1\bigr),
$$

where $V$ ranges over the open neighbourhoods of the identity in $H$. Then $s_1^H(G)$ is a Polish subgroup of $G$ that belongs to $\boldsymbol{\Pi}^0_3(G)$ and contains $H$ as a dense subgroup, and $A\cap s_1^H(G)$ is comeagre in $s_1^H(G)$ for every $A\in\boldsymbol{\Pi}^0_3(G)$ containing $H$. For a suitable decreasing basis $(V_k)_k$ of symmetric open identity neighbourhoods of $H$, a sequence $(u_n)_n$ converges to $g$ in $s_1^H(G)$ if and only if for every $k$, eventually $g^{-1}u_n\in\overline{V_k}^{\,G}$ and $u_ng^{-1}\in\overline{V_k}^{\,G}$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.solecki_first_stage_source`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/SoleckiFirstStageSource.lean#L28-L41); Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.Literature.soleckiFirstStage`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/SoleckiPublishedInputs.lean#L32-L33).
:::

:::{prf:proof}

The inclusion of $H$ in $G$ is continuous by {prf:ref}`thm-cps-automatic-continuity`. Let $(V_k)_k$ be a basis of symmetric open identity neighbourhoods of $H$ with $V_{k+1}^3\subseteq V_k$, and put $C_k=\overline{V_k}^{\,G}$ and $S=s_1^H(G)$, so that $S=\bigcap_k(HC_k\cap C_kH)$, $C_k=C_k^{-1}$ and $C_{k+1}^3\subseteq C_k$.

*Group topology.* Let $x,y\in S$ and $k\in\mathbb{N}$, and write $y=hc$ with $h\in H$ and $c\in C_{k+1}$. There is $m$ with $h^{-1}V_mh\subseteq V_{k+1}$, hence $h^{-1}C_mh\subseteq C_{k+1}$. If $x=h'c'$ with $h'\in H$ and $c'\in C_m$, then $xy=h'h(h^{-1}c'h)c\in HC_{k+1}^2\subseteq HC_k$. The other side is similar, and $S$ is a subgroup. The same computation gives $x C_mx^{-1}\subseteq C_k$ for suitable $m$, so the sets $C_k\cap S$ are a basis at the identity of a group topology on $S$. It is finer than the topology of $G$, the inclusion of $H$ in $S$ is continuous, and $H$ is dense in $S$, since every element of $S$ lies in $hC_k$ for some $h\in H$. A two-sided Cauchy sequence of $S$ converges in $G$; as the sets $C_k$ are closed in $G$, its limit lies in $S$ and is its limit in $S$. So $S$ is a Polish group and a Polish subgroup of $G$. The description of convergence is the definition of the topology.

*Complexity.* If $D$ is a countable dense subset of $H$, then $HC_{k+1}\subseteq DC_k$ and $C_{k+1}H\subseteq C_kD$. So $S=\bigcap_k(DC_k\cap C_kD)$, a countable intersection of $\boldsymbol{\Sigma}^0_2$ sets.

*Category.* Let $A\in\boldsymbol{\Sigma}^0_2(G)$ contain $H$, say $A=\bigcup_jF_j$ with $F_j$ closed. By the Baire category theorem in $H$, every nonempty open subset of $H$ contains a set $hV_k$ that is contained in one of the $F_j$, and then $hC_k\subseteq F_j$. The sets $hC_k\cap S$ have nonempty interior in $S$, and $H$ is dense in $S$; so $A\cap S$ contains a dense open subset of $S$. A set in $\boldsymbol{\Pi}^0_3(G)$ is a countable intersection of $\boldsymbol{\Sigma}^0_2$ sets, which gives the last assertion.
:::

In particular, the sets $\overline{Wx}^{\,G}\cap s_1^H(G)$, with $W$ an open identity neighbourhood in $H$, form a neighbourhood basis of $x$ in $s_1^H(G)$, and $s_1^H(G)$ is the smallest $\boldsymbol{\Pi}^0_3$ subgroup of $G$ containing $H$.

:::{prf:definition} Solecki subgroups and the Solecki rank, Section 4 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: def-cps-solecki-subgroups

Let $H$ be a Polish subgroup of a Polish group $G$. The *first Solecki subgroup* $s_1^H(G)$ is the Polish subgroup of {prf:ref}`lem-cps-solecki-first-stage`, with its intrinsic topology. The *Solecki subgroups* of $G$ relative to $H$ are defined by

$$
s_0^H(G)=\overline{H}^{\,G},\qquad s_{\xi+1}^H(G)=s_1^H\bigl(s_\xi^H(G)\bigr),\qquad s_\lambda^H(G)=\bigcap_{\xi<\lambda}s_\xi^H(G)
$$

for nonzero limits $\lambda<\omega_1$; at successor steps $s_1^H$ is computed in the Polish group $s_\xi^H(G)$, and at limits the intersection carries the Polish topology of {prf:ref}`lem-cps-countable-intersection`. Each $s_\xi^H(G)$ is a Polish subgroup of $G$ containing $H$ as a dense subgroup, the sequence is decreasing, and it reaches $H$ at a countable stage (Theorem 2.1 of {cite}`Solecki1999`). The least $\rho$ with $s_\rho^H(G)=H$ is the *Solecki rank* $\operatorname{rank}_{\mathrm{Sol}}(H,G)$.

Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.soleckiFirst`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/SoleckiTopology.lean#L27-L33); Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.soleckiFirstTopology`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/SoleckiTopology.lean#L44-L48); Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.soleckiRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TThmSaintRaymondRank.lean#L103-L104).
:::

:::{prf:lemma} Lemma 4.1 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-nonarchimedean-first-stage

Let $H$ be a non-Archimedean Polish subgroup of a Polish group $G$. The sets $\overline{W}^{\,G}\cap s_1^H(G)$, with $W$ an open subgroup of $H$, form a neighbourhood basis of the identity in $s_1^H(G)$. In particular, $s_1^H(G)$ is non-Archimedean.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.non_archimedean_solecki`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/SoleckiFirstNonarchimedean.lean#L15-L24).
:::

:::{prf:proof}

The first assertion is the basis description following {prf:ref}`lem-cps-solecki-first-stage`, since the open subgroups of $H$ are cofinal among its identity neighbourhoods. If $W$ is an open subgroup of $H$, then $\overline{W}^{\,G}\cap s_1^H(G)$ is a subgroup of $s_1^H(G)$ with nonempty interior, hence open.
:::

:::{prf:lemma} Lemma 4.2 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-first-stage-criterion

Let $N$ and $H$ be Polish subgroups of a Polish group $G$ such that

1. $N\subseteq H$ and $N$ is dense in the Polish group $H$;
1. for every open identity neighbourhood $V$ of $N$, the set $\overline{V}^{\,G}\cap H$ contains an open identity neighbourhood of $H$.

If $A\in\boldsymbol{\Pi}^0_3(G)$ contains $N$, then $A\cap H$ is comeagre in $H$. In particular $H\subseteq s_1^N(G)$, and if moreover $H\in\boldsymbol{\Pi}^0_3(G)$, then $H=s_1^N(G)$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.characterize_solecki`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TLemmaCharacterizeSolecki.lean#L92-L134).
:::

:::{prf:proof}

It suffices to treat $A\in\boldsymbol{\Sigma}^0_2(G)$, say $A=\bigcup_kL_k$ with $L_k$ closed, since a $\boldsymbol{\Pi}^0_3$ set is a countable intersection of such sets. Let $U\subseteq H$ be nonempty and open. As $N$ is dense in $H$, $U\cap N$ is nonempty and open in $N$, and by the Baire category theorem some $L_k\cap U\cap N$ is nonmeagre in $N$; so $Vx\subseteq L_k\cap U\cap N$ for some $x\in N$ and some open identity neighbourhood $V$ of $N$. Then $\overline{Vx}^{\,G}\subseteq L_k$, and by (2) there is an open identity neighbourhood $W$ of $H$ with $Wx\subseteq L_k$. Thus every nonempty open subset of $H$ contains a point in the interior of $A\cap H$, and $A\cap H$ contains a dense open subset of $H$. Applied to the $\boldsymbol{\Pi}^0_3$ set $s_1^N(G)$, this gives $H\subseteq s_1^N(G)$; if $H$ is $\boldsymbol{\Pi}^0_3$, minimality of $s_1^N(G)$ ({prf:ref}`lem-cps-solecki-first-stage`) gives equality.
:::

:::{prf:lemma} Lemma 4.3 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-solecki-subgroups-of-products

For every $n\in\omega$ let $N_n$ be a Polish subgroup of a Polish group $G_n$, and put $G=\prod_nG_n$ and $N=\prod_nN_n$. Then $s_\gamma^N(G)=\prod_ns_\gamma^{N_n}(G_n)$ for every $\gamma<\omega_1$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.characterize_solecki_product`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/SoleckiProductStages.lean#L79-L86).
:::

:::{prf:proof}

By induction on $\gamma$ it suffices to treat $\gamma=1$. The product $H=\prod_ns_1^{N_n}(G_n)$ is a $\boldsymbol{\Pi}^0_3$ Polish subgroup of $G$ containing $N$ as a dense subgroup. An identity neighbourhood of $N$ contains a basic one $\prod_{i<n}V_i$ restricting finitely many coordinates, and $\overline{V_i}^{\,G_i}\cap s_1^{N_i}(G_i)$ contains an identity neighbourhood $W_i$ of $s_1^{N_i}(G_i)$; so $\overline{V}^{\,G}\cap H$ contains the identity neighbourhood $\prod_{i<n}W_i$ of $H$. {prf:ref}`lem-cps-first-stage-criterion` gives $H=s_1^N(G)$.
:::

(sec-cps-complexity-solecki)=
## Borel classes in the Solecki subgroups

The Solecki subgroups let one move Borel classes between a stage and the ambient group: a set of class $1+\beta$ in the stage $s_\alpha^H(G)$ is the trace of a set of class $1+\alpha+\beta$ in $G$, and conversely for invariant sets. The basic estimates come from the proof of the theorem of Farah and Solecki (Theorem 3.1 of {cite}`FarahSolecki2006`).

:::{prf:lemma} proof of Theorem 3.1 of {cite}`FarahSolecki2006`
:label: lem-cps-stage-open-sets

Let $H$ be a Polish subgroup of a Polish group $G$ and $\alpha<\omega_1$. Every open subset of $s_\alpha^H(G)$ belongs to $\boldsymbol{\Sigma}^0_{1+\alpha}(G)|_{s_\alpha^H(G)}$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.solecki_open_set_bound`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/DeliverySoleckiBindings.lean#L31-L35).
:::

:::{prf:lemma} Claim 3.3 in the proof of Theorem 3.1 of {cite}`FarahSolecki2006`
:label: lem-cps-stage-vaught-base

Let $H$ be a Polish subgroup of a Polish group $G$, acting on $G$ by left translation, let $\alpha<\omega_1$ and let $U\subseteq H$ be open. If $A\in\boldsymbol{\Sigma}^0_{1+\alpha}(G)$, then $A^{\Delta U}\cap s_\alpha^H(G)$ is open in $s_\alpha^H(G)$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.solecki_vaught_base_bound`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/DeliverySoleckiBindings.lean#L39-L46).
:::

:::{prf:lemma} proof of Theorem 3.1 of {cite}`FarahSolecki2006`
:label: lem-cps-stage-upper-bound

Let $H$ be a Polish subgroup of a Polish group $G$ and $\alpha<\omega_1$. Then $s_\alpha^H(G)\in\boldsymbol{\Pi}^0_{1+\alpha+1}(G)$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.solecki_stage_upper_bound`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/DeliverySoleckiBindings.lean#L50-L52).
:::

In the paper these three facts are quoted for $\alpha$ at most the Solecki rank and extended beyond it because the stages are then constant; the formalisation proves them for every $\alpha$ by a simultaneous induction.

:::{prf:lemma} Lemma 5.1 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-unrelativize

Let $H$ be a Polish subgroup of a Polish group $G$ and $\alpha,\beta<\omega_1$. Then

$$
\boldsymbol{\Sigma}^0_{1+\beta}\bigl(s_\alpha^H(G)\bigr)\subseteq\boldsymbol{\Sigma}^0_{1+\alpha+\beta}(G)|_{s_\alpha^H(G)},\qquad
\boldsymbol{\Pi}^0_{1+\beta}\bigl(s_\alpha^H(G)\bigr)\subseteq\boldsymbol{\Pi}^0_{1+\alpha+\beta}(G)|_{s_\alpha^H(G)}.
$$

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.unrelativize`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/Relativize.lean#L166-L176).
:::

:::{prf:proof}

The case $\beta=0$ is {prf:ref}`lem-cps-stage-open-sets` and its complements; the general case follows by induction on $\beta$, since traces commute with countable unions and complements.
:::

:::{prf:lemma} Lemma 5.2 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-relativize

Let $H$ be a Polish subgroup of a Polish group $G$, acting on $G$ by left translation, let $\alpha,\beta<\omega_1$ and let $U\subseteq H$ be open. If $A\in\boldsymbol{\Sigma}^0_{1+\alpha+\beta}(G)$ and $B\in\boldsymbol{\Pi}^0_{1+\alpha+\beta}(G)$, then

$$
A^{\Delta U}\cap s_\alpha^H(G)\in\boldsymbol{\Sigma}^0_{1+\beta}\bigl(s_\alpha^H(G)\bigr),\qquad
B^{*U}\cap s_\alpha^H(G)\in\boldsymbol{\Pi}^0_{1+\beta}\bigl(s_\alpha^H(G)\bigr).
$$

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.relativize`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/Relativize.lean#L45-L122).
:::

:::{prf:proof}

For $\beta=0$ the assertion about $A$ is {prf:ref}`lem-cps-stage-vaught-base`, and the one about $B$ follows by complements ({prf:ref}`lem-cps-vaught-operations`). For larger $\beta$ one inducts on $\beta$ with the usual calculus of Vaught transforms: complements exchange the two transforms, $(\cdot)^{*U}$ commutes with countable intersections, and $A^{\Delta U}$ is the union of the transforms $A^{*V}$ over basic open $V\subseteq U$ (Propositions 3.2.5–3.2.6 of {cite}`Gao2009`).
:::

:::{prf:corollary} Corollary 5.3 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: cor-cps-relativize-subgroups

Let $H$ be a Polish subgroup of a Polish group $G$, let $\alpha,\beta<\omega_1$, and let $L$ be a Borel subgroup of $G$ containing $H$. If $L\in\boldsymbol{\Sigma}^0_{1+\alpha+\beta}(G)$, then $L\cap s_\alpha^H(G)\in\boldsymbol{\Sigma}^0_{1+\beta}(s_\alpha^H(G))$; if $L\in\boldsymbol{\Pi}^0_{1+\alpha+\beta}(G)$, then $L\cap s_\alpha^H(G)\in\boldsymbol{\Pi}^0_{1+\beta}(s_\alpha^H(G))$; and if $L\in D(\boldsymbol{\Pi}^0_{1+\alpha+\beta})(G)$, then $L\cap s_\alpha^H(G)\in D(\boldsymbol{\Pi}^0_{1+\beta})(s_\alpha^H(G))$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.corollary_relativize`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TCorollaryRelativize.lean#L17-L80).
:::

:::{prf:proof}

Since $H\leq L$, $L=L^{*H}=L^{\Delta H}$, so the first two assertions are {prf:ref}`lem-cps-relativize` with $U=H$. If $L=A\cap B$ with $A\in\boldsymbol{\Sigma}^0_{1+\alpha+\beta}(G)$ and $B\in\boldsymbol{\Pi}^0_{1+\alpha+\beta}(G)$, then $L=A^{\Delta H}\cap B^{*H}$, and {prf:ref}`lem-cps-relativize` bounds both pieces.
:::

:::{prf:theorem} Theorem 5.4 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: thm-cps-solecki-minimality

Let $H$ be a Polish subgroup of a Polish group $G$ and $\alpha<\omega_1$. Then $s_\alpha^H(G)$ is the smallest $\Gamma_\alpha$ subgroup of $G$ containing $H$. Equivalently, it is the smallest $\boldsymbol{\Pi}^0_{1+\alpha+1}$ subgroup of $G$ containing $H$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.theorem_characterize_solecki`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TTheoremCharacterizeSolecki.lean#L16-L21).
:::

:::{prf:proof}

By {prf:ref}`lem-cps-stage-upper-bound`, $s_\alpha^H(G)\in\boldsymbol{\Pi}^0_{1+\alpha+1}(G)$. Let $L$ be a subgroup in this class containing $H$. {prf:ref}`cor-cps-relativize-subgroups` with $\beta=1$ gives $L\cap s_\alpha^H(G)\in\boldsymbol{\Pi}^0_2(s_\alpha^H(G))$. A $G_\delta$ subgroup of a Polish group is closed, being comeagre in its closure (Pettis's theorem makes it open there), and $L\cap s_\alpha^H(G)$ contains the dense subgroup $H$; so $s_\alpha^H(G)\subseteq L$. If $\alpha$ is zero or a limit, {prf:ref}`prop-cps-farah-solecki-collapse` applied to the Polish subgroup $s_\alpha^H(G)$ gives $s_\alpha^H(G)\in\boldsymbol{\Pi}^0_{1+\alpha}(G)=\Gamma_\alpha(G)$; for successors $\Gamma_\alpha=\boldsymbol{\Pi}^0_{1+\alpha+1}$ already.
:::

:::{prf:lemma} Lemma 5.5 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-unrelativize-subgroups

Let $H$ be a Polish subgroup of a Polish group $G$, let $\alpha<\omega_1$, and let $L$ be a subgroup of $s_\alpha^H(G)$.

1. If $L\in\boldsymbol{\Pi}^0_3(s_\alpha^H(G))$, then $L\in\boldsymbol{\Pi}^0_{1+\alpha+2}(G)$.
1. If $L\in D(\boldsymbol{\Pi}^0_2)(s_\alpha^H(G))$, then $L\in D(\boldsymbol{\Pi}^0_{1+\alpha+1})(G)$.

1. If $L\in\boldsymbol{\Sigma}^0_2(s_\alpha^H(G))$ and $\alpha$ is zero or a limit, then $L\in\boldsymbol{\Sigma}^0_{1+\alpha+1}(G)$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.unrelativize_subgroup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/SoleckiConsequences.lean#L42-L117).
:::

:::{prf:proof}

{prf:ref}`lem-cps-unrelativize` writes $L$ as the trace on $s_\alpha^H(G)$ of a set in $\boldsymbol{\Pi}^0_{1+\alpha+2}(G)$, $D(\boldsymbol{\Pi}^0_{1+\alpha+1})(G)$ or $\boldsymbol{\Sigma}^0_{1+\alpha+1}(G)$ respectively, and $s_\alpha^H(G)$ itself lies in $\boldsymbol{\Pi}^0_{1+\alpha+1}(G)$, and in $\boldsymbol{\Pi}^0_{1+\alpha}(G)$ when $\alpha$ is zero or a limit, by {prf:ref}`thm-cps-solecki-minimality`. Intersecting gives the three bounds.
:::

The exact class of a product of subgroups is computed through Wadge's completeness theorem.

:::{prf:theorem} Wadge, Theorem 22.10 of {cite}`Kechris1995`
:label: thm-cps-wadge-completeness

Let $X$ be a zero-dimensional Polish space, $1\leq\xi<\omega_1$, and $A\subseteq X$ Borel. Then $A$ is $\boldsymbol{\Sigma}^0_\xi$-hard (every $\boldsymbol{\Sigma}^0_\xi$ subset of a zero-dimensional Polish space is a continuous preimage of $A$) if and only if $A\notin\boldsymbol{\Pi}^0_\xi(X)$, and $A$ is $\boldsymbol{\Pi}^0_\xi$-hard if and only if $A\notin\boldsymbol{\Sigma}^0_\xi(X)$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.kechris_wadge_completeness`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Literature/KechrisWadgePublishedInput.lean#L18-L19); Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.Literature.kechrisWadgeCompleteness`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Literature/KechrisWadgePublishedInput.lean#L13-L14).
:::

:::{prf:proof}

By complements it suffices to treat $\boldsymbol{\Sigma}^0_\xi$. A nonempty zero-dimensional Polish space is homeomorphic to a closed subset of $\mathbb{N}^{\mathbb{N}}$, and every nonempty closed subset of $\mathbb{N}^{\mathbb{N}}$ is a retract of $\mathbb{N}^{\mathbb{N}}$ (Proposition 2.8 and Theorem 7.8 of {cite}`Kechris1995`). Taking preimages under the retractions, one may assume that all the spaces are $\mathbb{N}^{\mathbb{N}}$.

Suppose that $A\notin\boldsymbol{\Pi}^0_\xi$, and let $B\in\boldsymbol{\Sigma}^0_\xi$. In the *Wadge game* two players choose in turn the entries of two sequences, the first player those of $x$ and the second those of $y$, and the second player wins if $x\in B$ is equivalent to $y\in A$. The payoff set is Borel, so one of the players has a winning strategy by Martin's theorem on Borel games {cite}`Martin1975`. A winning strategy of the second player is a continuous map $x\mapsto y$ with $B$ as the preimage of $A$. A winning strategy of the first player is a continuous map $y\mapsto x$ for which $x\in B$ if and only if $y\notin A$; then the complement of $A$ is a preimage of $B$, and $A\in\boldsymbol{\Pi}^0_\xi$, a contradiction. So $A$ is $\boldsymbol{\Sigma}^0_\xi$-hard.

Conversely, if $A$ were $\boldsymbol{\Sigma}^0_\xi$-hard and in $\boldsymbol{\Pi}^0_\xi$, then every $\boldsymbol{\Sigma}^0_\xi$ subset of $\mathbb{N}^{\mathbb{N}}$ would be in $\boldsymbol{\Pi}^0_\xi$. Let $U\subseteq\mathbb{N}^{\mathbb{N}}\times\mathbb{N}^{\mathbb{N}}$ be a $\boldsymbol{\Sigma}^0_\xi$ set whose sections are all the $\boldsymbol{\Sigma}^0_\xi$ subsets of $\mathbb{N}^{\mathbb{N}}$, which exists by induction on $\xi$. The set $\{x:(x,x)\notin U\}$ is in $\boldsymbol{\Pi}^0_\xi$ and is not a section of $U$, so its complement is in $\boldsymbol{\Sigma}^0_\xi$ and not in $\boldsymbol{\Pi}^0_\xi$.
:::

The determinacy of Borel games is formalised in the toolkit as well, after the formalisation by Manthe {cite}`Manthe2026`.

:::{prf:lemma} Lemma 5.6 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-product-exact-class

For every $k\in\omega$ let $H_k$ be a subgroup of a Polish group $G_k$, and put $G=\prod_kG_k$ and $H=\prod_kH_k$. Let $\alpha\geq2$. Assume that every $H_k$ is $\boldsymbol{\Pi}^0_\alpha$ in $G_k$ and that for every $\beta<\alpha$ there are infinitely many $k$ such that $H_k$ is not $\boldsymbol{\Pi}^0_\beta$ in $G_k$. Then $\boldsymbol{\Pi}^0_\alpha$ is the complexity class of $H$ in $G$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.lemma_product`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/ExactBorelProduct.lean#L14-L22).
:::

:::{prf:proof}

Clearly $H\in\boldsymbol{\Pi}^0_\alpha(G)$. Every nonempty Polish space is the image of the Baire space under a continuous open map $\pi$, and Vaught transforms along the fibres of $\pi$ show that $A$ and $\pi^{-1}(A)$ lie in exactly the same additive and multiplicative classes. With {prf:ref}`thm-cps-wadge-completeness` applied to $\pi^{-1}(A)$, every $\boldsymbol{\Sigma}^0_\beta$ subset of a zero-dimensional Polish space continuously reduces to a Borel set $A$ that is not $\boldsymbol{\Pi}^0_\beta$. Now let $B=\bigcap_jB_j$ be a $\boldsymbol{\Pi}^0_\alpha$ subset of a zero-dimensional Polish space $Z$, with $B_j\in\boldsymbol{\Sigma}^0_{\beta_j}(Z)$ and $\beta_j<\alpha$. Choose distinct $k_j$ with $H_{k_j}\notin\boldsymbol{\Pi}^0_{\beta_j}(G_{k_j})$ and continuous reductions $f_j\colon Z\to G_{k_j}$ of $B_j$ to $H_{k_j}$; with identities in the other coordinates they form a map $Z\to G$ whose preimage of $H$ is $B$. So $H$ is $\boldsymbol{\Pi}^0_\alpha$-hard, and hence not $\boldsymbol{\Sigma}^0_\alpha$.
:::

:::{prf:lemma} Lemma 5.7 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-product-common-rank

For every $k\in\omega$ let $H_k$ be a Polish subgroup of a Polish group $G_k$, put $G=\prod_kG_k$ and $H=\prod_kH_k$, and let $0<\alpha<\omega_1$. If every $H_k$ has Solecki rank $\alpha$ in $G_k$, then the complexity class of $H$ in $G$ is $\boldsymbol{\Pi}^0_{1+\alpha+1}$ if $\alpha$ is a successor, and $\boldsymbol{\Pi}^0_{1+\alpha}$ if $\alpha$ is a limit.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.lemma_product2`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/SoleckiRankProduct.lean#L110-L139).
:::

:::{prf:proof}

Let $\mu=1+\alpha+1$ for successor $\alpha$ and $\mu=1+\alpha$ for limit $\alpha$. By {prf:ref}`thm-cps-solecki-minimality`, and {prf:ref}`prop-cps-farah-solecki-collapse` in the limit case, every $H_k$ is $\boldsymbol{\Pi}^0_\mu$ but not $\boldsymbol{\Pi}^0_\beta$ for $\beta<\mu$. {prf:ref}`lem-cps-product-exact-class` applies.
:::

:::{prf:lemma} Remark 5.8 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-product-rank-zero

For every $k\in\omega$ let $H_k$ be a Polish subgroup of a Polish group $G_k$ of Solecki rank $0$. Then $H=\prod_kH_k$ is closed in $G=\prod_kG_k$. It is not open if and only if some $H_k$ is not open or $H_k\neq G_k$ for infinitely many $k$. In that case the complexity class of $H$ is $\boldsymbol{\Pi}^0_1$; otherwise $H$ is clopen.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.rank_zero_products`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/RankZeroProducts.lean#L73-L103).
:::

:::{prf:proof}

Rank $0$ means that $H_k=s_0^{H_k}(G_k)$ is closed, so $H$ is closed. If $H$ is open, then it contains $\prod_kU_k$ for open neighbourhoods $U_k$ of the identity, almost all of them equal to $G_k$; hence $H_k=G_k$ for almost all $k$, and every $H_k$ is open. The converse holds by the definition of the product topology.
:::

(sec-cps-classification)=
## Local criteria and the classification theorem

At a successor rank the multiplicative information leaves three candidates for the complexity class, and the additive one is the delicate case. This section proves local criteria for the first difference class, collapses at limit levels and for non-Archimedean subgroups, and then the classification by the last two Solecki subgroups.

:::{prf:definition}
:label: def-cps-local-translates

Let $H$ be a Polish subgroup of a Polish group $G$, let $(V_n)_{n\in\mathbb{N}}$ be a countable identity neighbourhood basis of $H$, and let $D$ be a countable dense subset of $H$. Put

$$
K_n=\overline{V_n}^{\,G},\qquad P_n=\bigcup_{d\in D}dK_n .
$$

Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.localTranslateUnion`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TPropLocal.lean#L50-L51).
:::

:::{prf:proposition} Proposition 6.1 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: prop-cps-local-difference-criterion

In the setting of {prf:ref}`def-cps-local-translates`, each $P_n$ is a $\boldsymbol{\Sigma}^0_2$ subset of $G$ containing $H$, and the following are equivalent:

1. $H\in D(\boldsymbol{\Pi}^0_2)(G)$;
1. for some $n$, $H\cap K_n$ is $G_\delta$ in $K_n$;

1. for some $n$, $H$ is $G_\delta$ in $P_n$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.prop_local`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TPropLocal.lean#L83-L207).
:::

:::{prf:proof}

For $h\in H$, density gives $d\in D$ with $h\in dV_n$, so $H\subseteq P_n$; and $P_n$ is $\boldsymbol{\Sigma}^0_2$ since $K_n$ is closed. If $H=(\bigcup_jF_j)\cap U$ with $F_j$ closed and $U$ a $G_\delta$ in $G$, Baire category in $H$ gives $j$, $h_0\in H$ and $n$ with $h_0V_n\subseteq F_j$; taking closures, $K_n\subseteq h_0^{-1}F_j$ and $H\cap K_n=K_n\cap h_0^{-1}U$, which is (2). Given (2), choose a $G_\delta$ set $U$ with $H\cap K_n=K_n\cap U$ and put $Q_n=\bigcap_{d\in D}\bigl((G\setminus dK_n)\cup dU\bigr)$, a $G_\delta$ set; then $H=P_n\cap Q_n$, which gives (3) and (1).
:::

:::{prf:lemma}
:label: lem-cps-pi4-neighbourhoods

Let $H$ be a Polish subgroup of a Polish group $G$ with $H\in\boldsymbol{\Pi}^0_4(G)$. Then $H$ has a countable identity neighbourhood basis consisting of sets of the form $A\cap H$ with $A\in\boldsymbol{\Pi}^0_2(G)$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.lemma_pi4`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TLemmaPi4.lean#L18-L97).
:::

:::{prf:proof}

By {prf:ref}`thm-cps-solecki-minimality`, $H=s_2^H(G)=s_1^H(S)$ with $S=s_1^H(G)$. By {prf:ref}`lem-cps-solecki-first-stage`, applied in $S$, the sets $\overline{W}^{\,S}\cap H$, with $W$ an open identity neighbourhood of $H$, form an identity neighbourhood basis of $H$. Each $\overline{W}^{\,S}$ is closed in $S$, hence the trace on $S$ of a $\boldsymbol{\Pi}^0_2$ subset of $G$ by {prf:ref}`lem-cps-unrelativize`.
:::

:::{prf:lemma} Lemma 6.2 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-sigma3-gdelta-core

Let $H$ be a Polish subgroup of a Polish group $G$ with $H\in\boldsymbol{\Sigma}^0_3(G)$. There is a $G_\delta$ subset $A$ of $G$ such that $A\subseteq H$ and $A$ contains an identity neighbourhood of $H$.

Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.ComplexityPolishSubgroups20261115.lemma_sigma3`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TLemmaSigma3.lean#L17-L234).
:::

:::{prf:proof}

Write $H=\bigcup_jB_j$ with $B_j$ a $G_\delta$ in $G$, fix a countable basis $\mathcal{U}$ of nonempty open subsets of $H$, and let $A_{j,U}=B_j^{*U}$ for the action $h\cdot x=xh^{-1}$ ({prf:ref}`def-cps-vaught-transforms`). If $x\in A_{j,U}$, then $xh^{-1}\in B_j\subseteq H$ for some $h$, so $x\in H$; if $x\in H$, one of the Borel sets $\{h:xh^{-1}\in B_j\}$ is nonmeagre, hence comeagre in some $U\in\mathcal{U}$. So $H=\bigcup_{j,U}A_{j,U}$. Writing $B_j=\bigcap_rO_{j,r}$ with $O_{j,r}$ open, continuity of the inclusion of $H$ shows that $x\in A_{j,U}$ if and only if every set $\{h\in U:xh^{-1}\in O_{j,r}\}$ is dense in $U$, a $G_\delta$ condition on $x$. Each $A_{j,U}$ is also closed in $H$: for $x\in H$, $x\in A_{j,U}$ exactly when $xU^{-1}\subseteq\overline{B_j}^{\,H}$. By the Baire category theorem in $H$ some $A_{j,U}$ has nonempty interior in $H$, and for $y$ in this interior the set $A=y^{-1}A_{j,U}$ has the required properties.
:::

:::{prf:proposition} Proposition 6.3 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: prop-cps-pi3-local-criterion

Let $H$ be a Polish subgroup of a Polish group $G$ with $H\in\boldsymbol{\Pi}^0_3(G)$. There is a countable identity neighbourhood basis $(V_n)_n$ of $H$ with $V_n=\overline{V_n}^{\,G}\cap H$ for every $n$, and for any such basis the following are equivalent:

1. $H\in\boldsymbol{\Sigma}^0_3(G)$;
1. $H\in D(\boldsymbol{\Pi}^0_2)(G)$;

1. $V_n\in\boldsymbol{\Pi}^0_2(G)$ for some $n$.

In particular, a Polish subgroup that is both $\boldsymbol{\Sigma}^0_3$ and $\boldsymbol{\Pi}^0_3$ in $G$ is the intersection of a $\boldsymbol{\Sigma}^0_2$ set and a $\boldsymbol{\Pi}^0_2$ set.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.prop_pi3_local`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TPropPi3Local.lean#L85-L163).
:::

:::{prf:proof}

By {prf:ref}`thm-cps-solecki-minimality`, $H=s_1^H(G)$, and the basis description of {prf:ref}`lem-cps-solecki-first-stage` shows that, for an identity basis $(W_n)$ of $H$, the sets $V_n=\overline{W_n}^{\,G}\cap H$ form an identity basis with $V_n=\overline{V_n}^{\,G}\cap H$. {prf:ref}`prop-cps-local-difference-criterion` gives the equivalence of (2) and (3), a relative $G_\delta$ subset of the closed set $\overline{V_n}^{\,G}$ being $G_\delta$ in $G$. Clearly (2) implies (1). If (1) holds, {prf:ref}`lem-cps-sigma3-gdelta-core` gives a $G_\delta$ set $A\subseteq H$ containing an identity neighbourhood of $H$; choosing $n$ with $V_n\subseteq A$, one gets $V_n=\overline{V_n}^{\,G}\cap A$, a $G_\delta$ set, which is (3).
:::

:::{prf:lemma} Lemma 6.4 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-limit-additive-collapse

Let $\lambda>0$ be a countable limit ordinal. If a Polish subgroup $H$ of a Polish group $G$ belongs to $\boldsymbol{\Sigma}^0_\lambda(G)$, then $H\in\boldsymbol{\Pi}^0_\mu(G)$ for some $\mu<\lambda$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.limit_complexity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TLemmaLimitComplexity.lean#L31-L84).
:::

:::{prf:proof}

Write $H=\bigcup_kF_k$ with $F_k\in\boldsymbol{\Sigma}^0_{\mu_k}(G)$ and $\mu_k<\lambda$. By Baire category some $F_k$ is nonmeagre in $H$, and for the action $h\cdot x=xh^{-1}$ one has $H=F_k^{\Delta H}$. {prf:ref}`lem-cps-full-vaught-bound` gives $H\in\boldsymbol{\Sigma}^0_{\mu_k}(G)\subseteq\boldsymbol{\Pi}^0_{\mu_k+1}(G)$, and $\mu_k+1<\lambda$.
:::

:::{prf:lemma} Lemma 6.5 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-ambiguous-successor

Let $H$ be a Polish subgroup of a Polish group $G$, let $\lambda<\omega_1$ be zero or a limit, and let $1\leq n<\omega$. If $H\in\boldsymbol{\Delta}^0_{1+\lambda+n+1}(G)$, then $H\in D(\boldsymbol{\Pi}^0_2)(s_{\lambda+n-1}^H(G))$, and consequently $H\in D(\boldsymbol{\Pi}^0_{1+\lambda+n})(G)$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.delta_complexity2_relative`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TLemmaDeltaComplexity2.lean#L70-L82); Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.delta_complexity2`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TLemmaDeltaComplexity2.lean#L55-L64).
:::

:::{prf:proof}

Put $S=s_{\lambda+n-1}^H(G)$. {prf:ref}`thm-cps-solecki-minimality` gives $H=s_{\lambda+n}^H(G)=s_1^H(S)\in\boldsymbol{\Pi}^0_3(S)$. Write $H=\bigcup_kF_k$ with $F_k\in\boldsymbol{\Pi}^0_{1+\lambda+n}(G)$ and fix a countable basis $(V_\ell)_\ell$ of $H$; then $H=\bigcup_{k,\ell}F_k^{*V_\ell}$ for the left translation action, and $F_k^{*V_\ell}\cap S\in\boldsymbol{\Pi}^0_2(S)$ by {prf:ref}`lem-cps-relativize`. So $H\in\boldsymbol{\Sigma}^0_3(S)$, and {prf:ref}`prop-cps-pi3-local-criterion`, applied in $S$, gives $H\in D(\boldsymbol{\Pi}^0_2)(S)$. {prf:ref}`lem-cps-unrelativize-subgroups`(2) gives the last assertion.
:::

For non-Archimedean subgroups the additive class collapses one level further, as in the analysis of Hjorth, Kechris and Louveau (Theorem 4.1 of {cite}`HKL1998`).

:::{prf:proposition} Hjorth–Kechris–Louveau, Proposition 6.6 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: prop-cps-nonarchimedean-additive-collapse

Let $H$ be a non-Archimedean Polish subgroup of a Polish group $G$ and let $\lambda<\omega_1$ be zero or a limit. If $H\in\boldsymbol{\Sigma}^0_{1+\lambda+2}(G)$, then $H\in\boldsymbol{\Sigma}^0_{1+\lambda+1}(G)$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.proposition_hkl2`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TPropositionHKL2.lean#L57-L63).
:::

:::{prf:proof}

For $\lambda=0$: {prf:ref}`lem-cps-sigma3-gdelta-core` gives a $G_\delta$ set $F\subseteq H$ containing an identity neighbourhood of $H$. With $S=s_1^H(G)$, {prf:ref}`thm-cps-solecki-minimality` gives $H=s_1^H(S)$, and {prf:ref}`lem-cps-nonarchimedean-first-stage` supplies an open subgroup $V\leq H$ with $U=\overline{V}^{\,S}\cap H\subseteq F$. By {prf:ref}`lem-cps-unrelativize`, $\overline{V}^{\,S}=B\cap S$ with $B\in\boldsymbol{\Pi}^0_2(G)$, so $U=B\cap F$ is a $G_\delta$ subgroup of $G$, hence closed; its countably many cosets cover $H$, so $H\in\boldsymbol{\Sigma}^0_2(G)$. For a limit $\lambda$, put $S=s_\lambda^H(G)$: {prf:ref}`cor-cps-relativize-subgroups` gives $H\in\boldsymbol{\Sigma}^0_3(S)$, the case $\lambda=0$ inside $S$ gives $H\in\boldsymbol{\Sigma}^0_2(S)$ (the intrinsic group $H$ being non-Archimedean), and {prf:ref}`lem-cps-unrelativize-subgroups`(3) returns $H\in\boldsymbol{\Sigma}^0_{1+\lambda+1}(G)$.
:::

:::{prf:lemma}
:label: lem-cps-nonarchimedean-potential-collapse

Let $H$ be a non-Archimedean Polish subgroup of a Polish group $G$ and let $\lambda<\omega_1$ be a positive limit. If $E_H^G$ is potentially $\boldsymbol{\Sigma}^0_{1+\lambda+2}$, then it is potentially $\boldsymbol{\Sigma}^0_{1+\lambda+1}$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.nonarch_limit_potential_collapse`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/DeliverySoleckiBindings.lean#L74-L89).
:::

:::{prf:proof}

Translate with {prf:ref}`thm-cps-potential-coset-complexity`(3) and apply {prf:ref}`prop-cps-nonarchimedean-additive-collapse`.
:::

:::{prf:definition}
:label: def-cps-last-two-stages

Let $H$ be a Polish subgroup of a Polish group $G$ of Solecki rank $\lambda+n$, where $\lambda$ is zero or a countable limit and $1\leq n<\omega$. Its *last proper stage* is $S=s_{\lambda+n-1}^H(G)$, and, when $n\geq2$, its *earlier stage* is $T=s_{\lambda+n-2}^H(G)$.

Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.complexityLastStage`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TTheoremComplexity.lean#L30-L32); Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.complexityEarlierStage`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TTheoremComplexity.lean#L35-L37).
:::

:::{prf:theorem} Theorem 6.7 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: thm-cps-classification-by-stages

Let $H$ be a nonopen Polish subgroup of a Polish group $G$, of Solecki rank $\alpha=\lambda+n$, where $\lambda$ is zero or a countable limit and $n<\omega$.

1. If $n=0$, then $\ell_{\boldsymbol{\Delta}}(G/H)=\lambda$, and the complexity class of $H$ is $\boldsymbol{\Pi}^0_{1+\lambda}$.
1. If $n\geq1$, put $\delta=\lambda+n-1$, $\beta=1+\lambda+n$ and $S=s_\delta^H(G)$.

- (a) If $H\notin D(\boldsymbol{\Pi}^0_2)(S)$, then $\ell_{\boldsymbol{\Delta}}(G/H)=\alpha$ and the class is $\boldsymbol{\Pi}^0_{\beta+1}$.

- (b) If $H\in D(\boldsymbol{\Pi}^0_2)(S)\setminus\boldsymbol{\Sigma}^0_2(S)$, then the class is $D(\boldsymbol{\Pi}^0_\beta)$, and $\ell_{\boldsymbol{\Delta}}(G/H)$ is $\lambda+\tfrac12+\varepsilon$ if $n=1$ and $\delta+\tfrac12$ if $n\geq2$.

- (c) If $n=1$ and $H\in\boldsymbol{\Sigma}^0_2(S)$, then $\ell_{\boldsymbol{\Delta}}(G/H)=\lambda+\tfrac12$ and the class is $\boldsymbol{\Sigma}^0_\beta$.

- (d) If $n\geq2$ and $H\in\boldsymbol{\Sigma}^0_2(S)$, put $T=s_{\lambda+n-2}^H(G)$. If $H\in\boldsymbol{\Sigma}^0_3(T)$, then $\ell_{\boldsymbol{\Delta}}(G/H)=\delta+\tfrac12-\varepsilon$ and the class is $\boldsymbol{\Sigma}^0_\beta$; otherwise $\ell_{\boldsymbol{\Delta}}(G/H)=\delta+\tfrac12$ and the class is $D(\boldsymbol{\Pi}^0_\beta)$.



If $H$ is non-Archimedean, case (b) and the first alternative of case (d) do not occur.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.theorem_complexity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TTheoremComplexity.lean#L47-L143).
:::

:::{prf:proof}

(1) {prf:ref}`thm-cps-solecki-minimality` gives $H=s_\lambda^H(G)\in\boldsymbol{\Pi}^0_{1+\lambda+1}(G)$, lowered to $\boldsymbol{\Pi}^0_{1+\lambda}(G)$ by {prf:ref}`prop-cps-farah-solecki-collapse`. $H$ is not open when $\lambda=0$; for a limit $\lambda$, $H\in\boldsymbol{\Sigma}^0_\lambda(G)$ would give $H\in\boldsymbol{\Pi}^0_\mu(G)$ for some $\mu<\lambda$ by {prf:ref}`lem-cps-limit-additive-collapse`, hence a smaller rank by {prf:ref}`thm-cps-solecki-minimality`.

(2) Here $H=s_1^H(S)\in\boldsymbol{\Pi}^0_3(S)$, and {prf:ref}`lem-cps-unrelativize-subgroups` gives the upper bounds; the rank excludes $\boldsymbol{\Pi}^0_\beta(G)$ by {prf:ref}`thm-cps-solecki-minimality`. In (a), $H\in\boldsymbol{\Sigma}^0_{\beta+1}(G)$ would make $H$ $\boldsymbol{\Delta}^0_{\beta+1}$ and {prf:ref}`lem-cps-ambiguous-successor` would put $H$ in $D(\boldsymbol{\Pi}^0_2)(S)$. In (b), $H\in\boldsymbol{\Sigma}^0_\beta(G)$ would give $H\in\boldsymbol{\Sigma}^0_2(S)$ by {prf:ref}`cor-cps-relativize-subgroups`, and {prf:ref}`lem-cps-dual-difference` excludes the dual difference class. In (c) the additive upper bound of {prf:ref}`lem-cps-unrelativize-subgroups`(3) suffices. In (d), $H\in\boldsymbol{\Sigma}^0_\beta(G)$ if and only if $H\in\boldsymbol{\Sigma}^0_3(T)$: one direction is {prf:ref}`cor-cps-relativize-subgroups`, since $1+(\lambda+n-2)+2=\beta$; conversely {prf:ref}`lem-cps-unrelativize` writes $H=A\cap T$ with $A\in\boldsymbol{\Sigma}^0_\beta(G)$, and $T\in\boldsymbol{\Pi}^0_{\beta-1}(G)$; if the additive condition fails, {prf:ref}`lem-cps-dual-difference` leaves the difference class. For non-Archimedean $H$, {prf:ref}`prop-cps-nonarchimedean-additive-collapse`, applied inside $S$, excludes (b), since $D(\boldsymbol{\Pi}^0_2)\subseteq\boldsymbol{\Sigma}^0_3$; in (d) it turns $H\in\boldsymbol{\Sigma}^0_3(T)$ into $H\in\boldsymbol{\Sigma}^0_2(T)\subseteq\boldsymbol{\Pi}^0_3(T)$, whence $H=s_1^H(T)=s_{\lambda+n-1}^H(G)$, against the rank.
:::

In particular the Solecki rank is the least ordinal $\alpha$ with $\ell_{\boldsymbol{\Delta}}(G/H)\leq\alpha$. The relative $\boldsymbol{\Sigma}^0_2$ condition of (d) does not decide between its two alternatives: both occur ({prf:ref}`thm-cps-sequence-group-classes` and {prf:ref}`thm-cps-additive-ranges`).

(sec-cps-coset-maps)=
## Coset maps

{prf:ref}`thm-cps-potential-coset-complexity` turns Borel reductions between coset relations into comparisons of complexity classes and of Solecki ranks. A Borel map $f\colon G\to H$ is said to *induce* the map $gN\mapsto f(g)M$ between left coset spaces when this assignment is well defined.

:::{prf:lemma} Classwise lifting, Corollary 3.8 of {cite}`BergfalkLupiniPanagiotopoulos2024b`
:label: lem-cps-classwise-inverse-lift

Let $N$ and $M$ be Polish subgroups of Polish groups $G$ and $H$, and let $f\colon G\to H$ be a Borel map such that $x^{-1}y\in N$ if and only if $f(x)^{-1}f(y)\in M$, and every left coset of $M$ meets $f(G)$. Then there is a Borel map $g\colon H\to G$ such that $f(g(y))M=yM$ and $g(f(x))N=xN$ for all $x\in G$ and $y\in H$, and $g$ is a Borel reduction of $E_M^H$ to $E_N^G$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.classwise_inverse_lift`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TCorCosetBijection.lean#L19-L56).
:::

This is the form, for the idealistic relations $E_N^G$, of the classwise lifting theorem of Kechris and Macdonald {cite}`KechrisMacdonald2016` used by Lupini in the proof of {prf:ref}`cor-cps-coset-bijection`; the formalisation proves it directly, selecting coset representatives in a Borel way for the action $n\cdot x=xn^{-1}$.

:::{prf:corollary} Corollary 7.1 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: cor-cps-coset-bijection

Let $N$ and $M$ be Polish subgroups of Polish groups $G$ and $H$, and let $f\colon G\to H$ be a Borel map inducing an injection $G/N\to H/M$. For $1\leq\alpha<\omega_1$ and $\Gamma\in\{\boldsymbol{\Sigma}^0_\alpha,\boldsymbol{\Pi}^0_\alpha,D(\boldsymbol{\Pi}^0_\alpha)\}$, if $M\in\Gamma(H)$ then $N\in\Gamma(G)$. If the induced map is a bijection, then $N\in\Gamma(G)$ if and only if $M\in\Gamma(H)$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.cor_coset_bijection`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TCorCosetBijection.lean#L77-L92).
:::

:::{prf:proof}

The hypothesis says that $f$ is a Borel reduction of $E_N^G$ to $E_M^H$. If $M\in\Gamma(H)$, then $E_M^H\in\Gamma(H\times H)$ by continuity of $(u,v)\mapsto u^{-1}v$, so $E_N^G$ is potentially in $\Gamma$, and {prf:ref}`thm-cps-potential-coset-complexity` gives $N\in\Gamma(G)$. For a bijection, {prf:ref}`lem-cps-classwise-inverse-lift` supplies a Borel reduction in the opposite direction.
:::

A Borel map that induces a bijection of coset spaces preserves the complexity class, but it may move the Solecki subgroups.

:::{prf:example} Coset bijections and Solecki subgroups, Example 7.2 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: ex-cps-coset-swap

Let $N$ be a Polish subgroup of a Polish group $G$, and let $S$ be a subgroup of $G$ with $N\subsetneq S\subsetneq G$. There is a Borel map $f\colon G\to G$ with $f\circ f=\mathrm{id}$ that fixes every element of $N$ and satisfies $f(xn)=f(x)n$ for $x\in G$ and $n\in N$, so that it induces a bijection of $G/N$, while $f(S)$ is a union of cosets of $N$ different from $S$. In particular this holds for every Solecki subgroup $S=s_\alpha^N(G)$ different from $N$ and from $G$. An example is $S=s_0^N(G)=\mathbb{R}\times\{0\}$ for the subgroup $N=\mathbb{Q}\times\{0\}$ of the locally compact group $G=\mathbb{R}\times\mathbb{Z}/2$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.LeftCosetSwap.strictIntermediate_coset_swap`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TStrictIntermediateSoleckiCosetSwap.lean#L81-L146); Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.LeftCosetSwap.soleckiStage_coset_swap_general`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TStrictIntermediateSoleckiCosetSwap.lean#L150-L172); Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.SoleckiCosetSwapExample.coset_swap_counterexample`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/SoleckiCosetSwapExample.lean#L270-L280).
:::

:::{prf:proof}

Choose $a\in S\setminus N$ and $b\in G\setminus S$. The cosets $C=aN$ and $D=bN$ are Borel sets, disjoint from each other and from $N$. Let $f(x)=ba^{-1}x$ for $x\in C$, $f(x)=ab^{-1}x$ for $x\in D$, and $f(x)=x$ for the other $x$. This map exchanges $C$ and $D$ and commutes with the right translations by elements of $N$, and $f(S)=(S\setminus C)\cup D\neq S$. In the example $N$ is countable, hence a Polish subgroup with the discrete topology, and its closure is $\mathbb{R}\times\{0\}$; one can take $a=(\sqrt2,0)$ and $b=(0,1)$.
:::

The rank, however, is preserved, and compatible maps preserve the individual stages.

:::{prf:corollary} Corollary 7.3 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: cor-cps-rank-under-coset-injections

Let $N$ and $M$ be Polish subgroups of Polish groups $G$ and $H$, and let $f\colon G\to H$ be a Borel map inducing an injection $G/N\to H/M$. Then $\operatorname{rank}_{\mathrm{Sol}}(N,G)\leq\operatorname{rank}_{\mathrm{Sol}}(M,H)$, with equality if the induced map is a bijection.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.cor_solecki_rank_borel`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TCorSoleckiRankBorel.lean#L37-L45).
:::

:::{prf:proof}

Put $\rho=\operatorname{rank}_{\mathrm{Sol}}(M,H)$. {prf:ref}`thm-cps-solecki-minimality` gives $M\in\boldsymbol{\Pi}^0_{1+\rho+1}(H)$, so $E_N^G$ Borel reduces to a $\boldsymbol{\Pi}^0_{1+\rho+1}$ relation and {prf:ref}`prop-cps-borel-subgroup-criterion` gives $N\in\boldsymbol{\Pi}^0_{1+\rho+1}(G)$; minimality yields $s_\rho^N(G)=N$. For a bijection, apply this also to the lift of {prf:ref}`lem-cps-classwise-inverse-lift`.
:::

:::{prf:corollary} Corollary 7.4 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: cor-cps-nonnormal-compatible-lifts

Let $N$ and $M$ be Polish subgroups of Polish groups $G$ and $H$, write $S_\alpha=s_\alpha^N(G)$ and $T_\alpha=s_\alpha^M(H)$, and let $f\colon G\to H$ be a Borel map with

$$
f(N)\subseteq M,\qquad f(xy)M=f(x)f(y)M\quad(x,y\in G).
$$

1. The map $F\colon G/N\to H/M$, $xN\mapsto f(x)M$, is well defined and maps $N$ to $M$; for every $\alpha<\omega_1$, $f(S_\alpha)\subseteq T_\alpha$ and $F(S_\alpha/N)\subseteq T_\alpha/M$.
1. $F$ is injective if and only if $f^{-1}(M)=N$; in that case $F$ is injective on each $S_\alpha/N$ and $\operatorname{rank}_{\mathrm{Sol}}(N,G)\leq\operatorname{rank}_{\mathrm{Sol}}(M,H)$.

1. If $F$ is bijective and its inverse has a Borel lift $g\colon H\to G$ with $g(M)\subseteq N$ and $g(hk)N=g(h)g(k)N$, then for every $\alpha$
$$
F(S_\alpha/N)=T_\alpha/M,\qquad f^{-1}(T_\alpha)=S_\alpha,\qquad f(S_\alpha)M=T_\alpha,
$$

and $f(S_\alpha)=T_\alpha$ if $f$ is surjective.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.cor_solecki_nonnormal`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TCorSoleckiNonnormal.lean#L191-L215).
:::

:::{prf:proof}

From $f(xn)M=f(x)f(n)M=f(x)M$ and $f(1)\in M$ the map $F$ is well defined and pointed, and the compatibility gives $f(x^{-1}y)M=f(x)^{-1}f(y)M$. Hence $K=f^{-1}(T_\alpha)$ is a Borel subgroup containing $N$, and $f$ reduces $E_K^G$ to $E_{T_\alpha}^H$. Since $T_\alpha\in\boldsymbol{\Pi}^0_{1+\alpha+1}(H)$ by {prf:ref}`thm-cps-solecki-minimality`, {prf:ref}`prop-cps-borel-subgroup-criterion` gives $K\in\boldsymbol{\Pi}^0_{1+\alpha+1}(G)$, and minimality, which concerns arbitrary subgroups, gives $S_\alpha\subseteq K$; this is (1). The same identity with $M$ in place of $T_\alpha$ gives (2), together with {prf:ref}`cor-cps-rank-under-coset-injections`. For (3) apply (1) to $f$ and to $g$; as the induced maps are mutually inverse and the stages contain $N$ and $M$, the equalities follow.
:::

:::{prf:corollary} Corollary 7.5 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: cor-cps-normal-quotient-homomorphisms

Let $N$ and $M$ be normal Polish subgroups of Polish groups $G$ and $H$, write $S_\alpha=s_\alpha^N(G)$ and $T_\alpha=s_\alpha^M(H)$, and let $f\colon G\to H$ be a Borel map inducing a group homomorphism $\varphi\colon G/N\to H/M$.

1. For every $\alpha<\omega_1$, $f(S_\alpha)\subseteq T_\alpha$ and $\varphi(S_\alpha/N)\subseteq T_\alpha/M$.
1. If $\varphi$ is injective, it restricts to injective homomorphisms $S_\alpha/N\to T_\alpha/M$, and $\operatorname{rank}_{\mathrm{Sol}}(N,G)\leq\operatorname{rank}_{\mathrm{Sol}}(M,H)$.

1. If $\varphi$ is an isomorphism, then $\varphi(S_\alpha/N)=T_\alpha/M$, $f^{-1}(T_\alpha)=S_\alpha$ and $f(S_\alpha)M=T_\alpha$ for every $\alpha$, and $f(S_\alpha)=T_\alpha$ if $f$ is surjective.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.cor_solecki_isomorphism`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TCorSoleckiIsomorphism.lean#L128-L172).
:::

:::{prf:proof}

The stages are normal, being preserved by conjugations. A quotient homomorphism satisfies the compatibility conditions of {prf:ref}`cor-cps-nonnormal-compatible-lifts`, which gives (1) and, with {prf:ref}`cor-cps-rank-under-coset-injections`, item (2). For (3), {prf:ref}`lem-cps-classwise-inverse-lift` gives a Borel lift of $\varphi^{-1}$; it is again compatible, since $\varphi^{-1}$ is a homomorphism, and {prf:ref}`cor-cps-nonnormal-compatible-lifts`(3) applies.
:::

Injectivity of $\varphi$ alone does not give item (3): for $f(x)=(x,\sqrt2x)$ from $\mathbb{R}$ to $\mathbb{R}^2$, with $N=\{0\}$ and $M=\mathbb{Q}^2$, one has $s_0^M(\mathbb{R}^2)=\mathbb{R}^2$ but $s_0^N(\mathbb{R})=\{0\}$.

(sec-cps-saint-raymond-rank)=
## The Saint Raymond rank

Saint Raymond measured a Fréchet subspace by the Borel class of the identity map from the subspace topology to the Fréchet topology (Définition 18 of {cite}`SaintRaymond1976`). The same measure makes sense for Polish subgroups and gives nothing new.

:::{prf:definition} Definition 8.1 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: def-cps-saint-raymond-rank

The *Saint Raymond rank* of a Polish subgroup $H$ of a Polish group $G$ is the least countable ordinal $\alpha$ such that every open subset of $H$, in its Polish group topology, belongs to $\boldsymbol{\Sigma}^0_{1+\alpha}(G)|_H$.

Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.saintRaymondRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TThmSaintRaymondRank.lean#L108-L109).
:::

:::{prf:theorem} Theorem 8.2 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: thm-cps-saint-raymond-equals-solecki

The Saint Raymond rank of a Polish subgroup of a Polish group equals its Solecki rank.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.thm_saint_raymond_rank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TThmSaintRaymondRank.lean#L120-L124).
:::

:::{prf:proof}

{prf:ref}`lem-cps-unrelativize` shows that the Saint Raymond rank is at most the Solecki rank. Conversely, following Tsankov {cite}`Tsankov2006`, let $H$ have Saint Raymond rank $\alpha$, let $U$ be an identity neighbourhood of $H$, and choose an identity neighbourhood $V$ of $H$ with $V^{-1}V\subseteq U$ and $A\in\boldsymbol{\Sigma}^0_{1+\alpha}(G)$ with $A\cap H=V$. Then $1\in A^{\Delta V}$, the set $A^{\Delta V}\cap s_\alpha^H(G)$ is open in $s_\alpha^H(G)$ by {prf:ref}`lem-cps-relativize`, and $A^{\Delta V}\cap H\subseteq V^{-1}V\subseteq U$. So the topology of $H$ is induced by $s_\alpha^H(G)$, whence $H$ is closed, and also dense, in $s_\alpha^H(G)$, and $H=s_\alpha^H(G)$.
:::

(sec-cps-sequence-groups)=
## Tree-indexed sequence groups

Every index of $\mathcal{I}_{\mathbb{Z}}$ is attained by subgroups of countable powers, built from three conditions on sequences, summability, bounded variation with limit zero and convergence, imposed along a well-founded tree.

:::{prf:definition} Section 9 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: def-cps-sequence-groups

Let $G$ be a nondiscrete abelian Polish group, written additively, with a compatible complete invariant length $L_G$. For $g=(g_n)\in G^{\mathbb{N}}$ put

$$
L_1(g)=\sum_nL_G(g_n),\qquad L_\infty(g)=\sup_nL_G(g_n).
$$

Let $\ell_1(G,L_G)$ be the group of sequences with $L_1(g)<\infty$, $\mathrm{bv}_0(G,L_G)$ the group of sequences tending to $0$ with $\sum_nL_G(g_{n+1}-g_n)<\infty$, and $\mathrm{c}(G)$ the group of convergent sequences; with the metrics of $L_1$, of $L_1$ applied to the differences together with $L_\infty$, and of $L_\infty$, these are CLI Polish subgroups of $G^{\mathbb{N}}$.

Fix $0<\beta<\omega_1$ and, for each limit $\delta\leq\beta$, an increasing sequence cofinal in $\delta$. The tree $I^\beta$ has a root $r$ of level $\beta$; a node $u$ of level $\delta>0$ has children $u_i$, $i\in\mathbb{N}$, of level $\delta-1$ if $\delta$ is a successor and of the levels of the fixed cofinal sequence if $\delta$ is a limit; nodes of level $0$ are leaves. Put $P_0=G^{\mathrm{leaves}}$, $P_{<\gamma}=\bigcap_{\delta<\gamma}P_\delta$, and let $P_\gamma$ consist of the $x\in P_{<\gamma}$ such that $(x(u_i))_i$ converges at every node $u$ of level $\gamma$, with $x(u)=\lim_ix(u_i)$; the Polish topology of $P_\gamma$ is generated by the pseudolengths $L_G(x(u))$ at leaves and $\sup_iL_G(x(u_i))$ at nodes of level at most $\gamma$. Finally $S_\beta$, $D_\beta$ and $P_\beta$ consist of the $x\in P_{<\beta}$ whose root row $(x(r_i))_i$ belongs to $\ell_1(G,L_G)$, $\mathrm{bv}_0(G,L_G)$ and $\mathrm{c}(G)$, respectively.

Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.SequenceGroups.sequenceLength`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/SequenceExtendedMetrics.lean#L28-L32); Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.SequenceGroups.recursiveSequenceP`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/RecursiveSequencePolishSubgroups.lean#L25-L27); Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.SequenceGroups.recursiveSequenceS`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/RecursiveSequencePolishSubgroups.lean#L33-L35); Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.SequenceGroups.recursiveSequenceD`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/RecursiveSequencePolishSubgroups.lean#L37-L39).
:::

The tree is the one indexed by finite tuples in the paper. The analysis of these groups rests on finite truncations.

:::{prf:lemma} Lemma 9.4 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-construct-element

Let $\sigma<\beta$, $x\in P_\sigma$, and let $F$ be a finite set of nodes of level at most $\sigma$. Let $z\in P_0$ agree with $x$ at the leaves below $F$ and vanish at all other leaves. Then $z\in S_\beta$, and $z(u)=x(u)$ for every node $u$ below $F$, and $z(u)=0$ for every other node. In particular, $S_\beta$ is dense in $P_\sigma$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.construct_element`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TLemmaConstructElement.lean#L15-L47).
:::

:::{prf:proof}

A node $u$ not below $F$ has only finitely many children below $F$. By induction on the level, child values of nodes below $F$ are unchanged and converge as for $x$, while the child sequence of every other node is eventually zero; the root is not below $F$, so its row has finite support. For density, take $F$ to contain the nodes whose pseudolengths define a given neighbourhood of $x$.
:::

:::{prf:lemma} Lemma 9.5 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-closure-neighbourhood

Let $1\leq\gamma<\beta$. For every open neighbourhood $V$ of $0$ in $S_\beta$ there is an open neighbourhood $W$ of $0$ in $P_\gamma$ with $W\subseteq\overline{V}^{\,P_{<\gamma}}\cap P_\gamma$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.closure_neighborhood`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TLemmaClosureNeighborhood.lean#L36-L66).
:::

:::{prf:proof}

Let $V$ contain the elements of $S_\beta$ with $L_1$-norm of the root row and finitely many node pseudolengths, at nodes of a finite set $F$, all below $\varepsilon$. Only finitely many children of nodes of $F$ have level below $\gamma$; let $W$ bound by $\varepsilon$ the pseudolengths at these children and at the nodes of $F$ of level at most $\gamma$, and the finite sum of $L_G(x(r_i))$ over the root children of level below $\gamma$. For $x\in W$ and a basic neighbourhood of $x$ in $P_{<\gamma}$ controlled by a finite set $E$ of nodes of level below $\gamma$, the truncation $z$ of {prf:ref}`lem-cps-construct-element` at $E$ lies in that neighbourhood and in $V$, since deleting child values does not increase suprema and all root children of level at least $\gamma$ vanish for $z$.
:::

:::{prf:proposition} Proposition 9.6 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: prop-cps-sequence-solecki-subgroups

Let $N$ be a Polish subgroup of $P_0$ and $\xi$ a countable ordinal with $1+\xi\leq\beta$ and $S_\beta\subseteq N\subseteq P_{<(1+\xi)}$. Then $s_\eta^N(P_0)=P_{<(1+\eta)}$ for every $\eta\leq\xi$. This applies to $N\in\{S_\beta,D_\beta,P_\beta,P_{<\beta}\}$, and to $N=P_{<\mu}$ with $\xi=\mu$ for a positive limit $\mu\leq\beta$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem.soleckiStage_eq_before_of_sandwich_below`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TPropositionSoleckiSubgroupsP0.lean#L28-L53); Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem.soleckiStage_exactBefore_limit`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TPropositionSoleckiSubgroupsP0.lean#L69-L80); Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.solecki_subgroups_P0`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TPropositionSoleckiSubgroupsP0.lean#L86-L93).
:::

:::{prf:proof}

For $1\leq\gamma<\beta$, $P_\gamma$ is $\boldsymbol{\Pi}^0_3$ in $P_{<\gamma}$ by the Cauchy criterion for countably many rows. {prf:ref}`lem-cps-construct-element`, {prf:ref}`lem-cps-closure-neighbourhood` and {prf:ref}`lem-cps-first-stage-criterion` give $s_1^{S_\beta}(P_{<\gamma})=P_\gamma$, and induction on $\xi$ gives $s_\xi^{S_\beta}(P_0)=P_{<(1+\xi)}$, density settling the stage $0$ and intersections the limits. For general $N$, {prf:ref}`thm-cps-solecki-minimality` gives $s_\eta^N(P_0)\supseteq s_\eta^{S_\beta}(P_0)$; conversely, by induction, $P_\gamma\cap s_\zeta^N(P_0)$ is a $\boldsymbol{\Pi}^0_3$ subgroup of $s_\zeta^N(P_0)$ containing $N$, so $s_{\zeta+1}^N(P_0)\subseteq P_\gamma$ for $\gamma=1+\zeta$.
:::

:::{prf:lemma} Lemma 9.7 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-insertion-homomorphism

Let $1\leq\gamma\leq\beta$ and let $T_{<\gamma}$ be the set of nodes of level below $\gamma$. There is a continuous homomorphism $\Phi\colon G^{T_{<\gamma}}\to P_{<\gamma}$ with $\Phi(z)(v)=z(v)$ for every child $v$ of a node of level $\gamma$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.proper`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TLemmaProper.lean#L14-L28).
:::

:::{prf:proof}

Let $\Phi(z)$ take the value $z(v)$ at every leaf below a child $v$ of a node of level $\gamma$, and $0$ at all other leaves. By induction on the level, $\Phi(z)\in P_{<\gamma}$ with node values $z(v)$ below each such $v$ and $0$ elsewhere. The homomorphism $\Phi$ is Borel, hence continuous by {prf:ref}`thm-cps-automatic-continuity`.
:::

:::{prf:lemma} Lemma 9.8 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-basic-sequence-classes

In $G^{\mathbb{N}}$ the complexity classes of $\ell_1(G,L_G)$, $\mathrm{bv}_0(G,L_G)$ and $\mathrm{c}(G)$ are $\boldsymbol{\Sigma}^0_2$, $D(\boldsymbol{\Pi}^0_2)$ and $\boldsymbol{\Pi}^0_3$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.complexity_sequences`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TLemmaComplexitySequences.lean#L16-L50).
:::

:::{prf:proof}

The upper bounds are read off the definitions. The first two groups are dense and proper, hence not closed, and a $G_\delta$ subgroup is closed; so neither is $\boldsymbol{\Pi}^0_2$. If $\mathrm{bv}_0(G,L_G)$ were $\boldsymbol{\Sigma}^0_2$, a closed piece would contain all its elements of small variation and supremum, among them the finite sequences $(g,\dots,g,0,0,\dots)$ with $0<L_G(g)$ small, and hence their limit, the constant sequence $g$; so {prf:ref}`lem-cps-dual-difference` gives the class $D(\boldsymbol{\Pi}^0_2)$. For $\mathrm{c}(G)$, the finite-support subgroup of $(\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}}$ has rank $1$, so its countable power is exactly $\boldsymbol{\Pi}^0_3$ by {prf:ref}`lem-cps-product-common-rank` and its coset relation $E_0^{\mathbb{N}}$ is not potentially $\boldsymbol{\Sigma}^0_3$ by {prf:ref}`thm-cps-potential-coset-complexity`. With $0<L_G(g_n)<2^{-n-1}$ and a monotone pairing $\langle n,m\rangle$, the map sending $\varphi\in2^{\mathbb{N}\times\mathbb{N}}$ to the sequence with entry $g_n$ or $0$ at $\langle n,m\rangle$ according to $\varphi(n,m)$ reduces $E_0^{\mathbb{N}}$ to the coset relation of $\mathrm{c}(G)$, which therefore is not potentially $\boldsymbol{\Sigma}^0_3$ either.
:::

:::{prf:corollary} Corollary 9.9 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: cor-cps-terminal-relative-classes

For $0<\gamma\leq\beta$ the group $P_\gamma$ is a proper subgroup of $P_{<\gamma}$, and the complexity classes of $S_\beta$, $D_\beta$ and $P_\beta$ in $P_{<\beta}$ are $\boldsymbol{\Sigma}^0_2$, $D(\boldsymbol{\Pi}^0_2)$ and $\boldsymbol{\Pi}^0_3$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.basic_complexity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TCorollaryBasicComplexity.lean#L17-L90).
:::

:::{prf:proof}

{prf:ref}`lem-cps-insertion-homomorphism` produces an element of $P_{<\gamma}$ with a divergent row at a node of level $\gamma$. The root-row map $P_{<\beta}\to G^{\mathbb{N}}$ is a continuous homomorphism pulling $\ell_1$, $\mathrm{bv}_0$ and $\mathrm{c}$ back to $S_\beta$, $D_\beta$ and $P_\beta$, and the insertion map at the root is a continuous right inverse; so the classes of {prf:ref}`lem-cps-basic-sequence-classes` transfer in both directions.
:::

:::{prf:theorem} Theorem 9.3 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: thm-cps-sequence-group-classes

Let $\beta=1+\lambda+n$, where $\lambda$ is zero or a countable limit and $n<\omega$.

1. If $\lambda>0$, then $P_{<\lambda}$ has Solecki rank $\lambda$ and complexity class $\boldsymbol{\Pi}^0_\lambda$ in $P_0$.
1. If $n=0$, then $S_\beta$, $D_\beta$ and $P_\beta$ have Solecki rank $\lambda+1$ and complexity classes $\boldsymbol{\Sigma}^0_{1+\lambda+1}$, $D(\boldsymbol{\Pi}^0_{1+\lambda+1})$ and $\boldsymbol{\Pi}^0_{1+\lambda+2}$ in $P_0$.

1. If $n\geq1$, then $S_\beta$, $D_\beta$ and $P_\beta$ have Solecki rank $\lambda+n+1$; the complexity class of $S_\beta$ and of $D_\beta$ is $D(\boldsymbol{\Pi}^0_{1+\lambda+n+1})$, and that of $P_\beta$ is $\boldsymbol{\Pi}^0_{1+\lambda+n+2}$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.theorem_complexity_P`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TTheoremComplexityP.lean#L19-L90).
:::

:::{prf:proof}

{prf:ref}`prop-cps-sequence-solecki-subgroups` gives $s_{\lambda+n}^N(P_0)=P_{<\beta}$ for the three groups $N$, and {prf:ref}`cor-cps-terminal-relative-classes` their proper relative classes there, so each has rank $\lambda+n+1$, and {prf:ref}`thm-cps-classification-by-stages`(2a)–(2c) gives every class except that of $S_\beta$ for $n\geq1$. In that case write $\beta=\delta+1$ and fix a child $u$ of the root, of level $\delta$. {prf:ref}`lem-cps-insertion-homomorphism` gives a continuous map $\Psi\colon G^{\mathbb{N}}\to P_{<\delta}$ placing $y_i$ at the children $u_i$ and $0$ at the children of the other nodes of level $\delta$; the root row of $\Psi(y)$ has at most one nonzero entry, so $\Psi^{-1}(S_\beta)=\mathrm{c}(G)$, which is not $\boldsymbol{\Sigma}^0_3$ by {prf:ref}`lem-cps-basic-sequence-classes`. As $P_{<\delta}=s_{\lambda+n-1}^{S_\beta}(P_0)$, {prf:ref}`cor-cps-relativize-subgroups` excludes the additive alternative of case (2d). Item (1) follows from {prf:ref}`prop-cps-sequence-solecki-subgroups` with $N=P_{<\lambda}$, the properness of the earlier stages and {prf:ref}`thm-cps-classification-by-stages`(1).
:::

:::{prf:theorem} Theorem 9.1 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: thm-cps-realisation-in-powers

Let $\xi\in\mathcal{I}_{\mathbb{Z}}$ and let $K$ be a nontrivial Polish group. There is a nonopen abelian CLI Polish subgroup $H$ of $K^{\mathbb{N}}$ with $\ell_{\boldsymbol{\Delta}}(K^{\mathbb{N}}/H)=\xi$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.theorem_main`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TTheoremMain.lean#L36-L108).
:::

:::{prf:proof}

Choose $g\neq1$ in $K$ and let $A$ be the closure of the group generated by $g$, a nontrivial abelian Polish group, which has a compatible complete invariant metric. Apply the construction to the nondiscrete group $A^{\mathbb{N}}$: the groups of {prf:ref}`thm-cps-sequence-group-classes`, including $P_{<\lambda}$ at positive limits $\lambda$, together with the trivial subgroup for $\boldsymbol{\Pi}^0_1$, realise every index. The resulting subgroup lies in the closed subgroup $(A^{\mathbb{N}})^{\mathbb{N}}$ of $(K^{\mathbb{N}})^{\mathbb{N}}\cong K^{\mathbb{N}}$; upper bounds extend from a closed subgroup and lower bounds persist by restriction.
:::

The hypothesis that the group is abelian is used in the definition of $\mathrm{bv}_0(G,L_G)$: in general the sequences of finite variation do not form a group.

:::{prf:example} Finite variation in a nonabelian group, Example 9.11 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: ex-cps-nonabelian-variation

Let $a=(1\,2)$ and $b=(2\,3)$ in the symmetric group $\mathfrak{S}_3$. For $i\geq1$ let $\ell_i(g)$ be the least weight of a word in $a$ and $b$ that represents $g\in\mathfrak{S}_3$, where every letter $a$ has weight $2^{-3i}$ and every letter $b$ has weight $2^{-i}$. On the compact group $G=\prod_{i\geq1}\mathfrak{S}_3$ put $L(g)=\sum_i\ell_i(g_i)$. Then $(x,y)\mapsto L(x^{-1}y)$ is a complete metric that defines the topology of $G$, and there are sequences $(x_n)$ and $(y_n)$ in $G$ that converge to $1$ with

$$
\sum_nL(x_n^{-1}x_{n+1})<\infty,\qquad\sum_nL(y_n^{-1}y_{n+1})<\infty,\qquad\sum_nL\bigl((x_ny_n)^{-1}x_{n+1}y_{n+1}\bigr)=\infty.
$$

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.S3VariationExample.nonabelian_variation_counterexample`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/S3NonabelianVariation.lean#L162-L174).
:::

:::{prf:proof}

The function $\ell_i$ is symmetric and subadditive, vanishes only at $1$ and is at most $3\cdot2^{-i}$. So $L$ is continuous and defines a left-invariant metric, whose topology is Hausdorff and coarser than the compact topology of $G$, hence equal to it; and compact metric spaces are complete.

Let $a_i,b_i\in G$ have the entries $a$ and $b$ in the coordinate $i$ and $1$ elsewhere. The sequence $(x_n,y_n)$ is formed by successive blocks, one for each $i\geq1$. The $i$-th block starts at $(1,1)$ and changes $y$ to $b_i$; then $x$ alternates between $1$ and $a_i$ in $2^{i+1}$ steps, while $y=b_i$; at the end $x=1$, and $y$ returns to $1$. Both sequences tend to $1$, and their variations are $\sum_i2^{i+1}2^{-3i}$ and $\sum_i2\cdot2^{-i}$. At each of the $2^{i+1}$ inner steps the increment of $xy$ is $b_i^{-1}a_ib_i$, an element of length at least $2^{-i}$, because a word that represents $b^{-1}ab$ contains the letter $b$. So the variation of $(x_ny_n)$ is at least $\sum_i2^{i+1}2^{-i}=\infty$.
:::

For Solecki ranks alone, subgroups of every rank in countable powers also follow from a theorem of Hjorth, since the stages $s_\alpha^H(G)$ of a subgroup of rank $\rho$ have rank exactly $\alpha$ for $\alpha\leq\rho$ (Remark 9.10 of {cite}`LupiniPolishSubgroupsArXiv2026`). Farah and Solecki asked whether every uncountable Polish group has Polish subgroups of every Solecki rank (Question 6.1 of {cite}`FarahSolecki2006`); Hjorth's theorem settles the abelian case, and {prf:ref}`thm-cps-realisation-in-powers` does not bear on the question beyond it.

:::{prf:theorem} Hjorth, Corollary 3.5 of {cite}`Hjorth2006`
:label: thm-cps-hjorth-unbounded

Let $G$ be an uncountable abelian Polish group. For every $1\leq\alpha<\omega_1$ there is a Polish subgroup of $G$ that is neither $\boldsymbol{\Sigma}^0_\alpha$ nor $\boldsymbol{\Pi}^0_\alpha$ in $G$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.Literature.hjorth_2006_unbounded_borel_ranks`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Literature/HjorthPublishedInput.lean#L19-L22); Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.Literature.hjorth2006CofinalNotPi`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Literature/HjorthPublishedInput.lean#L14-L14).
:::

:::{prf:proof}

This proof differs from Hjorth's. Write $G$ additively and let $\|\cdot\|$ be a complete compatible invariant norm on it.

*A fast independent sequence.* There are a prime number $p$ and a sequence $(g_i)_i$ in $G$ such that $\|g_i\|\leq4^{-i}$ and the following holds: if $x\in\mathbb{Z}^{\mathbb{N}}$ satisfies $|x_i|\leq C2^i$ for some $C$ and all $i$, and $\sum_ix_ig_i=0$, then $p$ divides every $x_i$. To find them, suppose first that for some prime number $p$ the group $G[p]$ of the elements with $px=0$ is uncountable. Then it has uncountably many elements in every neighbourhood of zero, and one chooses $g_i\in G[p]$ by recursion, outside the finite group generated by $g_1,\dots,g_{i-1}$, and so small that $\|g_i\|$ is much smaller than the norms of the nonzero elements of that group. If every $G[p]$ is countable, then so is the torsion subgroup of $G$, and for every integer $c\neq0$ and every $h\in G$ the equation $cx=h$ has only countably many solutions; so $g_i$ can be chosen, with an arbitrary prime number $p$, outside the solutions of these equations with $h$ in the group generated by $g_1,\dots,g_{i-1}$, and small in comparison with the norms of the finitely many combinations of $g_1,\dots,g_{i-1}$ with coefficients $|x_j|\leq i2^j$ that are not zero. In both cases, if $p$ does not divide $x_m$, then the partial sums $\sum_{j\leq i}x_jg_j$ with $i\geq m$ are not zero, and for large $i$ the rest of the series is too small to cancel them.

*Transfer.* The sequences $x\in\mathbb{Z}^{\mathbb{N}}$ with $\sum_i(2^{-i}x_i)^2<\infty$ form a Polish group $L$, and $\sigma(x)=\sum_ix_ig_i$ is a continuous homomorphism from $L$ to $G$. Let $\rho\colon L\to(\mathbb{Z}/p)^{\mathbb{N}}$ be the reduction modulo $p$, so that $\ker\sigma\subseteq\ker\rho$. For a Polish subgroup $N$ of $(\mathbb{Z}/p)^{\mathbb{N}}$, the group $\rho^{-1}(N)$ is a Polish group with the topology of a closed subgroup of $L\times N$, so $H=\sigma(\rho^{-1}(N))$ is a Polish subgroup of $G$. Let $\varphi\colon(\mathbb{Z}/p)^{\mathbb{N}}\to G$ be the continuous map $t\mapsto\sum_i\tilde t_ig_i$, where $\tilde t_i\in\{0,\dots,p-1\}$ represents $t_i$. Since $\ker\sigma\subseteq\ker\rho$, $\varphi^{-1}(H)=N$. If $H$ is $\boldsymbol{\Sigma}^0_\alpha$ or $\boldsymbol{\Pi}^0_\alpha$ in $G$, then so is $N$ in $(\mathbb{Z}/p)^{\mathbb{N}}$. By {prf:ref}`thm-cps-realisation-in-powers` for $K=\mathbb{Z}/p$ and {prf:ref}`thm-cps-potential-coset-complexity` there is a Polish subgroup $N$ that is neither.
:::

The non-Archimedean examples replace summability by eventual vanishing of one coordinate.

:::{prf:definition} Section 9.2 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: def-cps-nonarchimedean-sequence-groups

Let $G$ be a nontrivial countable discrete abelian group and $H=G^{\mathbb{N}}$, with the ultralength $L_H((g_n))=\exp(-\min\{n:g_n\neq0\})$. Let $\sigma(H)$ be the subgroup of $H^{\mathbb{N}}$ of sequences $(h_n)$ such that $h_n(1)=0$ for all but finitely many $n$, a non-Archimedean CLI Polish group when identified with $G^{(\mathbb{N})}\times G^{\mathbb{N}\times(\mathbb{N}\setminus\{1\})}$, the first factor discrete. With the tree $I^\beta$ of {prf:ref}`def-cps-sequence-groups`, let $F_\gamma$ and $F_{<\gamma}$ be the groups $P_\gamma$ and $P_{<\gamma}$ built over $H$ with the supremum ultralengths, and let $Z_\beta$ consist of the $x\in F_{<\beta}$ whose root row lies in $\sigma(H)$, with the graph topology.

Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem.nonarchStage`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/NonarchSequence.lean#L695-L704).
:::

:::{prf:theorem} Theorem 9.13 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: thm-cps-nonarchimedean-sequence-classes

Let $\beta=1+\lambda+n$, where $\lambda$ is zero or a countable limit and $n<\omega$.

1. If $n=0$ and $\lambda>0$, then $F_{<\lambda}$ has Solecki rank $\lambda$ and complexity class $\boldsymbol{\Pi}^0_\lambda$ in $H^{\mathrm{leaves}}$.
1. If $n=0$, then $Z_\beta$ and $F_\beta$ have Solecki rank $\lambda+1$ and complexity classes $\boldsymbol{\Sigma}^0_{1+\lambda+1}$ and $\boldsymbol{\Pi}^0_{1+\lambda+2}$.

1. If $n\geq1$, then $Z_\beta$ and $F_\beta$ have Solecki rank $\lambda+n+1$ and complexity classes $D(\boldsymbol{\Pi}^0_{1+\lambda+n+1})$ and $\boldsymbol{\Pi}^0_{1+\lambda+n+2}$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.theorem_complexity_nAP`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TTheoremComplexityNAP.lean#L22-L95).
:::

:::{prf:proof}

For the summable group $S_\beta$ over $H$ one has $S_\beta\subseteq Z_\beta\subseteq F_{<\beta}$, because each nonzero first coordinate of the root row contributes $e^{-1}$, and $F_\gamma=P_\gamma$. {prf:ref}`prop-cps-sequence-solecki-subgroups` gives $F_{<(1+\xi)}\subseteq s_\xi^{Z_\beta}(F_0)$, and the reverse inclusion follows by induction, since $F_\gamma$ is a $\boldsymbol{\Pi}^0_3$ subgroup of $F_{<\gamma}$ containing $Z_\beta$ ({prf:ref}`thm-cps-solecki-minimality`); the same applies to $F_\beta$ and $F_{<\mu}$. The insertion map of {prf:ref}`lem-cps-insertion-homomorphism` transfers to $Z_\beta$ and $F_\beta$ in $F_{<\beta}$ the relative classes of $\sigma(H)$, a dense proper $\boldsymbol{\Sigma}^0_2$ subgroup which is therefore not $\boldsymbol{\Pi}^0_2$, and of $\mathrm{c}(H)$, which is exactly $\boldsymbol{\Pi}^0_3$ by {prf:ref}`lem-cps-basic-sequence-classes`. This gives the ranks, and the non-Archimedean case of {prf:ref}`thm-cps-classification-by-stages` gives the classes.
:::

:::{prf:theorem} Theorem 9.12 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: thm-cps-nonarchimedean-realisation

Let $\xi\in\omega_1[1/2]$ and let $G$ be a nontrivial countable discrete group. There is a nonopen non-Archimedean CLI Polish subgroup $N$ of $G^{\mathbb{N}}$ with $\ell_{\boldsymbol{\Delta}}(G^{\mathbb{N}}/N)=\xi$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.thm_nonarch_cli_realization`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TThmNonarchCliRealization.lean#L26-L61).
:::

:::{prf:proof}

Replacing $G$ by a nontrivial cyclic subgroup, whose countable power is closed in $G^{\mathbb{N}}$, one may assume $G$ abelian. {prf:ref}`thm-cps-nonarchimedean-sequence-classes`, together with closed subgroups for $\boldsymbol{\Pi}^0_1$, realises every index of $\omega_1[1/2]$ inside a countable power of $H=G^{\mathbb{N}}$, which is isomorphic to $G^{\mathbb{N}}$.
:::

(sec-cps-countable-structures)=
## Coset relations classifiable by countable structures

When the coset relation is classifiable by countable structures, the analysis of Hjorth, Kechris and Louveau excludes the additive alternatives that the non-Archimedean examples of [](#sec-cps-sequence-groups) also avoid, and the attainable indices are exactly those of $\omega_1[1/2]$. The exclusion rests on an additive collapse, {prf:ref}`thm-cps-classifiable-additive-collapse`, which is proved here by a Baire category argument in the group itself. Lupini derives it from Friedman's boundedness theorem, the theorem of Becker and Kechris on Borel actions and the collapse of Hjorth, Kechris and Louveau; that route is described at the end of the section.

:::{prf:definition}
:label: def-cps-classifiable-countable-structures

An equivalence relation $E$ on a standard Borel space $X$ is *classifiable by countable structures* if, for some countable first-order language $L$, there is a Borel map $X\to\mathrm{Mod}_L$ into the space of $L$-structures with universe $\mathbb{N}$ that reduces $E$ to isomorphism; equivalently, $E$ Borel reduces to isomorphism of binary relations on $\mathbb{N}$ (p. 62 of {cite}`Friedman2000`). For an equivalence relation $E$ on $X$, let $E^+$ be the relation on $X^{\mathbb{N}}$ under which $(x_n)\mathrel{E^+}(y_n)$ when every $x_n$ is $E$-related to some $y_m$ and every $y_m$ to some $x_n$. Friedman's relations $T(\alpha)$, $\alpha<\omega_1$, are defined by letting $T(0)$ be equality on $\mathbb{N}$, $T(\alpha+1)=T(\alpha)^+$, and $T(\lambda)$ the disjoint sum of the relations $T(\alpha)$, $\alpha<\lambda$, at limits $\lambda$ (p. 62 of {cite}`Friedman2000`).

Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.CountableStructures.CountableStructuresClassifiability`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/CountableStructureCodes.lean#L28-L30).
:::

:::{prf:lemma} Lusin–Sierpiński, Theorem 21.6 of {cite}`Kechris1995`
:label: lem-cps-analytic-baire

Every analytic subset of a Polish space has the Baire property.

Formalised in the PaperFormalizer toolkit as [`MeasureTheory.AnalyticSet.baireMeasurableSet`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Foundations/AnalyticBaire.lean#L160-L166).
:::

:::{prf:proof}

For a subset $A$ of a Polish space $X$, let $\widehat{A}$ be the set of the points $x$ such that $A\cap U$ is nonmeagre for every open neighbourhood $U$ of $x$. This set is closed and contained in $\overline{A}$, and $A\setminus\widehat{A}$ is meagre because $X$ has a countable basis. If $A=\bigcup_nA_n$, then $D=\widehat{A}\setminus\bigcup_n\widehat{A_n}$ is meagre as well. Otherwise, $D$ being Borel, there is a nonempty open set $O$ with $O\setminus D$ meagre, and $O$ meets $D\subseteq\widehat{A}$; but $A\cap O$ is contained in the union of $O\setminus D$ and the sets $A_n\setminus\widehat{A_n}$, so it is meagre, a contradiction.

Now let $g\colon\mathbb{N}^{\mathbb{N}}\to X$ be continuous with image $A$, and for a finite sequence $s$ let $A_s$ be the image of the set of the sequences that extend $s$. Since $A_s=\bigcup_nA_{s^\frown n}$, the union $M$ of the countably many sets $\widehat{A_s}\setminus\bigcup_n\widehat{A_{s^\frown n}}$ is meagre. If $x\in\widehat{A}\setminus M$, there is a sequence $z\in\mathbb{N}^{\mathbb{N}}$ with $x\in\widehat{A_{z|k}}\subseteq\overline{A_{z|k}}$ for every $k$, and the continuity of $g$ at $z$ gives $x=g(z)\in A$. So $\widehat{A}\setminus A\subseteq M$, and $A$ differs from the closed set $\widehat{A}$ by a meagre set.
:::

:::{prf:theorem} Additive collapse
:label: thm-cps-classifiable-additive-collapse

Let $\Gamma$ be a Polish group that has a countable basis $\mathcal{Q}$ invariant under right translations, and let $\Gamma$ act continuously on a Polish space $X$. Let $\varphi\colon N\to K$ be a continuous homomorphism of Polish groups and $f\colon K\to X$ a Borel map such that, for all $x,y\in K$, the points $f(x)$ and $f(y)$ are in the same $\Gamma$-orbit if and only if $x^{-1}y\in\varphi(N)$. If $\varphi(N)\in\boldsymbol{\Sigma}^0_3(K)$, then $\varphi(N)\in\boldsymbol{\Sigma}^0_2(K)$.

Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.ComplexityPolishSubgroups20261115.ClassifiableCollapse.isSigma_two_range_of_reduction`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/ClassifiableAdditiveCollapse.lean#L389-L493).
:::

:::{prf:proof}

Write $\varphi(N)=\bigcup_jF_j$ with $G_\delta$ sets $F_j$, let $C$ be a dense $G_\delta$ subset of $K$ on which $f$ is continuous ({prf:ref}`lem-cps-borel-continuous-comeagre`), and let $\mathcal{U}$ be a countable basis of $K$. For $x\in K$ and $Q\in\mathcal{Q}$, let $D_Q(x)$ be the set of the $y\in C$ with $f(y)\in Q\cdot f(x)$, which is a subset of $x\varphi(N)$, and let the *$Q$-type* $\tau_Q(x)$ be the set of the $U\in\mathcal{U}$ that meet $D_Q(x)$. For $Q\in\mathcal{Q}$, $U\in\mathcal{U}$ and an index $j$, let $T_{Q,U,j}$ be the set of the $x$ for which $D_Q(x)\cap U$ is nonempty and has $xF_j\cap D_Q(x)\cap U$ as a dense subset. The sets $\{x:U\in\tau_Q(x)\}$ and $\{x:xF_j\cap D_Q(x)\cap U\neq\emptyset\}$ are projections of Borel subsets of $K\times K\times\Gamma$, so they have the Baire property by {prf:ref}`lem-cps-analytic-baire`, and so do the sets $T_{Q,U,j}$. Hence there is a comeagre set $W\subseteq C$ in which all the sets $\{x:U\in\tau_Q(x)\}$ and $T_{Q,U,j}$ are relatively open and closed.

(1) Every $x\in C$ belongs to some $T_{Q,U,j}$. The set $P_x=\{(y,h)\in C\times\Gamma:f(y)=h\cdot f(x)\}$ is closed in $C\times\Gamma$, hence Polish, and it is nonempty and covered by the $G_\delta$ sets $\{(y,h)\in P_x:y\in xF_j\}$. By the Baire category theorem one of them is dense in a nonempty set $P_x\cap(U\times Q)$ with $U\in\mathcal{U}$ and $Q\in\mathcal{Q}$, and the projection of this set to $K$ is $D_Q(x)\cap U$. Consequently some $T_{Q,U,j}$ is not meagre, and there is a nonempty open set $G$ with $W\cap G\subseteq T_{Q,U,j}$. Fix such $Q$, $U$, $j$ and $G$.

(2) If $x,x'\in T_{Q,U,j}$ have the same $Q$-type, then $x^{-1}x'\in\varphi(N)$. Indeed $D_Q(x)\cap U$ and $D_Q(x')\cap U$ meet the same open sets, so they have the same closure $Z\neq\emptyset$. The sets $xF_j\cap Z$ and $x'F_j\cap Z$ are dense $G_\delta$ subsets of $Z$, so they have a common point $z$, and $x^{-1}x'=(x^{-1}z)(x'^{-1}z)^{-1}\in\varphi(N)$.

(3) For an open neighbourhood $V$ of the identity in $N$, let $S_V$ be the set of the $x\in W\cap G$ such that $x\varphi(v)\in W$ and $\tau_Q(x\varphi(v))=\tau_Q(x)$ for almost all $v\in V$. Some $S_V$ is not meagre. Otherwise, letting $V$ range over a countable basis of neighbourhoods of the identity, the set $R=W\setminus\bigcup_VS_V$ is comeagre in $K$. By the theorem of Kuratowski and Ulam (Theorem 8.41 of {cite}`Kechris1995`) there is $x\in G$ with $x\varphi(n)\in R$ for almost all $n\in N$. If $f(x\varphi(n))=g\cdot f(x)$ with $g\in\Gamma$, then $D_Q(x\varphi(n))=D_{Qg}(x)$ and $Qg\in\mathcal{Q}$; so the points of $x\varphi(N)$ have only countably many $Q$-types. The nonempty open set $\{n:x\varphi(n)\in G\}$ is therefore covered, up to a meagre set, by countably many sets $\{n:x\varphi(n)\in W\cap G,\ \tau_Q(x\varphi(n))=\tau\}$, which have the Baire property by the choice of $W$, and one of them, $E$ say, is comeagre in a nonempty open set $O$ on which $x\varphi(n)\in G$. Choose $n\in O\cap E$ with $x\varphi(n)\in R$ and a basic $V$ with $nV\subseteq O$. For almost all $v\in V$ the element $nv$ is in $E$, so $x\varphi(n)\in S_V$, which contradicts $x\varphi(n)\in R$. Fix $V$ such that $S_V$ is not meagre, and a point $x_0\in S_V$ such that $S_V$ is not meagre in any neighbourhood of $x_0$.

(4) If $k\in\overline{\varphi(V)}$ and $x_0k\in G$, then $k\in\varphi(N)$. The set $\{x:xk\in G\}$ is a neighbourhood of $x_0$ and $\{x:xk\in W\}$ is comeagre, so there is $x\in S_V$ with $xk\in W\cap G$. Let $U'\in\mathcal{U}$. By the choice of $W$, the point $xk$ has a neighbourhood $O'$ such that $U'\in\tau_Q(y)$ if and only if $U'\in\tau_Q(xk)$ for all $y\in O'\cap W$. The open set $\{v\in V:x\varphi(v)\in O'\}$ is nonempty because $k\in\overline{\varphi(V)}$, so it contains some $v$ with $x\varphi(v)\in W$ and $\tau_Q(x\varphi(v))=\tau_Q(x)$; hence $U'\in\tau_Q(xk)$ if and only if $U'\in\tau_Q(x)$. So $x$ and $xk$ are points of $W\cap G\subseteq T_{Q,U,j}$ with the same $Q$-type, and (2) gives $k\in\varphi(N)$.

Finally, let $L$ be a closed neighbourhood of the identity in $K$ with $x_0L\subseteq G$. By (4) the closed set $L'=L\cap\overline{\varphi(V)}$ is contained in $\varphi(N)$, and $\varphi^{-1}(L')$ is a neighbourhood of the identity in $N$. As $N$ is separable, countably many translates $n_i\varphi^{-1}(L')$ cover it, and $\varphi(N)=\bigcup_i\varphi(n_i)L'$ is $\boldsymbol{\Sigma}^0_2$.
:::

The group $S_\infty$ of permutations of $\mathbb{N}$ has a countable basis invariant under right translations, formed by the sets $\{\pi:\pi^{-1}(i)=p_i\text{ for }i\leq n\}$ with $n\in\omega$ and $p_1,\ldots,p_n\in\mathbb{N}$, and the traces of these sets are such a basis of any closed subgroup.

:::{prf:proposition}
:label: prop-cps-nonarchimedean-actions-classifiable

Let a non-Archimedean Polish group $Q$ act in a Borel way on a standard Borel space $X$. The orbit relation of the action is classifiable by countable structures.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.CountableStructures.NonarchAction.countableStructuresClassifiability_of_nonarchimedean_borel_action`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/NonarchBorelActionClassification.lean#L137-L156).
:::

:::{prf:proof}

Let $(U_n)$ be a basis of neighbourhoods of the identity formed by open subgroups, let $M$ be the countable disjoint union of the sets $Q/U_n$, and let $(A_j)$ be a sequence of Borel sets that separates the points of $X$. The group $Q$ acts on $M$ by left translations, and this identifies it with a closed subgroup of the group of permutations of $M$. For $x\in X$, let $\mathcal{M}_x$ be the structure on $M$ that has a relation for each $Q$-orbit of finite tuples of elements of $M$ and, for each $j$, a unary predicate $P_j$, which holds at $c\in M$ if the set $\{h\in c:h^{-1}\cdot x\in A_j\}$ is not meagre. The map $x\mapsto\mathcal{M}_x$ is Borel, because category quantifiers preserve Borel sets (Theorem 16.1 of {cite}`Kechris1995`), and the translation by $g\in Q$ is an isomorphism from $\mathcal{M}_x$ onto $\mathcal{M}_{g\cdot x}$.

Conversely, let $\sigma$ be an isomorphism from $\mathcal{M}_x$ onto $\mathcal{M}_y$. Since $\sigma$ preserves the orbits of all finite tuples, it is in the closure of $Q$ in the group of permutations of $M$, so it is the translation by some $g\in Q$. Replacing $x$ by $g\cdot x$, we may assume that the predicates $P_j$ of $\mathcal{M}_x$ and $\mathcal{M}_y$ are the same. If the Borel set $\{h:h^{-1}\cdot x\in A_j,\ h^{-1}\cdot y\notin A_j\}$ were not meagre, it would be comeagre in some coset $c\in M$, and $P_j$ would hold at $c$ in $\mathcal{M}_x$ but not in $\mathcal{M}_y$. By symmetry, almost all $h\in Q$ satisfy $h^{-1}\cdot x\in A_j\Leftrightarrow h^{-1}\cdot y\in A_j$ for every $j$, that is, $h^{-1}\cdot x=h^{-1}\cdot y$, and so $x=y$.
:::

:::{prf:theorem} Theorem 7.7 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: thm-cps-countable-structures

Let $N$ be a nonopen Polish subgroup of a Polish group $G$ whose coset relation $E_N^G$ is classifiable by countable structures. Then $\ell_{\boldsymbol{\Delta}}(G/N)\in\omega_1[1/2]$, and for every Polish subgroup $K$ with $N\leq K\leq G$,

$$
N\in\boldsymbol{\Sigma}^0_3(K)\quad\Longrightarrow\quad N\in\boldsymbol{\Sigma}^0_2(K),
$$

that is, $\ell_{\boldsymbol{\Delta}}(K/N)\leq\tfrac12$. Conversely, every $\xi\in\omega_1[1/2]$ is $\ell_{\boldsymbol{\Delta}}(\mathbb{Z}^{\mathbb{N}}/N)$ for some nonopen non-Archimedean Polish subgroup $N$ of $\mathbb{Z}^{\mathbb{N}}$ whose coset relation is classifiable by countable structures.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.thm_countable_structures`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TThmCountableStructures.lean#L155-L173).
:::

:::{prf:proof}

Let $N\leq K\leq G$. The inclusion of $K$ in $G$ reduces $E_N^K$ to $E_N^G$, so for some countable language $L$ there is a Borel map $f\colon K\to\mathrm{Mod}_L$ such that $xN=yN$ if and only if $f(x)$ and $f(y)$ are isomorphic, that is, in the same orbit of the continuous action of $S_\infty$ on $\mathrm{Mod}_L$. {prf:ref}`thm-cps-classifiable-additive-collapse`, applied with $\Gamma=S_\infty$ and the inclusion of $N$ in $K$, gives the displayed implication.

In {prf:ref}`thm-cps-classification-by-stages`, case (2b) is then excluded, because $D(\boldsymbol{\Pi}^0_2)(S)\subseteq\boldsymbol{\Sigma}^0_3(S)$; and in the additive alternative of case (2d), {prf:ref}`cor-cps-relativize-subgroups` gives $N\in\boldsymbol{\Sigma}^0_3(T)$, hence $N\in\boldsymbol{\Sigma}^0_2(T)\subseteq\boldsymbol{\Pi}^0_3(T)$ and $N=s_1^N(T)=s_{\lambda+n-1}^N(G)$, against the rank. The remaining indices are those of $\omega_1[1/2]$. The realisations come from {prf:ref}`thm-cps-nonarchimedean-realisation` with $G=\mathbb{Z}$; their coset relations are classifiable by countable structures by {prf:ref}`prop-cps-nonarchimedean-actions-classifiable`.
:::

Lupini proves the implication in {prf:ref}`thm-cps-countable-structures` by means of the results quoted in the rest of this section. {prf:ref}`lem-cps-classifiable-borel-target`, which depends on Friedman's theorem, and {prf:ref}`lem-cps-classwise-borel-embedding` make $E_N^K$ Borel bireducible with the orbit relation of a Borel action of a non-Archimedean Polish group on an invariant Borel set; by {prf:ref}`thm-cps-becker-kechris` this action is continuous for a suitable Polish topology. If $N\in\boldsymbol{\Sigma}^0_3(K)$, then the orbit relation is potentially $\boldsymbol{\Sigma}^0_3$, {prf:ref}`thm-cps-hkl-collapse` makes it potentially $\boldsymbol{\Sigma}^0_2$, and {prf:ref}`thm-cps-potential-coset-complexity` gives $N\in\boldsymbol{\Sigma}^0_2(K)$. The proof of {prf:ref}`thm-cps-hkl-collapse` given below works for Borel actions, so that {prf:ref}`thm-cps-becker-kechris`, which is only quoted, is not needed.

:::{prf:theorem} Friedman, Theorem 1.5 of {cite}`Friedman2000`
:label: thm-cps-friedman-boundedness

If a Borel equivalence relation $E$ on a Polish space is classifiable by countable structures, then $E$ is Borel reducible to $T(\alpha)$ for some $\alpha<\omega_1$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.Literature.friedmanBoundedness_of_classifiability`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Literature/CountableStructurePublishedInputs.lean#L35-L42); Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.CountableStructures.friedmanBoundedness`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/FriedmanBoundednessProof.lean#L491-L511).
:::

:::{prf:proof}

Let $f$ be a Borel reduction of $E$ to isomorphism of binary relations on $\mathbb{N}$. For binary relations $R,S$ on $\mathbb{N}$ and tuples $a,b\in\mathbb{N}^k$, define $(R,a)\sim_\alpha(S,b)$ by recursion on $\alpha<\omega_1$: the tuples $a$ and $b$ satisfy the same atomic formulas, equalities included, in $R$ and $S$, and for every $\beta<\alpha$ each $c\in\mathbb{N}$ has some $d\in\mathbb{N}$, and each $d$ some $c$, with $(R,a^\frown c)\sim_\beta(S,b^\frown d)$. The relations $\sim_\alpha$ decrease with $\alpha$, and an isomorphism $\pi$ of $R$ onto $S$ gives $(R,a)\sim_\alpha(S,\pi(a))$ for all $\alpha$ and $a$.

(1) Each $\sim_\alpha$ is Borel reducible to some $T(\gamma)$ with $\gamma<\omega_1$. Note first that $T(\gamma)$ is Borel reducible to $T(\gamma')$ when $\gamma\leq\gamma'$. If a relation $D$ is Borel reducible to $T(\gamma)$ and the maps $h_c$, $c\in\mathbb{N}$, are Borel, then the relation $(h_c(p))_c\mathrel{D^+}(h_c(q))_c$ between $p$ and $q$ is Borel reducible to $T(\gamma+1)$. If relations $E_n$, $n\in\mathbb{N}$, on the same space are Borel reducible to $T(\gamma_n)$, one may assume that the ordinals $\gamma_n$ are distinct and smaller than a limit $\lambda<\omega_1$; if $f_n$ reduces $E_n$ to $T(\gamma_n)$, the map $p\mapsto(f_n(p))_n$ reduces $\bigcap_nE_n$ to $T(\lambda)^+=T(\lambda+1)$, since points of different summands of $T(\lambda)$ are not related. Now $\sim_\alpha$ is a countable intersection of relations $u(p)=u(q)$, with Borel functions $u$ into $\mathbb{N}$, which express that the atomic formulas agree, and of the relations $(h_c(p))_c\mathrel{\sim_\beta^+}(h_c(q))_c$ with $\beta<\alpha$ and $h_c(R,a)=(R,a^\frown c)$. The claim follows by induction on $\alpha$.

(2) There is $\alpha<\omega_1$ such that $(f(x),\emptyset)\not\sim_\alpha(f(y),\emptyset)$ whenever $x$ and $y$ are not $E$-related. The set of the pairs $(f(x),f(y))$ with $(x,y)\notin E$ is analytic; if it is not empty, it is the image of a continuous map $(g_1,g_2)$ on $\mathbb{N}^{\mathbb{N}}$. Call a finite sequence of pairs $(c_i,d_i)_{i<k}$ an *attempt* from $R$ to $S$ if $(c_i)_{i<k}$ and $(d_i)_{i<k}$ satisfy the same atomic formulas in $R$ and $S$, if $c_{2i}=i+1$ for $2i<k$, and if $d_{2i+1}=i+1$ for $2i+1<k$. Let $\mathcal{T}$ be the tree of the pairs $(s,p)$ of finite sequences of the same length such that $p$ is an attempt from $g_1(z)$ to $g_2(z)$ for some $z\in\mathbb{N}^{\mathbb{N}}$ that extends $s$. An infinite branch of $\mathcal{T}$ would give a point $z\in\mathbb{N}^{\mathbb{N}}$ and an infinite sequence of pairs, each initial segment $p$ of which is an attempt from $g_1(z')$ to $g_2(z')$ for points $z'$ arbitrarily close to $z$, and hence from $g_1(z)$ to $g_2(z)$, because this is a closed condition on $z'$; the whole sequence would be the graph of an isomorphism from $g_1(z)$ onto $g_2(z)$, which are not isomorphic. So $\mathcal{T}$ is a well-founded tree on a countable set, and its rank function $\rho$ has countable values, where $\rho(t)$ is the least ordinal larger than $\rho(t')$ for all immediate extensions $t'$ of $t$.

If $t=(s,p)\in\mathcal{T}$, $p=(c_i,d_i)_{i<k}$, and $z$ is a point extending $s$ such that $p$ is an attempt from $g_1(z)$ to $g_2(z)$, then $(g_1(z),(c_i)_{i<k})\not\sim_{\rho(t)+1}(g_2(z),(d_i)_{i<k})$. This is proved by induction on $\rho(t)$. Suppose the contrary. If $k=2i$, put $c_k=i+1$ and choose $d_k$ such that $(g_1(z),(c_i)_{i\leq k})\sim_{\rho(t)}(g_2(z),(d_i)_{i\leq k})$; if $k=2i+1$, put $d_k=i+1$ and choose $c_k$. The longer sequence is an attempt from $g_1(z)$ to $g_2(z)$, so with the next term of $z$ it gives an immediate extension $t'$ of $t$ in $\mathcal{T}$. Since $\rho(t')+1\leq\rho(t)$, this contradicts the induction hypothesis for $t'$. The case of the empty sequences gives (2) with $\alpha=\rho(\emptyset)+1$.

By (2), $x\mathrel{E}y$ if and only if $(f(x),\emptyset)\sim_\alpha(f(y),\emptyset)$, and (1) gives the theorem.
:::

:::{prf:theorem} Becker–Kechris, Theorem 4.4.6 of {cite}`Gao2009`
:label: thm-cps-becker-kechris

Let a Polish group act in a Borel way on a standard Borel space $Y$. Then $Y$ carries a Polish topology, generating its Borel sets, for which the action is continuous.

Stated, without a proof, in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.Literature.Gao446Statement`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Foundations/GaoPolishActionTopologyStatement.lean#L14-L20).
:::

The theorem is due to Becker and Kechris {cite}`BeckerKechris1996`.

:::{prf:theorem} Hjorth–Kechris–Louveau, Theorem 4.1(ii) of {cite}`HKL1998`
:label: thm-cps-hkl-collapse

Let $Q$ be a closed subgroup of the group $S_\infty$ of permutations of $\mathbb{N}$, acting continuously on a Polish space $X$. If the orbit relation $E_Q^X$ is potentially $\boldsymbol{\Sigma}^0_3$, then it is potentially $\boldsymbol{\Sigma}^0_2$. See also (Theorem 12.5.7 of {cite}`Gao2009`).

Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.ComplexityPolishSubgroups20261115.CountableStructures.NonarchAction.potentialSigma_two_of_three`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/NonarchOrbitCollapse.lean#L51-L64); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.ComplexityPolishSubgroups20261115.Literature.hklCountableAdditiveCollapse`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/PermutationOrbitCollapse.lean#L343-L348).
:::

:::{prf:proof}

As noted after {prf:ref}`thm-cps-classifiable-additive-collapse`, $Q$ has a countable basis $\mathcal{P}$ of nonempty open sets that is invariant under right translations. Only this property of $Q$ will be used, together with the action being Borel. So the topology of $X$ may be replaced by a Polish topology with the same Borel sets for which $E=E_Q^X$ is $\boldsymbol{\Sigma}^0_3$. Write $E=\bigcup_jF_j$ with $G_\delta$ sets $F_j$, and let $\mathcal{U}$ be a countable basis of $X$. For $P\in\mathcal{P}$, let the *$P$-type* $\tau_P(x)$ of a point $x$ be the set of the $U\in\mathcal{U}$ for which $\{h\in P:h\cdot x\in U\}$ is not meagre, and call $x$ *$P$-good* if there are $P'\in\mathcal{P}$ and $j$ such that $(k\cdot x,h\cdot x)\in F_j$ for almost all $(k,h)\in P'\times P$.

(1) Every point $x$ is $P$-good for some $P$: the Borel sets $\{(k,h):(k\cdot x,h\cdot x)\in F_j\}$ cover $Q\times Q$, so one of them is comeagre in some product $P'\times P$. If $x$ is $P$-good and $g\in Q$, then $g\cdot x$ is $Pg^{-1}$-good and $\tau_{Pg^{-1}}(g\cdot x)=\tau_P(x)$.

(2) If $x$ is $P$-good, $x'$ is $P'$-good and $\tau_P(x)=\tau_{P'}(x')$, then $x\mathrel{E}x'$. Let $Z$ be the closed set of the points that belong to no $U\in\mathcal{U}\setminus\tau_P(x)$. Then $h\cdot x\in Z$ for almost all $h\in P$, so $Z$ is not empty, and every $U\in\mathcal{U}$ that meets $Z$ is in $\tau_P(x)$. By the theorem of Kuratowski and Ulam there are $k\in Q$ and $j$ such that $(k\cdot x,h\cdot x)\in F_j$ for almost all $h\in P$. The $G_\delta$ subset $\{w\in Z:(k\cdot x,w)\in F_j\}$ of $Z$ is dense: if $U\in\tau_P(x)$, there is $h\in P$ with $h\cdot x\in U\cap Z$ and $(k\cdot x,h\cdot x)\in F_j$. The same argument applies to $x'$ and $P'$, with the same set $Z$. The two dense $G_\delta$ subsets of $Z$ have a common point $w$, and $x\mathrel{E}w\mathrel{E}x'$.

By (1) and (2), $E$ is the union, over the countably many pairs $(P,P')$, of the sets of the pairs $(x,x')$ such that $x$ is $P$-good, $x'$ is $P'$-good and $\tau_P(x)=\tau_{P'}(x')$. The sets $\{x:x\text{ is }P\text{-good}\}$ and $\{x:U\in\tau_P(x)\}$ are countably many Borel sets (Theorem 16.1 of {cite}`Kechris1995`), so they are open and closed for some finer Polish topology on $X$ with the same Borel sets (Section 13.A of {cite}`Kechris1995`). For this topology $E$ is a countable union of closed sets.
:::

:::{prf:lemma} Lemma 7.6 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-classifiable-borel-target

Let $E$ be a Borel equivalence relation on a standard Borel space $X$ that is classifiable by countable structures. There are a non-Archimedean Polish group $Q$, a standard Borel space $Y$ with a Borel action of $Q$ whose orbit relation $F$ is Borel, and a Borel reduction of $E$ to $F$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.Literature.exists_borel_permutation_orbit_target`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Literature/CountableStructurePublishedInputs.lean#L62-L81); Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.Literature.friedmanBoundedRankCoding`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Literature/CountableStructurePublishedInputs.lean#L48-L57).
:::

:::{prf:proof}

By {prf:ref}`thm-cps-friedman-boundedness` it suffices to reduce each $T(\alpha)$ to such an orbit relation $F_\alpha$, by induction on $\alpha$. For $\alpha=0$ take the trivial group acting on $\mathbb{N}$. Given $f\colon X_\alpha\to Y_\alpha$ reducing $T(\alpha)$ to $F_\alpha$, let $Q_{\alpha+1}=Q_\alpha^{\mathbb{N}}\rtimes S_\infty$ act on $Y_\alpha^{\mathbb{N}}$ by $((q_n),\pi)\cdot(y_n)=(q_{\pi^{-1}(n)}\cdot y_{\pi^{-1}(n)})$; two sequences are in the same orbit exactly when every $F_\alpha$-class contains equally many terms of each, a Borel condition. With a surjection $p\colon\mathbb{N}\to\mathbb{N}$ with infinite fibres, $(x_n)\mapsto(f(x_{p(n)}))$ reduces $T(\alpha+1)$ to $F_{\alpha+1}$, since every class is met by none or infinitely many terms. At limits take products of the groups and disjoint sums of the spaces.
:::

:::{prf:lemma} Kechris–Macdonald, Lemma 3.8 of {cite}`KechrisMacdonald2016`
:label: lem-cps-classwise-borel-embedding

Let $N\leq K$ be Polish subgroups of a Polish group, let a Polish group $Q$ act in a Borel way on a standard Borel space $Y$ with Borel orbit relation $F$, and let $f\colon K\to Y$ be a Borel reduction of $E_N^K$ to $F$. Then the $F$-saturation $Y_0$ of $f(K)$ is a $Q$-invariant Borel set, and there is a Borel map $g\colon Y_0\to K$ such that $f(g(y))\mathrel{F}y$ and $g(f(x))N=xN$ for all $y\in Y_0$ and $x\in K$; in particular $E_N^K$ and the restriction of $F$ to $Y_0$ are Borel bireducible.

Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.ComplexityPolishSubgroups20261115.CosetComplexity.classwiseBorelEmbedding_coset`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/CosetClasswiseEmbedding.lean#L22-L56); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.ComplexityPolishSubgroups20261115.CosetComplexity.classwiseBorelEmbedding_intrinsicCoset`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/CountableStructureClasswiseCoset.lean#L16-L51).
:::

:::{prf:proof}

Fix a Polish topology on $Y$ that generates its Borel sets. The set $P=\{(y,x)\in Y\times K:f(x)\mathrel{F}y\}$ is Borel, its projection to $Y$ is $Y_0$, and its section over $y\in Y_0$ is a coset $xN$. If $R\subseteq P$ is Borel, there is a Borel set $B_R\subseteq Y$ such that, for every $(y,x)\in P$, one has $y\in B_R$ if and only if $\{a\in N:(y,xa)\in R\}$ is not meagre in $N$. Indeed, for given $y$ this condition does not depend on $x$, and it defines a Borel subset $P'$ of $P$ (Theorem 16.1 of {cite}`Kechris1995`); the projections of $P'$ and $P\setminus P'$ to $Y$ are disjoint analytic sets, which are separated by a Borel set.

Choose a complete metric on $P$ whose topology is Polish, generates the Borel sets of $P$ and makes the projection $\pi\colon P\to Y$ continuous, and closed sets $R_s\subseteq P$, indexed by the finite sequences $s$ in $\mathbb{N}$, with $R_\emptyset=P$, $R_s=\bigcup_nR_{s^\frown n}$ and $\operatorname{diam}R_s\leq1/k$ for $s$ of length $k\geq1$. If $y\in Y_0$, then $y\in B_{R_\emptyset}$, and $y\in B_{R_s}$ implies $y\in B_{R_{s^\frown n}}$ for some $n$. Taking the least such $n$ at each step, one obtains a sequence $z\in\mathbb{N}^{\mathbb{N}}$ with $y\in B_{R_{z|k}}$ for every $k$. The sets $\pi^{-1}(y)\cap R_{z|k}$ are nonempty, closed and decreasing, and their diameters tend to $0$, so they have exactly one common point $q(y)$. The map $q\colon Y_0\to P$ is Borel for the Borel structure induced by $Y$, and $\pi(q(y))=y$. The set $\{p\in P:q(\pi(p))=p\}$ is therefore Borel, and $\pi$ maps it injectively onto $Y_0$, so $Y_0$ is Borel by the Lusin–Souslin theorem; it is $Q$-invariant because it is $F$-invariant. Let $g(y)$ be the second coordinate of $q(y)$. Then $f(g(y))\mathrel{F}y$ for $y\in Y_0$, and for $y=f(x)$ this gives $g(f(x))N=xN$.
:::

(sec-cps-frechet-banach)=
## Fréchet and Banach subspaces

The additive group of a separable Fréchet space is a Polish group, and the linear analogue of a Polish subgroup is a Fréchet subspace. All vector spaces here are real. A subset of a Fréchet space is *bounded* if it is absorbed by every zero neighbourhood, and a Fréchet space is a Banach space if and only if it has a bounded zero neighbourhood.

:::{prf:definition} Definition 10.1 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: def-cps-frechet-subspace

Let $X$ be a separable Fréchet space. A linear subspace $Y$ of $X$ is a *Fréchet subspace* if it carries a separable Fréchet space topology whose open sets are Borel in $X$; equivalently, $Y$ is the image of a continuous linear map from a separable Fréchet space into $X$ (Proposition 4 of {cite}`SaintRaymond1976`). It is a *Banach subspace* if it is the image of a continuous linear map from a separable Banach space into $X$.

Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.FrechetSubspace`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/FrechetSubspaceOpenBorel.lean#L26-L29).
:::

A Fréchet subspace is a Polish subgroup of the additive group, so its Fréchet topology is unique; Saint Raymond calls these subspaces the subspaces with a separable model {cite}`SaintRaymond1976`.

:::{prf:lemma} Section 10 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-frechet-convex-basis

A linear subspace $Y$ of a separable Fréchet space $X$ is a Fréchet subspace if and only if it is a Polish subgroup of the additive group of $X$ whose Polish topology has a basis of absolutely convex zero neighbourhoods.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.frechetSubspace_iff_exists_polishSubgroup_absConvexBasis`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/FrechetIntrinsicConvexityIff.lean#L51-L74).
:::

:::{prf:proof}

A Fréchet topology is locally convex. Conversely, if $U$ is an absolutely convex zero neighbourhood of the Polish group $Y$, its span is an open subgroup, hence of countable index, hence all of $Y$, since a nonzero real vector space is uncountable; so $U$ is absorbing and its gauge is a seminorm. Choosing $W$ absolutely convex with $W+W\subseteq U$ shows that these seminorms define the group topology. Thus $Y$ is a metrisable locally convex space, complete in its group uniformity, that is, a Fréchet space.
:::

:::{prf:lemma} Lemma 10.2 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-frechet-first-stage

If $Y$ is a Fréchet subspace of a separable Fréchet space $X$, then $s_1^Y(X)$ is a Fréchet subspace of $X$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.frechetable_solecki`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TLemmaFrechetableSolecki.lean#L43-L46).
:::

:::{prf:proof}

By {prf:ref}`lem-cps-solecki-first-stage`, $x\in s_1^Y(X)$ if and only if $x+Y$ meets $\overline{V}^{\,X}$ for every zero neighbourhood $V$ of $Y$; replacing $V$ by $t^{-1}V$ shows that $s_1^Y(X)$ is closed under scalars. If $(V_n)$ is a basis of absolutely convex zero neighbourhoods of $Y$, the sets $\overline{V_n}^{\,X}\cap s_1^Y(X)$ form such a basis for $s_1^Y(X)$, and {prf:ref}`lem-cps-frechet-convex-basis` applies.
:::

:::{prf:theorem} Theorem 10.3 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: thm-cps-frechet-solecki-minimality

Let $Y$ be a Fréchet subspace of a separable Fréchet space $X$ and $\alpha<\omega_1$. Then $s_\alpha^Y(X)$ is the smallest $\boldsymbol{\Pi}^0_{1+\alpha+1}$ Fréchet subspace of $X$ containing $Y$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.theorem_characterize_solecki_frechet`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TTheoremCharacterizeSoleckiFrechet.lean#L56-L76).
:::

:::{prf:proof}

By induction on $\alpha$, {prf:ref}`lem-cps-frechet-first-stage` at successors and intersections at limits show that every stage is a Fréchet subspace; minimality is {prf:ref}`thm-cps-solecki-minimality`.
:::

This linear minimality is due to Saint Raymond, in terms of his canonical models.

:::{prf:theorem} Saint Raymond, Théorème 31 and Corollaire 53 of {cite}`SaintRaymond1976`
:label: thm-cps-saint-raymond-least-frechet

Let $A\colon E\to V$ be a continuous linear bijection from a separable Fréchet space $E$ onto a metrisable locally convex space $V$, and let $N_0$ be the completion of $V$. There are separable Fréchet spaces $N_\alpha$, $\alpha<\omega_1$, injective continuous linear maps $r_\alpha\colon E\to N_\alpha$ with dense range, with $r_0=A$, and injective continuous linear maps $v_{\alpha,\beta}\colon N_\beta\to N_\alpha$ for $\alpha\leq\beta$, with $v_{\alpha,\beta}v_{\beta,\gamma}=v_{\alpha,\gamma}$ and $v_{\alpha,\beta}r_\beta=r_\alpha$, such that for every $\alpha$ the range of $v_{0,\alpha}$ is the smallest $\boldsymbol{\Pi}^0_{1+\alpha+1}$ linear subspace of $N_0$ containing $A(E)$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.Literature.saint_raymond_frechet_least_canonical_family`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Literature/SaintRaymondFrechetPublishedInput.lean#L22-L23); Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.Literature.saintRaymondFrechetLeastFamily`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Literature/SaintRaymondFrechetPublishedInput.lean#L17-L18).
:::

:::{prf:proof}

The space $N_0$ is a separable Fréchet space, and $A(E)$ is a dense Fréchet subspace of it. By {prf:ref}`thm-cps-frechet-solecki-minimality`, $N_\alpha=s_\alpha^{A(E)}(N_0)$ is a separable Fréchet space with its intrinsic topology, and it is the smallest $\boldsymbol{\Pi}^0_{1+\alpha+1}$ Fréchet subspace of $N_0$ containing $A(E)$. It is also the smallest linear subspace of this class, because it is the smallest subgroup of this class by {prf:ref}`thm-cps-solecki-minimality`. Let $r_\alpha$ be the map $A$ with values in $N_\alpha$, and $v_{\alpha,\beta}$ the inclusion of $N_\beta$ in $N_\alpha$. They are continuous, and $A(E)$ is dense in every $N_\alpha$.
:::

In particular, for a continuous linear injection $A\colon E\to F$ between separable Fréchet spaces, the range of the canonical model $N_\alpha$ in $F$ is $s_\alpha^{A(E)}(F)$, by {prf:ref}`thm-cps-frechet-solecki-minimality`.

:::{prf:theorem} Theorem 10.4 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: thm-cps-frechet-realisation

Let $\xi\in\mathcal{I}_{\mathbb{Z}}$ and let $X$ be a nontrivial separable Fréchet space. There is a proper Fréchet subspace $Y$ of $X^{\mathbb{N}}$ with $\ell_{\boldsymbol{\Delta}}(X^{\mathbb{N}}/Y)=\xi$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.theorem_complexity_frechetable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TTheoremComplexityFrechetable.lean#L19-L40).
:::

:::{prf:proof}

The closed class is realised by $\{0\}$. Over the base group $(\mathbb{R},+)$ the groups $P_\gamma$, $P_{<\gamma}$, $S_\beta$ and $D_\beta$ of {prf:ref}`def-cps-sequence-groups` are Fréchet subspaces, their topologies being given by seminorms, and the insertion and root-row maps are linear; so {prf:ref}`thm-cps-sequence-group-classes` realises every index in $\mathbb{R}^{\mathbb{N}}$. For $z\neq0$ in $X$, the map $(t_n)\mapsto(t_nz)$ is a linear homeomorphism of $\mathbb{R}^{\mathbb{N}}$ onto a closed subspace of $X^{\mathbb{N}}$.
:::

For Banach subspaces the successor stages remain Banach, while a Banach limit stage forces the tower to stop earlier.

:::{prf:proposition} Proposition 11.1 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: prop-cps-banach-successor-stages

If $X$ is a Banach subspace of a separable Fréchet space $V$, then $s_{\alpha+1}^X(V)$ is a Banach subspace of $V$ for every $\alpha<\omega_1$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.banachable_successors`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/BanachableSuccessors.lean#L22-L46).
:::

:::{prf:proof}

It suffices to treat $\alpha=0$, applying this case inside $s_\alpha^X(V)$, a Fréchet subspace by {prf:ref}`thm-cps-frechet-solecki-minimality`. If $B$ is a bounded zero neighbourhood of $X$, the sets $2^{-n}B$ form a basis at zero, so by {prf:ref}`lem-cps-solecki-first-stage` the sets $2^{-n}C$, where $C=\overline{B}^{\,V}\cap s_1^X(V)$, form a basis at zero of $s_1^X(V)$; thus $C$ is a bounded zero neighbourhood.
:::

In terms of canonical models this is (Théorème 38 of {cite}`SaintRaymond1976`).

:::{prf:proposition} Proposition 11.3 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: prop-cps-banach-limit-stage

Let $X$ be a Fréchet subspace of a separable Fréchet space $V$ and $\alpha$ a positive countable limit. If $s_\alpha^X(V)$ is a Banach space, then the Solecki rank of $X$ is less than $\alpha$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.banachable_limit`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/BanachableLemmas.lean#L60-L85).
:::

:::{prf:proof}

Put $S=s_\alpha^X(V)$ and let $B$ be a bounded zero neighbourhood of $S$. Since $S$ carries the projective topology of the earlier stages, there are $\beta<\alpha$ and a zero neighbourhood $C$ of $s_\beta^X(V)$ with $C\cap S\subseteq B$; the dilates of $C\cap S$ then form a basis at zero of $S$, so $S$ carries the topology of $s_\beta^X(V)$, is closed there by completeness, and, $X$ being dense, $S=s_\beta^X(V)$. Then $s_\beta^X(V)=s_{\beta+1}^X(V)$, and the recursion keeps all later stages equal, so $X=s_\beta^X(V)$.
:::

:::{prf:corollary} Corollary 11.4 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: cor-cps-banach-limit-collapse

If a Banach subspace $X$ of a separable Fréchet space $V$ is $\boldsymbol{\Pi}^0_\lambda$ for a countable limit $\lambda$, then it is $\boldsymbol{\Pi}^0_\beta$ for some $\beta<\lambda$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.cor_banachable_limit_collapse`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TCorBanachableLimitCollapse.lean#L14-L60).
:::

:::{prf:proof}

{prf:ref}`thm-cps-solecki-minimality` gives $X=s_\lambda^X(V)$, a Banach space, so {prf:ref}`prop-cps-banach-limit-stage` gives rank $\beta<\lambda$ and $X\in\boldsymbol{\Pi}^0_{1+\beta+1}(V)$.
:::

(sec-cps-additive-ranges)=
## Operator ranges of every successor additive class

The sequence groups realise only the first alternative of case (2d) of {prf:ref}`thm-cps-classification-by-stages` in the difference form. The additive alternative is realised by ranges of compact operators into $\ell_2$, whose domains are built from James space, with Ostrovskii's weak-star derived sets supplying the transfinite ranks. Throughout, $E$ is a separable Banach space with closed unit ball $B_E$, original spaces are identified with their images in their biduals, and for a linear subspace $L$ of $E^*$

$$
L_{(0)}=L,\qquad L_{(1)}=\bigcup_{m\geq1}\overline{L\cap mB_{E^*}}^{\,w^*},\qquad L_{(\xi)}=\bigcup_{\zeta<\xi}\bigl(L_{(\zeta)}\bigr)_{(1)}\quad(\xi>0).
$$

Thus $L_{(1)}$ is the set of weak-star limits of sequences from $L$. A map between metrisable spaces is *Borel of class at most $\xi$* if inverse images of closed sets are relatively $\boldsymbol{\Pi}^0_{1+\xi}$. The inputs from Saint Raymond's theory are the following.

:::{prf:theorem} Saint Raymond, Théorèmes 31, 36 and 38 of {cite}`SaintRaymond1976`
:label: thm-cps-saint-raymond-canonical-models

Let $A\colon E\to F$ be a continuous linear injection from a separable Banach space into a separable Fréchet space, and put $L=A^*(F^*)$. For every countable $\xi$ there are a separable Fréchet space $N_\xi$ and continuous linear injections $r_\xi\colon E\to N_\xi$ and $v_\xi\colon N_\xi\to F$ with $A=v_\xi r_\xi$, such that $r_\xi(E)$ is dense in $N_\xi$, $r_\xi^*(N_\xi^*)=L_{(\xi)}$, and $v_\xi^{-1}$ is Borel of class at most $\xi$. The space $N_0$ is the closure of $A(E)$, and $N_\xi$ is a Banach space when $\xi$ is a positive successor.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.CanonicalModels.canonicalModel`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/CanonicalModelFamily.lean#L37-L51); Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.Literature.saintRaymondCanonicalFamily`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/CanonicalModelFamily.lean#L24-L27).
:::

:::{prf:proof}

Put $N_\xi=s_\xi^{A(E)}(F)$, a separable Fréchet space by {prf:ref}`thm-cps-frechet-solecki-minimality`, let $r_\xi$ be the map $A$ with values in $N_\xi$ and $v_\xi$ the inclusion of $N_\xi$ in $F$. The range of $r_\xi$ is dense, and $N_0$ is the closure of $A(E)$. A closed subset of $N_\xi$ is relatively $\boldsymbol{\Pi}^0_{1+\xi}$ in the topology of $F$, by {prf:ref}`lem-cps-unrelativize` with $\beta=0$; so $v_\xi^{-1}$ is Borel of class at most $\xi$. The successor spaces are Banach spaces by {prf:ref}`prop-cps-banach-successor-stages`.

It remains to compute $L_\xi=r_\xi^*(N_\xi^*)$, by induction on $\xi$. By the Hahn–Banach theorem, $L_0=A^*(F^*)=L$. If $\xi$ is a limit ordinal, the topology of $N_\xi$ is the projective topology of the earlier spaces, so a continuous linear form on $N_\xi$ is continuous for the topology of some $N_\zeta$ with $\zeta<\xi$; hence $L_\xi=\bigcup_{\zeta<\xi}L_\zeta=L_{(\xi)}$, the sequence $(L_{(\zeta)})_\zeta$ being increasing. Let $\xi=\zeta+1$. By {prf:ref}`lem-cps-solecki-first-stage` the sets $\varepsilon\overline{A(B_E)}^{\,N_\zeta}\cap N_\xi$, $\varepsilon>0$, are a neighbourhood basis of zero in $N_\xi$. So $e^*\in E^*$ belongs to $L_\xi$ if and only if $e^*$ is bounded on $C=\{x\in E:Ax\in\overline{A(B_E)}^{\,N_\zeta}\}$. By the Hahn–Banach theorem in $N_\zeta$, $C$ is the set of the $x\in E$ with $|g(x)|\leq1$ for every $g\in L_\zeta\cap B_{E^*}$. By the bipolar theorem, $|e^*|\leq m$ on $C$ if and only if $e^*\in m\,\overline{L_\zeta\cap B_{E^*}}^{\,w^*}$. Thus $L_\xi=(L_\zeta)_{(1)}=L_{(\xi)}$.
:::

:::{prf:theorem} Saint Raymond, Corollaire 42 of {cite}`SaintRaymond1976`
:label: thm-cps-saint-raymond-scalar

Let $A\colon E\to F$ be as in {prf:ref}`thm-cps-saint-raymond-canonical-models`. For a Borel linear form $f$ on $A(E)$ and a countable $\xi$, the form $f$ is Borel of class at most $\xi$ if and only if it is of linear class $\xi$, that is, it is obtained from restrictions of continuous linear forms on $F$ by $\xi$ steps of passing to pointwise limits of sequences, with unions at limit steps.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.Literature.saintRaymondScalarClassification`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Literature/OperatorScalarPublishedInput.lean#L15-L22).
:::

:::{prf:proof}

The bounded parts of the weak-star dual of $E$ are metrisable, so bounded weak-star closures are sequential, and a weak-star convergent sequence is bounded. Hence $f$ is of linear class $\xi$ if and only if $f\circ A\in L_{(\xi)}$, where $L=A^*(F^*)$. By {prf:ref}`thm-cps-saint-raymond-canonical-models` this means that $f$ is the restriction of a continuous linear form on $N_\xi$; if it is, then $f$ is Borel of class at most $\xi$, because $v_\xi^{-1}$ is.

Conversely, let $f$ be Borel of class at most $\xi$. By {prf:ref}`thm-cps-automatic-continuity` the linear form $f\circ A$ is continuous on $E$, so $U=\{y\in A(E):|f(y)|<1\}$ is open in the intrinsic topology of $A(E)$. There is a set $P\in\boldsymbol{\Sigma}^0_{1+\xi}(F)$ with $P\cap A(E)=U$. By {prf:ref}`lem-cps-stage-vaught-base`, $P^{\Delta U}\cap N_\xi$ is open in $N_\xi$, and it contains zero. If $y\in A(E)$ belongs to it, there is $h\in U$ with $h+y\in P$, and then $|f(y)|\leq|f(h+y)|+|f(h)|<2$. So $f$ is bounded on the trace on $A(E)$ of a zero neighbourhood of $N_\xi$, and it extends to a continuous linear form on $N_\xi$.
:::

:::{prf:lemma}
:label: lem-cps-adjoint-derived-criterion

Let $A\colon E\to F$ be a continuous linear injection from a separable Banach space into a separable Fréchet space, and $\xi$ a countable ordinal. Then $A^{-1}\colon A(E)\to E$ is Borel of class at most $\xi$ if and only if $(A^*F^*)_{(\xi)}=E^*$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.range_adjoint_derived_set_criterion`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/OperatorConsequences.lean#L43-L53).
:::

:::{prf:proof}

If $A^{-1}$ has class at most $\xi$, then for $e^*\in E^*$ the form $e^*\circ A^{-1}$ has class at most $\xi$, hence linear class $\xi$ by {prf:ref}`thm-cps-saint-raymond-scalar`; transported to $E$, linear class $\xi$ is membership in $(A^*F^*)_{(\xi)}$, since bounded weak-star closures in $E^*$ are sequential. Conversely, if $(A^*F^*)_{(\xi)}=E^*$, the map $r_\xi$ of {prf:ref}`thm-cps-saint-raymond-canonical-models` has surjective adjoint and dense range, so it is an isomorphism onto $N_\xi$, and $A^{-1}=r_\xi^{-1}v_\xi^{-1}$ has class at most $\xi$.
:::

:::{prf:theorem} Section 12.1, (12.1) of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: thm-cps-range-inverse-adjoint-criterion

Let $A\colon E\to F$ be a continuous linear injection between separable Fréchet spaces and $\xi$ a countable ordinal. Then

$$
A(E)\in\boldsymbol{\Pi}^0_{1+\xi+1}(F)\quad\Longleftrightarrow\quad A^{-1}\colon A(E)\to E\text{ is Borel of class at most }\xi,
$$

and if $\xi$ is zero or a limit these conditions imply $A(E)\in\boldsymbol{\Pi}^0_{1+\xi}(F)$. If $E$ is a Banach space, they are also equivalent to $(A^*F^*)_{(\xi)}=E^*$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.range_inverse_adjoint_criterion`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TRangeInverseAdjointCriterion.lean#L40-L53).
:::

:::{prf:proof}

The Polish group topology of $A(E)$ is transported from $E$, so $A^{-1}$ has class at most $\xi$ exactly when $A(E)$ has Saint Raymond rank at most $\xi$; by {prf:ref}`thm-cps-saint-raymond-equals-solecki` and {prf:ref}`thm-cps-solecki-minimality` this means $A(E)=s_\xi^{A(E)}(F)$, that is, $A(E)\in\boldsymbol{\Pi}^0_{1+\xi+1}(F)$. For $\xi$ zero or a limit, {prf:ref}`prop-cps-farah-solecki-collapse` lowers the class. The adjoint form is {prf:ref}`lem-cps-adjoint-derived-criterion`.
:::

For an infinite-dimensional Banach domain the adjoint criterion is Saint Raymond's theorem in the form (Theorem 1.1 of {cite}`BDP2000`); see also (Corollaire 45 and Théorème 54 of {cite}`SaintRaymond1976`).

:::{prf:lemma} Remark 1.6(4) of {cite}`BDP2000`
:label: lem-cps-closed-sum

Let $A\colon E\to F$ be a continuous linear injection from a separable Banach space into a separable Fréchet space whose inverse is Borel of class at most $1$. Then $E+\ker A^{**}$ is norm closed in $E^{**}$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.inverse_class_one_closed_sum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/OperatorConsequences.lean#L56-L78).
:::

:::{prf:proof}

Put $M=A^*(F^*)$ and $K=\ker A^{**}=M^\perp$. {prf:ref}`thm-cps-range-inverse-adjoint-criterion` gives $M_{(1)}=E^*$, so by Baire category one of the absolutely convex weak-star compact sets $\overline{M\cap mB_{E^*}}^{\,w^*}$ contains a norm ball of $E^*$. Taking polars, $c\|x\|\leq\sup_{f\in M\cap B_{E^*}}|f(x)|\leq\inf_{k\in K}\|x+k\|$ for some $c>0$, so $E\to E^{**}/K$ is an isomorphic embedding, and its closed image pulls back to $E+K$.
:::

The successor canonical models are completions for norms defined by total subspaces of the dual, which controls their biduals.

:::{prf:lemma} Lemma 12.3 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-quotient-completion

Let $M\subseteq E^*$ be a total linear subspace, $p_M(x)=\sup\{|f(x)|:f\in M,\ \|f\|\leq1\}$ and $K=M^\perp\subseteq E^{**}$. Let $E_M$ be the completion of $(E,p_M)$, with dense injection $j_M\colon E\to E_M$, and $q\colon E^{**}\to E^{**}/K$ the quotient map. Then $E_M$ is isometric to $\overline{q(E)}$, compatibly with $j_M$ and $q$, and $j_M^*(E_M^*)=M_{(1)}$. If $E^{****}$ is separable, so is $E_M^{**}$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.add_lem_quotient`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/OperatorLemmas.lean#L238-L291).
:::

:::{prf:proof}

Restriction to the norm closure of $M$ is a quotient map $E^{**}\to(\overline{M})^*$ with kernel $K$, so $p_M(x)=\|x+K\|$. The bipolar theorem gives $j_M^*(B_{E_M^*})=\overline{M\cap B_{E^*}}^{\,w^*}$, and dilates give $M_{(1)}$. Finally $E_M^{**}$ embeds isometrically in $(E^{**}/K)^{**}$, a quotient of $E^{****}$.
:::

:::{prf:lemma} Lemma 12.4 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-adjoint-uniqueness

Let $j_i\colon E\to F_i$, $i=1,2$, be continuous linear injections with dense range into Banach spaces such that $j_1^*(F_1^*)=j_2^*(F_2^*)$. Then $\|j_1x\|$ and $\|j_2x\|$ are equivalent norms on $E$, and there is an isomorphism $F_2\to F_1$ carrying $j_2$ to $j_1$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.add_lem_uniqueness`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/OperatorLemmas.lean#L111-L124).
:::

:::{prf:proof}

The bijection $(j_2^*)^{-1}j_1^*\colon F_1^*\to F_2^*$ has closed graph, so it and its inverse are bounded; taking suprema over dual unit balls gives the equivalence of norms, and equivalent norms have isomorphic completions.
:::

:::{prf:corollary} Corollary 12.5 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: cor-cps-successor-bidual

If $E^{****}$ is separable, then every canonical model $N_\xi$, $\xi$ a positive successor, of a continuous linear injection with domain $E$ is a Banach space with separable bidual.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.Cor125SuccessorBidual.add_cor_successor_bidual`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TAddCorSuccessorBidual.lean#L455-L465).
:::

:::{prf:proof}

Write $\xi=\zeta+1$ and $M=L_{(\zeta)}$, a total subspace containing $L=A^*(F^*)$. {prf:ref}`thm-cps-saint-raymond-canonical-models` gives $r_\xi^*(N_\xi^*)=M_{(1)}=j_M^*(E_M^*)$, so {prf:ref}`lem-cps-adjoint-uniqueness` identifies $N_\xi$ with $E_M$, and {prf:ref}`lem-cps-quotient-completion` applies.
:::

:::{prf:lemma} Lemma 12.6 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-gdelta-bounded-images

Let $E$ be a Banach space with separable bidual, $F$ a Fréchet space and $R\colon E\to F$ a continuous linear injection such that $E+\ker R^{**}$ is norm closed in $E^{**}$. Then $R(C)\in\boldsymbol{\Pi}^0_2(F)$ for every norm-closed bounded subset $C$ of $E$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.add_lem_gdelta`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TAddLemGdelta.lean#L25-L84).
:::

:::{prf:proof}

Put $K=\ker R^{**}$. The projection of $E\oplus K$ onto $E$ is bounded, so $A=C+K$ is norm closed in $E^{**}$. With $C\subseteq D=rB_{E^{**}}$, the set $E^{**}\setminus A$ is a countable union of closed balls, whose traces on $D$ are weak-star compact, and since $A$ is saturated for the fibres of $R^{**}$,

$$
R(C)=R^{**}(D)\setminus R^{**}(D\setminus A).
$$

Pulling back along $F\to(F^{**},w^*)$ writes $R(C)$ as a closed set minus a $\boldsymbol{\Sigma}^0_2$ set.
:::

In this proof the set $A=C+K$ cannot be replaced by $E+K$.

:::{prf:example} Remark 12.11(2) of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: ex-cps-bidual-ball

Let $R\colon E\to F$ be an injective operator between Banach spaces, let $C$ and $D$ be the closed unit balls of $E$ and of $E^{**}$, and let $K=\ker R^{**}$. Then $R^{**}(D\setminus(E+K))\subseteq R^{**}(D)\setminus R(C)$. The inclusion can be strict: there is a compact injective operator $R\colon J\to\ell_2$ on James space for which $J+K$ is closed and the two sets are different.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.BidualImages.unitBall_image_sdiff_of_full_saturation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/BidualBallIdentityCorrection.lean#L67-L96); Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.BidualImages.exists_james_compact_strict_bidual_ball`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/BidualBallWitness.lean#L68-L89).
:::

:::{prf:proof}

If $y\in D\setminus(E+K)$ and $R^{**}y=Rx$ with $x\in E$, then $y-x\in K$, a contradiction; this gives the inclusion. For the example choose $z\in J^{**}\setminus J$ with $\|z\|\leq1$, which exists by {prf:ref}`thm-cps-james-space`, and $x\in J$ with $\|x\|>1$, and put $k=z-x$. Then $k\notin J$. Since $J^*$ is separable, there is a dense sequence $(f_n)$ in the unit ball of $\{f\in J^*:k(f)=0\}$; let $Rv=(2^{-n}f_n(v))_n$. This operator is compact, and $\ker R^{**}$ is the line $K$ spanned by $k$. So $R$ is injective, and $J+K$ is closed. The point $Rx=R^{**}z$ belongs to $R^{**}(D)$. It is not in $R(C)$, because $R$ is injective and $\|x\|>1$, and every $y$ with $R^{**}y=Rx$ belongs to $x+K\subseteq J+K$.
:::

:::{prf:lemma} Lemma 12.7 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-bounded-images

Let $E$ be a Banach space with separable bidual, $F$ a separable Fréchet space and $S\colon E\to F$ a continuous linear injection with $S(E)\in\boldsymbol{\Pi}^0_{1+\theta+1}(F)$, where $1\leq\theta<\omega_1$. Then $S(C)\in\boldsymbol{\Pi}^0_{1+\theta}(F)$ for every norm-closed bounded set $C\subseteq E$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.add_lem_bounded_images`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/OperatorConsequences.lean#L81-L88).
:::

:::{prf:proof}

For a limit $\theta$, {prf:ref}`thm-cps-range-inverse-adjoint-criterion` gives $S(E)\in\boldsymbol{\Pi}^0_{1+\theta}(F)$ and $S^{-1}$ of class at most $\theta$. For $\theta=\delta+1$, factor $S=v_\delta r_\delta$; then $(r_\delta^*N_\delta^*)_{(1)}=L_{(\theta)}=E^*$, so $r_\delta^{-1}$ has class at most $1$, and {prf:ref}`lem-cps-closed-sum` and {prf:ref}`lem-cps-gdelta-bounded-images` give $r_\delta(C)\in\boldsymbol{\Pi}^0_2(N_\delta)$. As $v_\delta^{-1}$ has class at most $\delta$ and $v_\delta(N_\delta)\in\boldsymbol{\Pi}^0_{1+\delta+1}(F)$, one gets $S(C)\in\boldsymbol{\Pi}^0_{1+\delta+1}(F)$.
:::

:::{prf:proposition} Proposition 12.8 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: prop-cps-additive-extension

Let $\eta\geq1$ be countable, $E$ a Banach space with separable fourth dual, $Y$ a separable Banach space and $T\colon E\to Y$ an injective compact operator with $T(E)\in\boldsymbol{\Pi}^0_{1+\eta+2}(Y)\setminus\boldsymbol{\Pi}^0_{1+\eta+1}(Y)$. There are a Banach space $\widetilde{E}$ with separable bidual, an isomorphic embedding $i\colon E\to\widetilde{E}$ with closed range, and an injective compact operator $\widetilde{T}\colon\widetilde{E}\to Y$ with $\widetilde{T}i=T$ and

$$
\widetilde{T}(\widetilde{E})\in\boldsymbol{\Sigma}^0_{1+\eta+1}(Y)\setminus\boldsymbol{\Pi}^0_{1+\eta+1}(Y).
$$

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.add_prop_extension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TAddPropExtension.lean#L31-L49).
:::

:::{prf:proof}

Factor $T=v_\eta r$ with $r=r_\eta\colon E\to N_\eta$. {prf:ref}`thm-cps-range-inverse-adjoint-criterion` gives $(r^*N_\eta^*)_{(1)}=(T^*Y^*)_{(\eta+1)}=E^*$, so $E+K$ is closed, $K=\ker r^{**}$, by {prf:ref}`lem-cps-closed-sum`. Put $Z=(r^{**})^{-1}(N_\eta)$, $\widetilde{E}=Z/K$ and $\widetilde{T}(w+K)=T^{**}w$; compactness of $T$ makes $T^{**}$ take values in $Y$ and $\widetilde{T}$ compact, $\widetilde{T}=v_\eta\widetilde{r}$ with $\widetilde{r}(w+K)=r^{**}w$ is injective, $i(x)=x+K$ has closed range, and $\widetilde{E}^{**}$ is a quotient of a subspace of $E^{****}$. With $F_m=r^{**}(mB_{E^{**}})\cap N_\eta$, closed and bounded in $N_\eta$, one has $\widetilde{T}(\widetilde{E})=\bigcup_mv_\eta(F_m)$, and each $v_\eta(F_m)$ is $\boldsymbol{\Pi}^0_{1+\eta}$: for limit $\eta$ by {prf:ref}`thm-cps-range-inverse-adjoint-criterion`, for successor $\eta$ by {prf:ref}`cor-cps-successor-bidual` and {prf:ref}`lem-cps-bounded-images`. If $\widetilde{T}(\widetilde{E})$ were $\boldsymbol{\Pi}^0_{1+\eta+1}$, its inverse would have class at most $\eta$, and the image $T(E)$ of the closed set $i(E)$ would be $\boldsymbol{\Pi}^0_{1+\eta+1}$.
:::

The domains of the seed operators are $\ell_2$-sums of James space.

:::{prf:definition}
:label: def-cps-james-direct-sum

*James space* $J$ is the space of real sequences $(x_k)_{k\geq1}$ tending to $0$ for which

$$
\|x\|=\sup\Bigl(\sum_{i=1}^{n-1}(x_{p_i}-x_{p_{i+1}})^2+(x_{p_n}-x_{p_1})^2\Bigr)^{1/2}<\infty,
$$

the supremum being over $n\geq2$ and $p_1<\dots<p_n$ {cite}`James1951`. Put $E_J=\bigl(\bigoplus_{n\geq1}J\bigr)_{\ell_2}$.

Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.jamesDirectSum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/OperatorRanges.lean#L304-L317).
:::

:::{prf:theorem} James, pp. 174–177 of {cite}`James1951`
:label: thm-cps-james-space

The unit vectors form a basis of $J$; the canonical image of $J$ in $J^{**}$ is a maximal proper subspace; and $J$ is isometric to $J^{**}$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.Literature.jamesCanonicalBasis`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/JamesPublishedInputs.lean#L28-L34); Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.Literature.jamesAbstractBidualIsometry`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/JamesPublishedInputs.lean#L38-L40); Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.Literature.jamesCanonicalImageMaximal`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/JamesPublishedInputs.lean#L44-L46).
:::

:::{prf:proof}

For a real sequence $z=(z_k)_{k\geq1}$ let $\|z\|\in[0,\infty]$ be the supremum in {prf:ref}`def-cps-james-direct-sum`. The sums there are *cyclic*: they do not change if a constant is added to all the terms, if the finite list $z_{p_1},\dots,z_{p_n}$ is rotated, or if a term is repeated. If $\|z\|<\infty$, then $z$ converges, since otherwise there would be arbitrarily many successive pairs of indices $p<q$ with $|z_p-z_q|$ bounded below.

*Basis.* Let $Q_n$ be the operator that replaces the terms after the $n$-th by zero. A list of values of $Q_nx$ ends with zeros, and these can be approximated by one term $x_q$ with $q$ large; so $\|Q_nx\|\leq\|x\|$ for $x\in J$. Moreover $\|x-Q_nx\|\to0$, since otherwise there would be infinitely many successive blocks of indices whose sums of squares are bounded below. Hence the unit vectors $e_k$ form a basis of $J$.

*The dual.* The basis is shrinking, that is, $\|f-f\circ Q_n\|\to0$ for every $f\in J^*$. Otherwise there are $\varepsilon>0$ and vectors $x_1,x_2,\dots$ in $J$ of norm at most $1$ with finite and successive supports and $f(x_i)\geq\varepsilon$. The norms of $\sum_{i\leq n}x_i$ are at most $C\sqrt n$ with a constant $C$, while $f(\sum_{i\leq n}x_i)\geq\varepsilon n$, which is impossible for large $n$. So the coordinate functionals $e_k^*$ span a dense subspace of $J^*$, and $\Phi\in J^{**}$ is determined by the sequence $z_k=\Phi(e_k^*)$. For every $n$, $\sum_{k\leq n}z_ke_k=Q_n^{**}\Phi$ has norm at most $\|\Phi\|$, so $z$ converges to a limit $\ell$. Conversely, if the norms of the vectors $\sum_{k\leq n}z_ke_k$ are bounded, they have a weak-star cluster point $\Phi$ in $J^{**}$, with $\Phi(e_k^*)=z_k$, and $\|\Phi\|=\sup_n\|\sum_{k\leq n}z_ke_k\|$.

*The bidual.* The element $\Phi$ lies in the image of $J$ if and only if $\ell=0$, and the constant sequence $1$ comes from an element of $J^{**}$, since $\|\sum_{k\leq n}e_k\|=\sqrt2$ for every $n$. So the image of $J$ is the kernel of the nonzero linear form $\Phi\mapsto\ell$, a maximal proper subspace. Finally let $U\Phi=(-\ell,z_1-\ell,z_2-\ell,\dots)$, a sequence tending to zero. The cyclic sums over the sequences $\sum_{k\leq n}z_ke_k$ are those over finite lists of terms of $z$ to which one zero may be added; adding the constant $-\ell$ turns this zero into $-\ell$, and by rotation it may stand at the beginning. So $\|U\Phi\|=\|\Phi\|$, and $U$ maps $J^{**}$ onto $J$: a sequence $x\in J$ is $U\Phi$ for the $\Phi$ with $z_k=x_{k+1}-x_1$.
:::

Thus $J$ is quasi-reflexive of order one with separable dual, the property of James's original space used by Lupini (p. 523 of {cite}`James1950`). The ranks come from Ostrovskii's theorem; a Banach space $E$ is *quasi-reflexive* if $E^{**}/E$ is finite-dimensional.

:::{prf:theorem} Ostrovskii, p. 293 of {cite}`Ostrovskii2023`
:label: thm-cps-ostrovskii-2023

Let $E$ be a separable Banach space that is not quasi-reflexive. For every countable ordinal $\eta$ there is a linear subspace $\Gamma\subseteq E^*$ such that $\Gamma_{(\eta)}\neq E^*$ and $\Gamma_{(\eta+1)}=E^*$, the derived sets being defined as in (p. 291 of {cite}`Ostrovskii2023`).

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.Literature.ostrovskii_published_restatement`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Literature/OstrovskiiPublishedInput.lean#L124-L131); Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.Literature.ostrovskiiPublishedAdjacentStages`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Literature/OstrovskiiPublishedInput.lean#L93-L120).
:::

:::{prf:proof}

*Step 1: rows of vectors.* By an argument of Davis and Johnson {cite}`DavisJohnson1973` there is a closed subspace $Z$ of $E$ with a basis arranged in countably many rows $(x_{u,k})_{k\geq0}$, one for each finite sequence $u$ of natural numbers, such that the partial sums $\sum_{k<N}x_{u,k}$ are bounded uniformly in $u$ and $N$. To see this, one chooses by recursion $F_N\in E^{**}$ with $\|F_N\|\leq1$, linearly independent modulo $E$, finite sets $A_0\subseteq A_1\subseteq\dots$ in $E^*$, and vectors $\sigma_{N,j}\in E$ for $j\leq N$, such that: $F_N$ vanishes on $A_N$; for the functionals in the span of the $F_m$ and $\sigma_{m,j}$ with $m<N$, the norm is at most twice the supremum over the normalised elements of $A_N$; and

$$
f(\sigma_{N,j})=F_j(f)\quad(f\in A_N),\qquad \Bigl\|\sum_{j\leq N}c_j(\sigma_{N,j}-F_j)\Bigr\|\leq10\,\Bigl\|\sum_{j\leq N}c_jF_j-x\Bigr\|\quad(c_j\in\mathbb{R},\ x\in E).
$$

The space $E^{**}/E$ is infinite-dimensional, so $F_N$ exists, and the vectors $\sigma_{N,j}$ exist by Helly's theorem. The $j$-th row consists of $\sigma_{j,j}$ and the differences $\sigma_{N+1,j}-\sigma_{N,j}$, $N\geq j$, so its partial sums are the vectors $\sigma_{N,j}$, of norm at most $11$. For a finite linear combination $z$ of the vectors of all the rows let $z_N$ be the part with the vectors in which only $\sigma_{m,j}$ with $m\leq N$ occur. On $A_{N+1}$ the vector $z$ agrees with $w=z_N-\sum_{j\leq N}c_j(\sigma_{N,j}-F_j)$, where $c_j$ is the coefficient in $z$ of $\sigma_{N+1,j}-\sigma_{N,j}$. Hence $\|w\|\leq2\|z\|$, and by the second condition $\|z_N\|\leq11\|w\|\leq22\|z\|$. So the projections $z\mapsto z_N$ are uniformly bounded, and the vectors of the rows form a basis of their closed span $Z$ in the order of these blocks.

*Step 2: restriction.* Let $\pi\colon E^*\to Z^*$ be the restriction map. It maps the ball $mB_{E^*}$ onto $mB_{Z^*}$ and is continuous for the weak-star topologies, so $\pi^{-1}(L)_{(\xi)}=\pi^{-1}(L_{(\xi)})$ for every subspace $L$ of $Z^*$ and every $\xi$. It therefore suffices to find a subspace of $Z^*$ with the required properties.

*Step 3: the subspace.* Attach to every finite sequence $u$ a type, which is a countable ordinal or the symbol $\ast$, as follows. The empty sequence $\varnothing$ has type $\eta$. The successors $un$, $n\in\omega$, of a sequence of type $\ast$ have type $\ast$. Put $a(u)=0$ if $u$ has type $\ast$ and $a(u)=b+1$ if $u$ has type $b$; the types of the successors of a sequence $u$ of type $b$ are chosen with $a(un)\leq b$ and so that, for every $c<b$, $a(un)>c$ for all but finitely many $n$. Let $x_{u,k}^*\in Z^*$ be the coordinate functionals. Let $\Gamma$ be the span of the functionals $x_{u,k}^*$ with $u$ of type $\ast$ and of the functionals

$$
x_{u,0}^*+x_{u,n+1}^*-2^nx_{un,0}^*,\qquad u\text{ of type different from }\ast,\ n\in\omega.
$$

*Step 4: $\Gamma_{(\eta+1)}=Z^*$.* One has $x_{u,0}^*\in\Gamma_{(a(u))}$ for every $u$, by induction on $a(u)$: if $u$ has type $b$, then $x_{u,0}^*+x_{u,n+1}^*\in\Gamma_{(b)}$ for every $n$, and these functionals converge to $x_{u,0}^*$ in the weak-star topology, since the coordinates $x_{u,k}^*$ of a row are bounded and converge to zero at every vector. As $a(u)\leq\eta$ for $u\neq\varnothing$, the space $\Gamma_{(\eta)}$ contains all the coordinates of the rows other than that of $\varnothing$, and the functionals $x_{\varnothing,0}^*+x_{\varnothing,n+1}^*$. Let $h\in Z^*$, and let $h_N$ be the composition of $h$ with the projection onto the $N$-th block. There is a bounded sequence of scalars $\kappa_N$ such that $h_N+\kappa_Nx_{\varnothing,m+1}^*$ is a combination of those just listed for every $m$, namely $\kappa_N=h(x_{\varnothing,0})-\sum_{1\leq k\leq K}h(x_{\varnothing,k})$ if the $N$-th block contains the vectors $x_{\varnothing,k}$ with $k\leq K$. Letting $m$ grow with $N$ one gets a bounded sequence in $\Gamma_{(\eta)}$ that converges to $h$ in the weak-star topology.

*Step 5: $\Gamma_{(\eta)}\neq Z^*$.* For $h\in Z^*$ and a sequence $u$ consider the relation

$$
\sum_{m\geq0}h(x_{u,m+1})=h(x_{u,0})+\ell_u(h),\qquad \ell_\varnothing(h)=0,\quad \ell_{vn}(h)=2^nh(x_{v,n+1}).
$$

By induction on $\xi$, every $h\in\Gamma_{(\xi)}$ satisfies it at every $u$ with $a(u)>\xi$. For $\xi=0$ this is checked on the generators of $\Gamma$. Let $\xi>0$, let $h$ be a weak-star limit of functionals in $\Gamma_{(\zeta)}$ of norm at most $M$, with $\zeta<\xi$, and let $a(u)>\xi$. Then $a(un)>\zeta$ for all but finitely many $n$, and the relation at $un$ gives $2^n|h'(x_{u,n+1})|\leq3CM$ for the functionals $h'$ of the sequence, where $C$ bounds the partial sums of the rows. So the series for $u$ converges uniformly on the functionals $h'$, and the relation passes to the limit $h$. For $\xi=\eta$ and $u=\varnothing$ the relation excludes the functional $x_{\varnothing,0}^*$ from $\Gamma_{(\eta)}$.
:::

:::{prf:theorem} Ostrovskii, {cite}`Ostrovskii1987`
:label: thm-cps-ostrovskii-derived-order

Let $E$ be a separable Banach space that is not quasi-reflexive. For every countable ordinal $\eta$ there is a linear subspace $\Gamma\subseteq E^*$ with $\Gamma_{(\eta)}\neq\Gamma_{(\eta+1)}=E^*$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.OstrovskiiDerivedOrder`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TOstrovskiiDerivedOrder.lean#L14-L20).
:::

:::{prf:proof}

In {cite}`Ostrovskii2023` the derived set at a successor $\zeta+1$ is $(L_{(\zeta)})_{(1)}$, and at a limit it is the union of the earlier ones. The sets $L_{(\zeta)}$ increase with $\zeta$, so this recursion and the one used here define the same sets, and {prf:ref}`thm-cps-ostrovskii-2023` applies.
:::

This is the unnumbered theorem of {cite}`Ostrovskii1987`; the formalisation obtains it from {prf:ref}`thm-cps-ostrovskii-2023`, whose derived sets agree with those above.

:::{prf:lemma} Lemma 12.9 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-james-seed

For every countable $\eta\geq1$ there is an injective nuclear operator $T\colon E_J\to\ell_2$ with $T(E_J)\in\boldsymbol{\Pi}^0_{1+\eta+2}(\ell_2)\setminus\boldsymbol{\Pi}^0_{1+\eta+1}(\ell_2)$. The fourth dual of $E_J$ is separable.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.add_lem_seed`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TAddLemSeed.lean#L21-L29).
:::

:::{prf:proof}

By {prf:ref}`thm-cps-james-space`, $J$ and its duals up to the fourth are separable, hence so are those of $E_J$, and $E_J^{**}/E_J$ is infinite-dimensional. {prf:ref}`thm-cps-ostrovskii-derived-order` gives $\Gamma\subseteq E_J^*$ with $\Gamma_{(\eta)}\neq\Gamma_{(\eta+1)}=E_J^*$; let $M$ be its norm closure, $(f_k)$ norm dense in $B_M$, and $Tx=(2^{-k}f_k(x))_k$. Then $T$ is injective and nuclear, and $L=T^*(\ell_2)$ is a norm-dense subspace of $M$. Since $A_{(1)}=(\overline{A})_{(1)}$ for every subspace $A$, one gets $L_{(\xi)}=\Gamma_{(\xi)}$ for $\xi\geq1$, and {prf:ref}`thm-cps-range-inverse-adjoint-criterion`, at $\eta$ and $\eta+1$, gives the bounds.
:::

:::{prf:theorem} Theorem 12.1 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: thm-cps-additive-ranges

Let $\lambda$ be zero or a countable limit, $1\leq n<\omega$, $\alpha=\lambda+n$ and $\beta=1+\alpha$. There are a Banach space $X_\beta$ with separable bidual and a compact injective operator $T_\beta\colon X_\beta\to\ell_2$ such that $H=T_\beta(X_\beta)$ belongs to $\boldsymbol{\Sigma}^0_\beta(\ell_2)\setminus\boldsymbol{\Pi}^0_\beta(\ell_2)$; equivalently $\ell_{\boldsymbol{\Delta}}(\ell_2/H)$ is $\lambda+\tfrac12$ if $n=1$ and $\lambda+n-1+\tfrac12-\varepsilon$ if $n\geq2$. The Solecki rank of $H$ is $\alpha$, and $H\in\boldsymbol{\Sigma}^0_2(s_{\lambda+n-1}^H(\ell_2))$; for $n\geq2$ this realises the additive alternative of case (2d) of {prf:ref}`thm-cps-classification-by-stages`.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.thm_additive_ranges`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TThmAdditiveRanges.lean#L23-L38).
:::

:::{prf:proof}

Put $\eta=\lambda+n-1$. For $\beta=2$, the diagonal operator $x\mapsto(2^{-k}x_k)$ on $\ell_2$ has a dense proper range which is $\boldsymbol{\Sigma}^0_2$, images of closed balls being compact, and not $\boldsymbol{\Pi}^0_2$, a $\boldsymbol{\Pi}^0_2$ subgroup being closed. Otherwise $\eta\geq1$, and {prf:ref}`lem-cps-james-seed` and {prf:ref}`prop-cps-additive-extension` give a range in $\boldsymbol{\Sigma}^0_{1+\eta+1}\setminus\boldsymbol{\Pi}^0_{1+\eta+1}$. By {prf:ref}`thm-cps-solecki-minimality`, $H\in\boldsymbol{\Pi}^0_{\beta+1}$ forces $s_\alpha^H(\ell_2)=H$, while a rank $\rho<\alpha$ would give $H\in\boldsymbol{\Pi}^0_\beta(\ell_2)$. {prf:ref}`cor-cps-relativize-subgroups` at stage $\eta$ gives $H\in\boldsymbol{\Sigma}^0_2(s_\eta^H(\ell_2))$.
:::

:::{prf:corollary} Corollary 12.10 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: cor-cps-sigma3-banach-subspace

There is a Banach subspace $H$ of $\ell_2$ with $H\in\boldsymbol{\Sigma}^0_3(\ell_2)\setminus\boldsymbol{\Pi}^0_3(\ell_2)$. It has Solecki rank $2$, belongs to $\boldsymbol{\Sigma}^0_2(s_1^H(\ell_2))$, and is not the intersection of a $\boldsymbol{\Sigma}^0_2$ set and a $\boldsymbol{\Pi}^0_2$ set.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.cor_additive_counterexample`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TCorAdditiveCounterexample.lean#L23-L47).
:::

:::{prf:proof}

Take $\lambda=0$ and $n=2$ in {prf:ref}`thm-cps-additive-ranges`; the intersection of a $\boldsymbol{\Sigma}^0_2$ set and a $\boldsymbol{\Pi}^0_2$ set is $\boldsymbol{\Delta}^0_3$.
:::

The ranges can also be made dense.

:::{prf:corollary}
:label: cor-cps-additive-dense-range

For every countable successor ordinal $\beta\geq2$ there are a Banach space $X$ with separable bidual, an infinite-dimensional separable Hilbert space $Y$ and a compact injective operator $T\colon X\to Y$ with dense range such that $T(X)\in\boldsymbol{\Sigma}^0_\beta(Y)\setminus\boldsymbol{\Pi}^0_\beta(Y)$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.remark_dense_additive_hilbert`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/AdditiveDenseHilbertRemark.lean#L64-L91).
:::

:::{prf:proof}

Let $T_\beta$ be the operator of {prf:ref}`thm-cps-additive-ranges`, and let $Y$ be the closure of its range in $\ell_2$. The range is a $\boldsymbol{\Sigma}^0_\beta$ subset of $Y$. It is not $\boldsymbol{\Pi}^0_\beta$ in $Y$, because it would then be $\boldsymbol{\Pi}^0_\beta$ in $\ell_2$. In particular it is not closed, so $Y$ has infinite dimension.
:::

By {prf:ref}`cor-cps-sigma3-banach-subspace`, the hypothesis $H\in\boldsymbol{\Pi}^0_3(G)$ cannot be dropped from {prf:ref}`prop-cps-pi3-local-criterion`. The construction corrects three steps in the arguments of Banakh, Dobrowolski and Plichko (Theorems 1.10 and 2.6 of {cite}`BDP2000`), as Lupini explains in (Remark 12.11 of {cite}`LupiniPolishSubgroupsArXiv2026`).

(sec-cps-limit-difference)=
## Limit-successor difference classes and the Banach list

The remaining Banach classes are $D(\boldsymbol{\Pi}^0_{\lambda+1})$ for positive countable limits $\lambda$. Lupini obtains them by assembling, in an $\ell_1$-sum, operators whose Solecki ranks are cofinal in $\lambda$, and cutting the range by one hyperplane, which leaves the Solecki subspaces up to stage $\lambda$ unchanged but makes the range a relative difference set that is not relatively $\boldsymbol{\Sigma}^0_2$; this answers a question of Banakh, Dobrowolski and Plichko (Question 2.11 of {cite}`BDP2000`). Here $B_A$ denotes the closed unit ball of a Banach space $A$.

:::{prf:definition} (13.1) of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: def-cps-linear-first-stage

Let $A$ be a separable Banach space continuously and injectively included in a separable Fréchet space $H$. Its *linear first stage* in $H$ is

$$
\bigcap_{\varepsilon>0}\Bigl(A+\overline{\varepsilon B_A}^{\,H}\Bigr).
$$

Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.LimitDifference.linearFirstStage`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/LimitDifferenceSuccessorGaugeClosure.lean#L20-L21).
:::

:::{prf:lemma} Successor gauges, Lemma 13.2 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-successor-gauges

In the setting of {prf:ref}`def-cps-linear-first-stage`, put $C=\overline{B_A}^{\,H}$, $V=\bigcup_{m\geq1}mC$ and let $p$ be the gauge of $C$. Then $(V,p)$ is a Banach space continuously included in $H$, and $s_1^A(H)$, with its Polish group topology, is the linear first stage of $A$ in $H$ and equals the $p$-closure of $A$; in particular it is a separable Banach space.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.LimitDifference.lim_lem_gauge`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/LimitDifferenceSuccessorGaugeStage.lean#L104-L132).
:::

:::{prf:proof}

Every continuous seminorm $q$ on $H$ satisfies $q\leq c_qp$ on $V$, so $p$ is a norm, the dilates of the closed absolutely convex set $C$ are its closed balls, and $p$-Cauchy sequences converge in $H$ to points of $V$, in $p$. By {prf:ref}`lem-cps-solecki-first-stage`, $s_1^A(H)$ is the linear first stage, that is, the $p$-closure of $A$, with the topology given by the closures of balls of $A$.
:::

:::{prf:lemma} Closed-ball test, Lemma 13.3 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-closed-ball-test

Let $R\colon N\to H$ be a continuous linear map from a Banach space into a topological vector space. Then $R(N)\in\boldsymbol{\Sigma}^0_2(H)$ if and only if $\overline{R(B_N)}^{\,H}\subseteq R(N)$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.lim_lem_ball`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TLimLemBall.lean#L19-L85).
:::

:::{prf:proof}

If the containment holds, $R(N)=\bigcup_mm\overline{R(B_N)}^{\,H}$. Conversely, if $R(N)=\bigcup_jF_j$ with $F_j$ closed, Baire category in $N$ gives $a$, $r>0$ and $j$ with $R(a+rB_N)\subseteq F_j$; taking closures, translating and scaling gives the containment.
:::

:::{prf:definition} (13.2) and (13.3) of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: def-cps-cofinal-assembly

Let $\lambda$ be a positive countable limit. Choose successor ordinals $\gamma_1<\gamma_2<\dots$ cofinal in $\lambda$ and successors $r_n$ with $\gamma_n<r_n<\lambda$, and compact injective operators $R_n\colon E_n\to Y_n$ of norm at most $1$, with $E_n$ separable Banach, $Y_n$ separable infinite-dimensional Hilbert, $R_n(E_n)$ dense and of Solecki rank $r_n$ in $Y_n$. The *cofinal assembly* is

$$
E=\Bigl(\bigoplus_nE_n\Bigr)_{\ell_1},\qquad G=\Bigl(\bigoplus_nY_n\Bigr)_{\ell_2},\qquad J(x_n)_n=(2^{-n}R_nx_n)_n,
$$

with $A=J(E)$, a dense subspace of $G$ identified with $E$, and $H_\gamma=s_\gamma^A(G)$.

Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.LimitDifference.cofinalAssembly`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/LimitDifferenceCofinalAssembly.lean#L137-L143).
:::

The operator $J$ is compact and injective, being the norm limit of its finite-coordinate truncations; the operators $R_n$ exist by {prf:ref}`thm-cps-additive-ranges`.

:::{prf:lemma} Small vectors, Lemma 13.4 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-small-vectors

There are vectors $v_n\in A$, supported in coordinate $n$, with $\|v_n\|_A=1$ and $v_n\to0$ in every $H_\gamma$, $\gamma\leq\lambda$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly.lim_lem_small`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/LimitDifferenceSmallVectors.lean#L40-L80).
:::

:::{prf:proof}

Each $H_{\gamma_j}$ is a Banach space by {prf:ref}`lem-cps-successor-gauges`, and by {prf:ref}`lem-cps-solecki-subgroups-of-products` the coordinate maps between $H_\gamma$ and the stages of the $n$-th block are continuous. Since $R_nE_n$ is proper and dense in its stage $\gamma_n<r_n$, its Banach norm is not dominated by finitely many continuous seminorms of that stage; so there is a unit vector $v_n$ in the $n$-th block with $\|v_n\|_{H_{\gamma_j}}<2^{-n}$ for $j\leq n$. Cofinality gives convergence in every $H_\gamma$, $\gamma<\lambda$, and the projective topology of $H_\lambda$ gives the last case.
:::

:::{prf:definition} (13.3) of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: def-cps-assembly-hyperplane

With $v_n=J(\iota_nu_n)$ as in {prf:ref}`lem-cps-small-vectors`, $u_n$ a unit vector of $E_n$, choose $f_n\in E_n^*$ with $\|f_n\|=1=f_n(u_n)$ and put $f(x)=\sum_nf_n(x_n)$ on $E$. Let

$$
X_\lambda=\ker f,\qquad N=J(X_\lambda),\qquad T_\lambda=J|_{X_\lambda}.
$$

Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly.assemblyHyperplane`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/LimitDifferenceAssemblyClassification.lean#L34-L38).
:::

:::{prf:lemma} Equality of the towers, Lemma 13.5 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-equal-towers

For every $\gamma\leq\lambda$, $s_\gamma^N(G)=H_\gamma$, with the same Polish topologies.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly.lim_lem_towers`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/LimitDifferenceCofinalHyperplane.lean#L56-L73).
:::

:::{prf:proof}

The corrections $P_n(a)=a-f(a)v_n$ lie in $N$, satisfy $\|P_n(a)\|_A\leq2\|a\|_A$, and converge to $a$ in every $H_\gamma$, $\gamma\leq\lambda$, by {prf:ref}`lem-cps-small-vectors`. So $N$ is dense in $G$. If the stages agree at $\gamma<\lambda$, the closures $C_A$ and $C_N$ of the unit balls in $H_\gamma$ satisfy $C_N\subseteq C_A\subseteq2C_N$, so the gauges of {prf:ref}`lem-cps-successor-gauges` are equivalent; as $\gamma+1<\lambda$, $P_n(a)\to a$ also in $H_{\gamma+1}$, the $p_A$-closure of $A$, so $N$ and $A$ have the same closure there. Limits are projective intersections.
:::

The density argument in the successor gauge is essential: the comparison of balls alone would not identify the next stages (Remark 13.6 of {cite}`LupiniPolishSubgroupsArXiv2026`).

:::{prf:proposition} Proposition 13.7 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: prop-cps-terminal-difference

In $H_\lambda$, $N\in D(\boldsymbol{\Pi}^0_2)(H_\lambda)\setminus\boldsymbol{\Sigma}^0_2(H_\lambda)$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly.lim_prop_terminal`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/LimitDifferenceTerminalProposition.lean#L36-L52).
:::

:::{prf:proof}

The coordinates $x\mapsto x_n\in E_n$ are continuous on $H_\lambda$, as each block stage at $\lambda>r_n$ is $R_nE_n$. Hence $A=\bigcup_m\{x:\sum_n\|x_n\|\leq m\}$ is $\boldsymbol{\Sigma}^0_2$, and with the continuous partial sums $q_k(x)=\sum_{n\leq k}f_n(x_n)$ the set $Q$ of points at which $q_k$ is arbitrarily late arbitrarily close to $0$ is $\boldsymbol{\Pi}^0_2$, and $N=A\cap Q$. On the other hand $v_1-v_n\in2B_N$ converges to $v_1\notin N$ in $H_\lambda$, so $v_1/2\in\overline{B_N}^{\,H_\lambda}\setminus N$, and {prf:ref}`lem-cps-closed-ball-test` applies.
:::

:::{prf:theorem} Theorem 13.1 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: thm-cps-limit-difference

For every positive countable limit $\lambda$ there are a separable Banach space $X_\lambda$ and a compact injective operator $T_\lambda\colon X_\lambda\to\ell_2$ whose range $N$ has Solecki rank $\lambda+1$ and satisfies $N\in D(\boldsymbol{\Pi}^0_2)(s_\lambda^N(\ell_2))\setminus\boldsymbol{\Sigma}^0_2(s_\lambda^N(\ell_2))$. Consequently $\ell_{\boldsymbol{\Delta}}(\ell_2/N)=\lambda+\tfrac12+\varepsilon$, and the complexity class of $N$ is $D(\boldsymbol{\Pi}^0_{\lambda+1})$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.thm_limit_difference`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TThmLimitDifference.lean#L49-L90).
:::

:::{prf:proof}

By {prf:ref}`lem-cps-equal-towers`, $s_\lambda^N(G)=H_\lambda\neq N$, and {prf:ref}`prop-cps-terminal-difference` gives $N\in\boldsymbol{\Pi}^0_3(H_\lambda)$, so $s_{\lambda+1}^N(G)=s_1^N(H_\lambda)=N$ by {prf:ref}`thm-cps-solecki-minimality`, and the rank is $\lambda+1$. {prf:ref}`thm-cps-classification-by-stages`(2b) gives the class; $G$ is identified with $\ell_2$.
:::

The domain $X_\lambda$ contains a closed copy of $\ell_1$, so its dual is not separable. The multiplicative Banach classes come from Saint Raymond's operators. For a locally compact space $K$ let $C_0(K)$ be the space of the continuous real functions on $K$ that vanish at infinity, and $c_0(K)$ the space of all the real functions on the set $K$ that vanish at infinity for the discrete topology, both with the supremum norm.

:::{prf:definition} Saint Raymond's operators, Théorème 21 of {cite}`SaintRaymond1976`
:label: def-cps-saint-raymond-operators

By recursion on the countable ordinal $\alpha$ one defines a countable locally compact space $K_{\alpha+1}$, a point $a_{\alpha+1}$ of it and an operator $u_{\alpha+1}\colon C_0(K_{\alpha+1})\to c_0(K_{\alpha+1})$. The space $K_1=\{1,2,\dots\}\cup\{a_1\}$ is the one-point compactification of the positive integers, and $u_1(x)(n)=x(n)/n$, $u_1(x)(a_1)=0$. For $\alpha\geq1$ let $\beta_1,\beta_2,\dots$ be the constant sequence with value $\beta$ if $\alpha=\beta+1$, and a strictly increasing sequence cofinal in $\alpha$, chosen in advance, if $\alpha$ is a limit. Then $K_{\alpha+1}$ is the disjoint sum of the spaces $K_{\beta_k+1}$, $k\geq1$, and of the one-point compactification $\{1,2,\dots\}\cup\{a_{\alpha+1}\}$ of the positive integers; $u_{\alpha+1}(x)(a_{\alpha+1})=0$ and, for $k\geq1$ and $\theta\in K_{\beta_k+1}$,

$$
u_{\alpha+1}(x)(\theta)=\frac{u_{\beta_k+1}\bigl(x|_{K_{\beta_k+1}}\bigr)(\theta)}k,\qquad u_{\alpha+1}(x)(k)=\frac12\Bigl(\frac{x(k)}{k^2}-\frac{x(a_{\beta_k+1})}k\Bigr).
$$

Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.SaintRaymondRealizations.raymondStage`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TSaintRaymondCompactOperators.lean#L504-L508); Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.SaintRaymondRealizations.firstStage`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TSaintRaymondCompactOperators.lean#L122-L162); Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.SaintRaymondRealizations.nextStage`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TSaintRaymondCompactOperators.lean#L272-L319).
:::

:::{prf:lemma} Lemma 13.8 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-saint-raymond-compact

For every countable ordinal $\alpha$ the operator $u_{\alpha+1}$ is well defined, injective and compact, and its norm is at most one.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.SaintRaymondRealizations.lim_lem_SR_compact`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TSaintRaymondCompactOperators.lean#L560-L569).
:::

:::{prf:proof}

The proof is by induction on $\alpha$. Let $\|x\|\leq1$. If the operators of the earlier stages have norm at most one, then the values of $u_{\alpha+1}(x)$ at the points of the $k$-th summand $K_{\beta_k+1}$ are at most $\frac1k$, and so is its value at $k$, since $\frac12(\frac1{k^2}+\frac1k)\leq\frac1k$. As the functions $u_{\beta_k+1}(x|_{K_{\beta_k+1}})$ belong to $c_0(K_{\beta_k+1})$, the function $u_{\alpha+1}(x)$ belongs to $c_0(K_{\alpha+1})$, and its norm is at most one.

*Injectivity.* If $u_{\alpha+1}(x)=0$, then $x$ vanishes on every $K_{\beta_k+1}$ by the inductive hypothesis, in particular at $a_{\beta_k+1}$; so $x(k)=0$ for every $k$, and $x(a_{\alpha+1})=\lim_kx(k)=0$.

*Compactness.* Let $t_N(x)$ agree with $u_{\alpha+1}(x)$ on the summands and at the integers of index $k\leq N$, and vanish elsewhere. By the estimate above $\|u_{\alpha+1}-t_N\|\leq\frac1{N+1}$. The operator $t_N$ is a finite sum of operators of rank one and of compositions of a restriction, a compact operator of an earlier stage and an isometric inclusion. So $t_N$ is compact, and so is $u_{\alpha+1}$. The case of $u_1$ is the same, without the summands.
:::

:::{prf:lemma} Saint Raymond, Théorèmes 21 and 23, Corollaire 24 of {cite}`SaintRaymond1976`
:label: lem-cps-saint-raymond-realisations

For every countable ordinal $\alpha$ there is a compact injective operator between separable Banach spaces whose range has complexity class $\boldsymbol{\Pi}^0_{1+\alpha+2}$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.saintRaymond_multiplicative_realizations`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/SaintRaymondPublishedRealizationInput.lean#L31-L52).
:::

:::{prf:proof}

Saint Raymond shows that the range of $u_{\alpha+1}$, a compact operator by {prf:ref}`lem-cps-saint-raymond-compact`, has the stated class (Théorème 23 and Corollaire 24 of {cite}`SaintRaymond1976`); see also (Theorem 2.8 of {cite}`BDP2000`). The following proof, which is the one formalised, uses other operators. By {prf:ref}`thm-cps-additive-ranges` there is a compact injective operator $T\colon E\to Y$ between separable Banach spaces with $T(E)\in\boldsymbol{\Sigma}^0_{1+\alpha+1}(Y)\setminus\boldsymbol{\Pi}^0_{1+\alpha+1}(Y)$. On the spaces of null sequences in $E$ and in $Y$ let

$$
S\colon c_0(E)\to c_0(Y),\qquad S(x_n)_n=(2^{-n}Tx_n)_n .
$$

It is injective, and compact as the norm limit of its restrictions to finitely many coordinates. Put $M=s_\alpha^{T(E)}(Y)$ and $N=s_\alpha^{S(c_0(E))}(c_0(Y))$. The coordinate maps $\pi_n\colon N\to M$, $y\mapsto2^ny_n$, and the insertions $\sigma_n\colon M\to N$ of the $n$-th coordinate are continuous.

*Upper bound.* Since $T(E)\in\boldsymbol{\Pi}^0_{1+\alpha+2}(Y)$, {prf:ref}`thm-cps-solecki-minimality` gives $s_1^{T(E)}(M)=T(E)$. So by {prf:ref}`lem-cps-solecki-first-stage` there is $\delta>0$ such that $\|e\|\leq1$ whenever $Te$ lies in the closure in $M$ of $T(\delta B_E)$. Let $y\in s_1^{S(c_0(E))}(N)$. For every $t>0$ there is $x\in c_0(E)$ such that $y-Sx$ lies in the closure in $N$ of $S(tB_{c_0(E)})$. Applying $\pi_n$ one sees first that $\pi_n(y)\in s_1^{T(E)}(M)$, say $\pi_n(y)=Te_n$, and then that $\|e_n-x_n\|\leq t/\delta$ for every $n$. So $e_n\to0$ and $y=S(e_n)_n$. Hence $s_{\alpha+1}^{S(c_0(E))}(c_0(Y))=S(c_0(E))$, a $\boldsymbol{\Pi}^0_{1+\alpha+2}$ set by {prf:ref}`thm-cps-solecki-minimality`.

*Lower bound.* By {prf:ref}`cor-cps-relativize-subgroups`, $T(E)\in\boldsymbol{\Sigma}^0_2(M)$, and $T(E)\neq M$ since $M\in\boldsymbol{\Pi}^0_{1+\alpha+1}(Y)$. By the Baire category theorem in $E$, the closure in $M$ of $T(B_E)$ is contained in $T(E)$. Moreover, for every $r>0$ every neighbourhood of zero in $M$ contains $Te$ for some $e\in E$ with $\|e\|\leq r$ and $Te\notin\overline{T(\tfrac r4B_E)}^{\,M}$. Otherwise there is a balanced open neighbourhood $W$ of zero with $W\cap T(rB_E)\subseteq\overline{T(\tfrac r4B_E)}^{\,M}$; by doubling, $W\cap T(2^krB_E)\subseteq\overline{T(\tfrac r4B_E)}^{\,M}$ for every $k$, and since $T(E)$ is dense, $W\subseteq\overline{T(\tfrac r4B_E)}^{\,M}\subseteq T(E)$, which gives $T(E)=M$. By {prf:ref}`cor-cps-relativize-subgroups` again, it suffices to show that $S(c_0(E))\notin\boldsymbol{\Sigma}^0_3(N)$. Otherwise, by the Baire category theorem in $c_0(E)$, there are a sequence of open sets $O_1,O_2,\dots$ in $N$ and a ball $B$ of radius $2r$ in $c_0(E)$ such that $\bigcap_kO_k\subseteq S(c_0(E))$ and each $S^{-1}(O_k)$ is dense in $B$. One chooses vectors $x^{(0)},x^{(1)},\dots$ in $B$ by recursion: having $x^{(k)}$, one adds a vector $e$ as above in a coordinate $n_k$ far out, so small in $M$ that $Sx^{(k)}$ hardly changes in $N$, and then a vector of very small norm to reach $S^{-1}(O_{k+1})$. The sequence $Sx^{(k)}$ converges in $N$ to a point $y\in\bigcap_kO_k$, and $\pi_{n_k}(y)\notin\overline{T(\tfrac r8B_E)}^{\,M}$ for every $k$. If $y=Sx$ with $x\in c_0(E)$, then $\pi_{n_k}(y)=Tx_{n_k}$ and $\|x_{n_k}\|\to0$, a contradiction.
:::

:::{prf:corollary} Corollary 13.9 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: cor-cps-banach-realisations

For every $\xi\in\mathcal{I}_{\mathrm{B}}$ there are separable Banach spaces $X$ and $Y$ and a compact injective operator $T\colon X\to Y$ with proper range and $\ell_{\boldsymbol{\Delta}}(Y/T(X))=\xi$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.cor_banach_realizations`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TCorBanachRealizations.lean#L15-L18).
:::

:::{prf:proof}

A one-dimensional subspace of $\ell_2$ is closed; {prf:ref}`thm-cps-additive-ranges` gives the additive classes and {prf:ref}`lem-cps-saint-raymond-realisations` the multiplicative ones. For $D(\boldsymbol{\Pi}^0_\beta)$ with $\beta=1+\lambda+n+2$, the product of operators with ranges $R_\Sigma$ and $R_\Pi$ of classes $\boldsymbol{\Sigma}^0_\beta$ and $\boldsymbol{\Pi}^0_\beta$ has range $(R_\Sigma\times Y_\Pi)\cap(Y_\Sigma\times R_\Pi)$, which by sections is neither $\boldsymbol{\Sigma}^0_\beta$ nor $\boldsymbol{\Pi}^0_\beta$, so {prf:ref}`lem-cps-dual-difference` gives the class (Proposition 2.10 of {cite}`BDP2000`). For $D(\boldsymbol{\Pi}^0_2)$ take $(Ta)_n=2^{-n}\sum_{k\geq n}a_k$ from $\ell_1$ to $\ell_2$, a weighted $\mathrm{bv}_0$: $Te_k\to(2^{-n})_n\notin T(\ell_1)$, so {prf:ref}`lem-cps-closed-ball-test` excludes $\boldsymbol{\Sigma}^0_2$. The classes $D(\boldsymbol{\Pi}^0_{\lambda+1})$ are {prf:ref}`thm-cps-limit-difference`.
:::

:::{prf:lemma} Proposition 2.1 of {cite}`BDP2000`
:label: lem-cps-dense-compact-injection

For infinite-dimensional separable Banach spaces $E$ and $F$ there is a compact injective operator $E\to F$ with dense range.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.dense_compact_injection_of_infiniteDimensional`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/DeliveryCompactInjection.lean#L15-L20).
:::

The formalisation proves this lemma, by a biorthogonal construction.

:::{prf:corollary} Corollary 13.10 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: cor-cps-banach-fixed-target

Let $Y$ be a separable infinite-dimensional Banach space. For every $\xi\in\mathcal{I}_{\mathrm{B}}$ there are a separable Banach space $X$ and a compact injective operator $S\colon X\to Y$ with $\ell_{\boldsymbol{\Delta}}(Y/S(X))=\xi$, and with dense range if $\xi>0$. In particular every index of $\mathcal{I}_{\mathrm{B}}$ occurs in $c_0(\mathbb{N};Z)$ for every nontrivial separable Banach space $Z$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.cor_banach_fixed_target`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TCorBanachFixedTarget.lean#L17-L29).
:::

:::{prf:proof}

For a nonclosed class take $T\colon X\to Y_0$ from {prf:ref}`cor-cps-banach-realisations` with dense range, and $P\colon Y_0\to Y$ compact, injective and dense from {prf:ref}`lem-cps-dense-compact-injection`; put $S=PT$. With $K_m=\overline{T(mB_X)}$ compact and $U=\bigcup_mK_m$, $P$ restricts to homeomorphisms of the $K_m$, so $P$ maps $\boldsymbol{\Sigma}^0_\beta$ subsets of $U$ to $\boldsymbol{\Sigma}^0_\beta$ sets, and, as $P(U)$ is $\sigma$-compact and $P$ injective, $\boldsymbol{\Pi}^0_\beta$ subsets ($\beta\geq3$) and differences to sets of the same class; the case $D(\boldsymbol{\Pi}^0_2)$ uses $\sigma$-compactness directly. Lower bounds transfer through $T(X)=P^{-1}(PT(X))$.
:::

(sec-cps-banach-tree-spaces)=
## Banach tree spaces

Lupini's appendix gives explicit Banach models of the multiplicative classes with all their Solecki subspaces computed; the main theorems do not depend on it, Saint Raymond's operators serving in {prf:ref}`cor-cps-banach-realisations`. Fix $0<\alpha<\omega_1$, a nontrivial separable Banach space $Z$, and the tree $T=I^\alpha$ of {prf:ref}`def-cps-sequence-groups`, writing $r(v)$ for the level of a node $v$, $v[k]$ for its children, $T_0$ for the set of leaves and $T_{\leq\gamma}$ for the set of nodes of level at most $\gamma$.

:::{prf:definition} Appendix A.1 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: def-cps-banach-tree-spaces

For $x\in Z^{T_0}$ the *row* at a node $v$ of positive level is the sequence $(kx(v[k]))_{k\in\mathbb{N}}$, and $x(v)$ is its limit when it exists; at a leaf the row is constant. Let $C_\gamma=\{(v,k):r(v[k])<\gamma<r(v)\}$ be the set of coordinates crossing level $\gamma$. Put $X_0=c_0(T_0;Z)$, $X_{<\gamma}=\bigcap_{\xi<\gamma}X_\xi$, and, for $0<\gamma\leq\alpha$, let $X_\gamma$ be the set of $x\in X_{<\gamma}$ such that

$$
(\text{row of }x\text{ at }v)_{v\in T_{\leq\gamma}}\in c_0\bigl(T_{\leq\gamma};c(\mathbb{N};Z)\bigr)\quad\text{and}\quad(kx(v[k]))_{(v,k)\in C_\gamma}\in c_0(C_\gamma;Z),
$$

normed by the larger of the two $c_0$ norms, $\|x\|_\gamma$.

Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.BanachTree.treeSpace`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/BanachTree.lean#L159-L159); Defined in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.BanachTree.beforeSpace`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/BanachTree.lean#L162-L162).
:::

:::{prf:lemma} Lemma A.1 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-tree-banach

Each $X_\gamma$ is a separable Banach space, $\|x\|_\xi\leq\|x\|_\gamma$ for $\xi<\gamma$ and $x\in X_\gamma$, the node values of level at most $\gamma$ are continuous on $X_\gamma$, and $X_{<\gamma}$ carries its projective Fréchet topology.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.BanachTree.printed_banach`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/BanachTreeLemmas.lean#L39-L86).
:::

:::{prf:proof}

A crossing coordinate at level $\xi$ is either bounded by a row norm at a node of level at most $\gamma$ or crosses level $\gamma$, which gives the inequality. By induction on $\gamma$, a Cauchy sequence in $X_\gamma$ has a limit in $X_{<\gamma}$, and its two families converge in the two complete $c_0$ spaces; $X_\gamma$ embeds isometrically in their product.
:::

:::{prf:lemma} Lemma A.2 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-tree-truncation

Let $0\leq\gamma\leq\alpha$, $x\in X_\gamma$ and $F\subseteq T_{\leq\gamma}$ finite, and let $P_Fx$ agree with $x$ at the leaves below $F$ and vanish elsewhere. Then $P_Fx\in X_\alpha$, its value at a node is $x(v)$ below $F$ and $0$ elsewhere, and $\|P_Fx\|_\xi\leq\|x\|_\xi$ for $\xi\leq\gamma$. If $\gamma>0$ and $F$ consists of nodes of level below $\gamma$, then $\|P_Fx\|_\alpha\leq\|x\|_\gamma$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.BanachTree.printed_truncation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/BanachTreeTruncationTheorem.lean#L30-L55).
:::

:::{prf:proof}

Rows below $F$ are unchanged; a row elsewhere has finitely many nonzero entries, at maximal members of $F$, and only finitely many such rows and crossing coordinates are nonzero. Each row or crossing coordinate of $P_Fx$ at level $\xi\leq\gamma$ is obtained from that of $x$ by deleting entries. For the last bound, a nonzero entry of a boundary row at a node of level above $\gamma$ is a crossing coordinate of $C_\gamma$, and $C_\alpha$ is empty.
:::

:::{prf:lemma} Lemma A.3 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-tree-density-balls

$X_\alpha$ is dense in $X_\gamma$ for every $\gamma<\alpha$, and for $0<\gamma<\alpha$ and $r>0$ the closed ball of radius $r$ of $X_\gamma$ is contained in the closure in $X_{<\gamma}$ of the closed ball of radius $r$ of $X_\alpha$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.BanachTree.printed_density_balls`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/BanachTreeDensityBalls.lean#L103-L116).
:::

:::{prf:proof}

Given $x\in X_\gamma$ and $\varepsilon>0$, let $F$ contain the finitely many nodes with row norm above $\varepsilon$ and the children carrying crossing coordinates above $\varepsilon$; then $\|x-P_Fx\|_\gamma\leq\varepsilon$ and $P_Fx\in X_\alpha$ by {prf:ref}`lem-cps-tree-truncation`. For the balls, a neighbourhood of $x$ in $X_{<\gamma}$ is controlled by one norm $\|\cdot\|_\xi$, $\xi<\gamma$; truncating at level $\xi$ gives $F$ of nodes of level below $\gamma$, and the last bound of {prf:ref}`lem-cps-tree-truncation` keeps $P_Fx$ in the ball of $X_\alpha$.
:::

:::{prf:lemma} Lemma A.4 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-c0-cube-trace

The set $c_0\cap[-1,1]^{\mathbb{N}}$ is not $\boldsymbol{\Sigma}^0_3$ in the cube $[-1,1]^{\mathbb{N}}$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.lem_c0_cube_trace`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/BanachC0CubeTrace.lean#L69-L73).
:::

:::{prf:proof}

Otherwise its integer dilates would make $c_0$ a $\boldsymbol{\Sigma}^0_3$ subgroup of $\mathbb{R}^{\mathbb{N}}$; as $c_0$ is $\boldsymbol{\Pi}^0_3$, {prf:ref}`prop-cps-pi3-local-criterion`, applied to the balls $V_m=c_0\cap[-1/m,1/m]^{\mathbb{N}}$, would make some $V_m$ a $G_\delta$ set. But $V_m$ is dense and meagre in the cube $[-1/m,1/m]^{\mathbb{N}}$.
:::

:::{prf:lemma} Lemma A.5 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: lem-cps-tree-relative-pi3

For $0<\gamma\leq\alpha$ the complexity class of $X_\gamma$ in $X_{<\gamma}$ is $\boldsymbol{\Pi}^0_3$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.BanachTree.printed_relative_pi3`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/Helpers/BanachTreePrintedRelativePiThree.lean#L64-L73).
:::

:::{prf:proof}

The upper bound comes from the Cauchy criterion and the $c_0$ conditions, the coordinates being continuous by {prf:ref}`lem-cps-tree-banach`. For the lower bound fix a node $v$ of level $\gamma$; with $p(w,u)$ the product of the child indices along the path from $w$ down to $u$, the map $\Phi_v$ placing $t_k/p(v[k],u)$ at the leaves $u$ below $v[k]$ is a continuous linear map $c_0(\mathbb{N};Z)\to X_{<\gamma}$ with $\Phi_v(t)\in X_\gamma$ exactly when $(kt_k)_k$ converges. Composing with $a\mapsto t$, $t_{2j}=a_jz/(2j)$, $t_{2j-1}=0$, pulls $X_\gamma$ back to $c_0\cap[-1,1]^{\mathbb{N}}$, which is not $\boldsymbol{\Sigma}^0_3$ by {prf:ref}`lem-cps-c0-cube-trace`.
:::

:::{prf:theorem} Theorem A.6 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: thm-cps-tree-solecki-stages

For every countable $\beta$ with $1+\beta\leq\alpha$,

$$
s_\beta^{X_\alpha}(X_0)=s_\beta^{X_{<\alpha}}(X_0)=X_{<(1+\beta)},
$$

with the canonical topologies. If $\alpha=1+\rho$, then $X_\alpha$ and $X_{<\alpha}$ have Solecki ranks $\rho+1$ and $\rho$ in $X_0$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.thm_printed_solecki_stages`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TThmPrintedSoleckiStages.lean#L18-L37).
:::

:::{prf:proof}

For $0<\gamma<\alpha$, {prf:ref}`lem-cps-first-stage-criterion` with {prf:ref}`lem-cps-tree-density-balls` and {prf:ref}`lem-cps-tree-relative-pi3` gives $s_1^{N}(X_{<\gamma})=X_\gamma$ for $N=X_\alpha$ and $N=X_{<\alpha}$, and induction on $\beta$ gives the stages. Since $X_\alpha$ is a proper $\boldsymbol{\Pi}^0_3$ subspace of $X_{<\alpha}$, {prf:ref}`thm-cps-solecki-minimality` gives $s_{\rho+1}^{X_\alpha}(X_0)=X_\alpha\neq s_\rho^{X_\alpha}(X_0)$, and properness of the earlier stages gives the rank of $X_{<\alpha}$.
:::

:::{prf:corollary} Corollary A.7 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: cor-cps-tree-multiplicative

Let $\lambda$ be zero or a countable limit and $n<\omega$. For $\alpha=1+\lambda+n$, the space $X_\alpha$ has Solecki rank $\lambda+n+1$ and complexity class $\boldsymbol{\Pi}^0_{1+\lambda+n+2}$ in $X_0$. For a positive limit $\lambda$ and $\alpha=\lambda$, the space $X_{<\lambda}$ has Solecki rank $\lambda$ and complexity class $\boldsymbol{\Pi}^0_\lambda$ in $X_0$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.cor_printed_multiplicative`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TCorPrintedMultiplicative.lean#L102-L123).
:::

:::{prf:proof}

{prf:ref}`thm-cps-tree-solecki-stages` identifies the last proper stage as $X_{<\alpha}$, in which $X_\alpha$ is not $\boldsymbol{\Sigma}^0_3$, hence not $D(\boldsymbol{\Pi}^0_2)$, by {prf:ref}`lem-cps-tree-relative-pi3`; {prf:ref}`thm-cps-classification-by-stages`(2a) and (1) give the classes.
:::

At a limit stage the condition on all lower rows in {prf:ref}`def-cps-banach-tree-spaces` cannot be replaced by convergence of the top row, even with bounded lower norms.

:::{prf:example} Example A.8 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: ex-cps-tree-limit-stage

Let $\alpha=\omega$ and $Z=\mathbb{R}$, and let the child $r[k]$ of the root $r$ have level $k$, for $k\geq1$. There is a continuous map $a\mapsto x(a)$ from the cube $[-1,1]^{\mathbb{N}}$ to $X_{<\omega}$ such that, for every $a$, $\sup_{j<\omega}\|x(a)\|_j=\sup_k|a_k|$, the row of $x(a)$ at $r$ vanishes, and $x(a)\in X_\omega$ if and only if $a_k\to0$. In particular, for $a=(1,1,\dots)$ the point $x(a)$ of $X_{<\omega}$ has bounded norms and a vanishing row at the root, but does not belong to $X_\omega$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.example_banach_limit`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TExampleBanachLimit.lean#L54-L90).
:::

:::{prf:proof}

Let $u^k$ be supported by the leaves below the node $r[k][2^k]$, with the value $2^{-k}(j_1\cdots j_{k-1})^{-1}$ at the leaf reached from this node through the children with indices $j_1,\dots,j_{k-1}$. The rows of $u^k$ at $r[k][2^k]$ and at the nodes below it are constant and equal to the value at their node, which is at most $2^{-k}$. The row at $r[k]$ has a single nonzero entry, equal to $1$, at the index $2^k$; so $u^k(r[k])=0$, and the row at $r$ vanishes. For $j<\omega$ the only coordinates that cross the level $j$ and may be nonzero belong to the root, and they vanish too. Therefore $\|u^k\|_j$ is $2^{-k}$ for $j<k$ and $1$ for $j\geq k$.

Put $x(a)=\sum_ka_ku^k$. The supports lie in different branches, so

$$
\|x(a)\|_j=\max\Bigl\{\max_{1\leq k\leq j}|a_k|,\ \sup_{k>j}2^{-k}|a_k|\Bigr\}.
$$

Hence the series converges in every $X_j$, uniformly on the cube, which gives the continuity, and the supremum of the norms is $\sup_k|a_k|$. The rows of $x(a)$ at the nodes $r[k]$ have the norms $|a_k|$; so $x(a)\in X_\omega$ implies $a_k\to0$. Conversely, if $a_k\to0$, then for every $\varepsilon>0$ only finitely many branches have rows of norm at least $\varepsilon$, and each of them has finitely many, so both conditions in the definition of $X_\omega$ hold.
:::

(sec-cps-classification-theorems)=
## The classification theorems

The upper restrictions and the realisations combine into Lupini's four classifications. The exact complexity class for each index is read off {prf:ref}`def-cps-borel-index`.

:::{prf:theorem} Theorem 1.1 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: thm-cps-polish-subgroup-classification

Let $H$ be a nonopen Polish subgroup of a Polish group $G$ with Solecki rank $\rho$.

1. If $\rho$ is zero or a limit, the complexity class of $H$ is $\boldsymbol{\Pi}^0_{1+\rho}$.
1. If $\rho$ is a successor, the complexity class of $H$ is one of $\boldsymbol{\Sigma}^0_{1+\rho}$, $D(\boldsymbol{\Pi}^0_{1+\rho})$ and $\boldsymbol{\Pi}^0_{1+\rho+1}$. With $S=s_{\rho-1}^H(G)$, it is $\boldsymbol{\Pi}^0_{1+\rho+1}$ unless $H\in D(\boldsymbol{\Pi}^0_2)(S)$, and it is $\boldsymbol{\Sigma}^0_{1+\rho}$ if and only if $H\in\boldsymbol{\Sigma}^0_2(S)$ when $\rho-1$ is zero or a limit, and if and only if $H\in\boldsymbol{\Sigma}^0_3(s_{\rho-2}^H(G))$ when $\rho-1$ is a successor.

Conversely, for every $\rho<\omega_1$, each class listed for $\rho$ is the complexity class of a nonopen Polish subgroup of Solecki rank $\rho$ of some Polish group, and all of them except $\boldsymbol{\Sigma}^0_{1+\rho}$ with $\rho-1$ a successor occur among the Polish subgroups of $\mathbb{Z}^{\mathbb{N}}$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.corollary_complexity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TCorollaryComplexity.lean#L53-L69).
:::

In the language of {prf:ref}`def-cps-borel-index`, the theorem says that $\ell_{\boldsymbol{\Delta}}(G/H)\in\omega_1^{\boldsymbol{\Delta}}$ for every nonopen Polish subgroup $H$ of a Polish group $G$, with the complexity class attached to that index, that every index in $\omega_1^{\boldsymbol{\Delta}}$ occurs, and that every index in $\mathcal{I}_{\mathbb{Z}}$ occurs in $\mathbb{Z}^{\mathbb{N}}$.

:::{prf:proof}

{prf:ref}`thm-cps-classification-by-stages` gives Items (1) and (2), the two-stage test being its case (d); by them the complexity class determines the Solecki rank, so it suffices to realise each class. Closed nonopen subgroups give the first level, {prf:ref}`thm-cps-realisation-in-powers` realises every other index of $\mathcal{I}_{\mathbb{Z}}$ in $\mathbb{Z}^{\mathbb{N}}$, and {prf:ref}`thm-cps-additive-ranges` supplies the remaining additive classes in a Hilbert space.
:::

:::{prf:theorem} Theorem 1.2 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: thm-cps-nonarchimedean-classification

If $H$ is a nonopen Polish subgroup of a Polish group $G$ and the Polish group $H$ is non-Archimedean, then $\ell_{\boldsymbol{\Delta}}(G/H)\in\omega_1[1/2]$. Conversely, every $\xi\in\omega_1[1/2]$ is $\ell_{\boldsymbol{\Delta}}(\mathbb{Z}^{\mathbb{N}}/H)$ for a nonopen non-Archimedean Polish subgroup $H$ of $\mathbb{Z}^{\mathbb{N}}$.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.corollary_complexity_nonarchimedean`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TCorollaryComplexityNonarchimedean.lean#L32-L51).
:::

:::{prf:proof}

The non-Archimedean clause of {prf:ref}`thm-cps-classification-by-stages` excludes the indices outside $\omega_1[1/2]$, and {prf:ref}`thm-cps-nonarchimedean-realisation` with $G=\mathbb{Z}$ realises the others.
:::

:::{prf:theorem} Theorem 1.3 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: thm-cps-frechet-classification

For every nonsurjective continuous linear map $T\colon X\to Y$ between separable Fréchet spaces, $\ell_{\boldsymbol{\Delta}}(Y/T(X))\in\omega_1^{\boldsymbol{\Delta}}$, with the corresponding exact complexity class, and every index in $\omega_1^{\boldsymbol{\Delta}}$ occurs.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.corollary_complexity_frechetable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TCorollaryComplexityFrechetable.lean#L18-L57).
:::

:::{prf:proof}

A proper range is a nonopen Polish subgroup, so {prf:ref}`thm-cps-polish-subgroup-classification` applies. {prf:ref}`thm-cps-frechet-realisation` realises $\mathcal{I}_{\mathbb{Z}}$ by linear maps, and {prf:ref}`thm-cps-additive-ranges` the remaining indices by operators between Banach spaces.
:::

:::{prf:theorem} Theorem 11.2 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: thm-cps-banach-subspace-classification

If $H$ is a proper Banach subspace of a separable Fréchet space $V$, then $\ell_{\boldsymbol{\Delta}}(V/H)\in\mathcal{I}_{\mathrm{B}}$. Conversely, for every $\xi\in\mathcal{I}_{\mathrm{B}}$ and every nontrivial separable Banach space $Z$ there is a proper Banach subspace $H$ of $c_0(\mathbb{N};Z)$ with $\ell_{\boldsymbol{\Delta}}(c_0(\mathbb{N};Z)/H)=\xi$, the range of a compact injective operator from a separable Banach space.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.theorem_complexity_banachable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TTheoremComplexityBanachable.lean#L94-L116).
:::

:::{prf:proof}

{prf:ref}`thm-cps-classification-by-stages` gives $\omega_1^{\boldsymbol{\Delta}}$, and {prf:ref}`cor-cps-banach-limit-collapse` excludes the classes $\boldsymbol{\Pi}^0_\lambda$ at positive limits $\lambda$. The realisations are {prf:ref}`cor-cps-banach-fixed-target`.
:::

:::{prf:theorem} Theorem 1.4 of {cite}`LupiniPolishSubgroupsArXiv2026`
:label: thm-cps-banach-classification

For every nonsurjective continuous linear map $T\colon X\to Y$ between separable Banach spaces, $\ell_{\boldsymbol{\Delta}}(Y/T(X))\in\mathcal{I}_{\mathrm{B}}$, the set of all indices of $\omega_1^{\boldsymbol{\Delta}}$ except the positive limit ordinals, with the corresponding exact complexity class. Every $\xi\in\mathcal{I}_{\mathrm{B}}$ is $\ell_{\boldsymbol{\Delta}}(Y/T(X))$ for some nonsurjective compact injective operator $T\colon X\to Y$ between separable Banach spaces.

Formalised in the PaperFormalizer toolkit as [`Papers.ComplexityPolishSubgroups20261115.corollary_complexity_banachable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/ComplexityPolishSubgroups20261115/TCorollaryComplexityBanachable.lean#L14-L36).
:::

:::{prf:proof}

The range of $T$ is a proper Banach subspace of $Y$, so {prf:ref}`thm-cps-banach-subspace-classification` applies, and {prf:ref}`cor-cps-banach-realisations` gives the realisations.
:::

% formalisation-note
The formalisation is in the directory `Papers/ComplexityPolishSubgroups20261115/` of the PaperFormalizer toolkit, [commit bb588ee](https://github.com/eulogica/PaperFormalizerToolkit/tree/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf), built with Lean 4.33.0 and Mathlib at commit db584cd. It follows Lupini's manuscript of 15 November 2026, which predates the arXiv version cited here, and its docstrings use the numbering of that manuscript: Lemma 6.2, Proposition 6.3 and Lemma 6.5 of the arXiv version are numbered Lemma 6.4, Proposition 6.2 and Lemma 6.6; Corollaries 7.3–7.5 are numbered 7.4–7.6; and Lemma A.3 and Example A.8 belong to Section 11. Where a statement of the arXiv version is more general, as in {prf:ref}`prop-cps-borel-subgroup-criterion`, {prf:ref}`lem-cps-ambiguous-successor` and {prf:ref}`prop-cps-sequence-solecki-subgroups`, the more general form is formalised too. {prf:ref}`lem-cps-pi4-neighbourhoods`, {prf:ref}`prop-cps-orbit-classes-comeagre`, {prf:ref}`cor-cps-local-coset-complexity` and {prf:ref}`lem-cps-nonarchimedean-potential-collapse` are statements of the manuscript without a counterpart in the arXiv version. The formal {prf:ref}`lem-cps-sigma3-gdelta-core` is stronger than the printed one, and {prf:ref}`thm-cps-polish-subgroup-classification` is formalised in its Borel-index form. {prf:ref}`thm-cps-classifiable-additive-collapse` is not in the paper: it replaces the published theorems from which Lupini derives the additive collapse in {prf:ref}`thm-cps-countable-structures`. {prf:ref}`ex-cps-bidual-ball` and {prf:ref}`cor-cps-additive-dense-range` formalise remarks of the manuscript. In {prf:ref}`def-cps-saint-raymond-operators` and {prf:ref}`lem-cps-saint-raymond-compact` the recursion is carried out for an arbitrary choice of the cofinal sequences, and such a choice is shown to exist.

The formalisation assumes no published result. It declares no axioms, and all its theorems are proved from Lean's standard axioms (`propext`, `Classical.choice` and `Quot.sound`) alone. The published results that the proofs use are proved as well, in the form in which they are used, among them those on automatic continuity, Vaught transforms, Solecki's first stage, Wadge completeness, unbounded Borel ranks, canonical models, James's space and weak-star derived sets. Friedman's boundedness theorem, {prf:ref}`thm-cps-friedman-boundedness`, and the collapse of Hjorth, Kechris and Louveau, {prf:ref}`thm-cps-hkl-collapse`, are proved too, although {prf:ref}`thm-cps-countable-structures` no longer depends on them. The theorem of Becker and Kechris, {prf:ref}`thm-cps-becker-kechris`, is only stated, without a proof; it is a hypothesis of the formal version of Lupini's original derivation, and no declaration linked to another statement depends on it. This was checked with Lean's command `#print axioms`; its output is kept in the folder `modernmath/formal/axioms` of the toolkit.
