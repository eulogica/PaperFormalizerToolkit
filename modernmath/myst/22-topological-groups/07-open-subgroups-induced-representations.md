---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-osi-open-subgroups)=
# Open subgroups and induced representations

Let $H$ be an open subgroup of a locally compact group $G$. Functions on $H$ extend by zero to functions on $G$, and this identifies $L^1(H)$ with a subalgebra of $L^1(G)$. Does the full group C*-algebra $C^*(H)$ embed in $C^*(G)$ in the same way? The norm of $C^*(H)$ is a supremum over the unitary representations of $H$, and that of $C^*(G)$ is a supremum over those of $G$, so the question is whether $H$ has representations that are not seen by $G$. For discrete groups the answer is well known: positive definite functions extend by zero.

For general open subgroups the embedding is a theorem of Lee (Theorem 2.9 of {cite}`Lee1983`). The proof given here uses induced representations: every unitary representation of $H$ is a subrepresentation of the restriction of a unitary representation of $G$. A second argument, about extensions of pure states, shows that an irreducible representation of $H$ is contained in the restriction of an irreducible representation of $G$. The index of $H$ in $G$ may be infinite.

Representations are as in {prf:ref}`def-fmr-unitary-dual`, and integrated forms and $C^*(G)$ as in [](#sec-igf-integrated-forms). We say that a unitary representation $\sigma$ of $H$ is *contained* in a representation $\pi$ of $H$ if there is an isometry $V\colon H_\sigma\to H_\pi$ with $V\sigma(h)=\pi(h)V$ for all $h\in H$.

This entry contains:

- [](#sec-osi-induction): the representation of $G$ induced by a representation of an open subgroup ({prf:ref}`thm-osi-induced`);

- [](#sec-osi-embedding): the embedding of $C^*(H)$ in $C^*(G)$ ({prf:ref}`thm-osi-lee`);

- [](#sec-osi-irreducible): irreducible dilations ({prf:ref}`thm-osi-irreducible-dilation`) and irreducible representations of open subgroups ({prf:ref}`cor-osi-irreducible-extension`).

(sec-osi-induction)=
## Induction from an open subgroup

When $H$ is open the coset space $G/H$ is discrete, and an induced representation acts on families of vectors indexed by the cosets. We choose a representative $s(x)\in x$ of every coset $x\in G/H$.

:::{prf:definition} Coset cocycle and induced representation
:label: def-osi-induced

For $g\in G$ and $x\in G/H$ put $c(g,x)=s(x)^{-1}g\,s(g^{-1}x)$, an element of $H$. Let $\sigma$ be a unitary representation of the open subgroup $H$ of $G$. The *induced representation* $\operatorname{Ind}\sigma$ of $G$ acts on the Hilbert space $\ell^2(G/H,H_\sigma)$ of square-summable families $(\zeta_x)_{x\in G/H}$ in $H_\sigma$ by

$$
((\operatorname{Ind}\sigma)(g)\zeta)_x=\sigma(c(g,x))\,\zeta_{g^{-1}x}.
$$

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.cosetCocycle`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/OpenSubgroupInduction.lean#L70-L75); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.inducedOperator`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/OpenSubgroupInduction.lean#L113-L129); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.inducedUnitary`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/OpenSubgroupInduction.lean#L211-L215).
:::

:::{prf:lemma} A criterion for continuity
:label: lem-osi-continuity

Let $\rho$ be a homomorphism from a topological group $G$ to the invertible contractions of a normed space $E$, and $D\subseteq E$ a set with dense linear span such that $\rho(g)\xi\to\xi$ as $g\to1$ for every $\xi\in D$. Then all orbit maps $g\mapsto\rho(g)\xi$, $\xi\in E$, are continuous.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.isContractiveRepresentation_of_dense`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/OpenSubgroupInduction.lean#L29-L61).
:::

:::{prf:proof}

The set of vectors $\xi$ with $\rho(g)\xi\to\xi$ as $g\to1$ is a linear subspace, and it is closed because the $\rho(g)$ are contractions; so it is $E$. Continuity at any $g_0$ follows from $\|\rho(g)\xi-\rho(g_0)\xi\|\leq\|\rho(g_0^{-1}g)\xi-\xi\|$.
:::

:::{prf:theorem} Induction from an open subgroup
:label: thm-osi-induced

Let $H$ be an open subgroup of a topological group $G$ and $\sigma$ a unitary representation of $H$. Then $\operatorname{Ind}\sigma$ is a unitary representation of $G$, and $\sigma$ is contained in $(\operatorname{Ind}\sigma)|_H$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.isContractiveRepresentation_induced`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/OpenSubgroupInduction.lean#L168-L207); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_isometry_inducedUnitary`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/OpenSubgroupInduction.lean#L255-L258).
:::

:::{prf:proof}

The cocycle satisfies $c(1,x)=1$ and

$$
c(gh,x)=s(x)^{-1}g\,s(g^{-1}x)\cdot s(g^{-1}x)^{-1}h\,s(h^{-1}g^{-1}x)=c(g,x)\,c(h,g^{-1}x),
$$

so $\operatorname{Ind}\sigma$ is a homomorphism, and its operators are isometric because they permute the coordinates and apply unitary operators to them. For continuity we use {prf:ref}`lem-osi-continuity` with the set $D$ of families $\delta_x\otimes\eta$ supported at one coset $x$. The stabiliser of $x$ is the open subgroup $s(x)Hs(x)^{-1}$; for $g$ in it, $(\operatorname{Ind}\sigma)(g)(\delta_x\otimes\eta)=\delta_x\otimes\sigma(s(x)^{-1}gs(x))\eta$, which tends to $\delta_x\otimes\eta$ as $g\to1$ since $\sigma$ is continuous.

For the last claim let $x_0=H$ be the trivial coset and $s_0=s(x_0)\in H$. For $h\in H$ the computation above gives $(\operatorname{Ind}\sigma)(h)(\delta_{x_0}\otimes\eta)=\delta_{x_0}\otimes\sigma(s_0^{-1}hs_0)\eta$. So $V\eta=\delta_{x_0}\otimes\sigma(s_0)^{-1}\eta$ is an isometry with $V\sigma(h)=(\operatorname{Ind}\sigma)(h)V$.
:::

(sec-osi-embedding)=
## The embedding of group C*-algebras

A homomorphism into $C^*(G)$ can be prescribed by its compositions with the unitary representations of $G$, since these determine the norm. This is a general fact.

:::{prf:lemma} Prescribing a $*$-homomorphism
:label: lem-osi-prescribed

Let $A$, $B$ and $K_i$, $i\in I$, be C*-algebras, and let $\pi_i\colon B\to K_i$ and $\sigma_i\colon A\to K_i$ be $*$-homomorphisms such that $\|b\|=\sup_i\|\pi_i(b)\|$ for every $b\in B$. Suppose that for every $a$ in a dense subset of $A$ there is $b\in B$ with $\pi_i(b)=\sigma_i(a)$ for all $i$. Then there is a unique $*$-homomorphism $J\colon A\to B$ with $\pi_i\circ J=\sigma_i$ for all $i$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_starHom_of_family`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/StarHomFamily.lean#L51-L85).
:::

:::{prf:proof}

An element of $B$ is determined by its images under the $\pi_i$, which gives uniqueness and shows that $J$, if it exists as a map, is a $*$-homomorphism. For existence let $a\in A$ and let $a_n\to a$ with $a_n$ in the dense set and $b_n\in B$ with $\pi_i(b_n)=\sigma_i(a_n)$. Since $\|b_n-b_m\|=\sup_i\|\sigma_i(a_n-a_m)\|\leq\|a_n-a_m\|$, the sequence $(b_n)$ converges to some $b\in B$, and $\pi_i(b)=\sigma_i(a)$ for all $i$.
:::

:::{prf:theorem} Lee's embedding theorem, Theorem 2.9 of {cite}`Lee1983`
:label: thm-osi-lee

Let $H$ be an open subgroup of a locally compact group $G$. There is an isometric $*$-homomorphism $J\colon C^*(H)\to C^*(G)$ such that $\pi\circ J=\pi|_H$ for every unitary representation $\pi$ of $G$, where $\pi$ and $\pi|_H$ also denote the representations of $C^*(G)$ and $C^*(H)$. If the Haar measure of $H$ is the restriction of that of $G$, then $J$ extends the inclusion $L^1(H)\subseteq L^1(G)$ by zero.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.lee_openSubgroupCStarEmbedding_exists`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/CitedOpenSubgroup.lean#L31-L47); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.OpenSubgroupEmbedding.exists_starHom`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/OpenSubgroupCStarEmbedding.lean#L94-L110); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.OpenSubgroupEmbedding.isometry_of_forall`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/OpenSubgroupCStarEmbedding.lean#L139-L157).
:::

:::{prf:proof}

The restriction to $H$ of the Haar measure of $G$ is a left Haar measure of $H$, because $H$ is open; changing the Haar measure of $H$ by a factor changes $C^*(H)$ by an isomorphism, so we may assume that the two measures agree. For $f\in L^1(H)$ let $f'\in L^1(G)$ be its extension by zero. For every unitary representation $\pi$ of $G$,

$$
\pi(f')=\int_Gf'(x)\pi(x)\,dx=\int_Hf(h)\pi(h)\,dh=\pi|_H(f).
$$

The unitary representations of $G$ determine the norm of $C^*(G)$, and $L^1(H)$ is dense in $C^*(H)$, so {prf:ref}`lem-osi-prescribed` provides $J$ with $\pi\circ J=\pi|_H$ for all $\pi$.

To see that $J$ is isometric, let $a\in C^*(H)$ and let $\sigma$ be a unitary representation of $H$. By {prf:ref}`thm-osi-induced` there are a unitary representation $\pi$ of $G$ and an isometry $V$ with $V\sigma(h)=\pi(h)V$ for $h\in H$; integrating, $V\sigma(a)=\pi|_H(a)V$. So $\|\sigma(a)\|\leq\|\pi|_H(a)\|=\|\pi(J(a))\|\leq\|J(a)\|$. Taking the supremum over $\sigma$ gives $\|a\|\leq\|J(a)\|$, and $\|J(a)\|\leq\|a\|$ holds for every $*$-homomorphism.
:::

(sec-osi-irreducible)=
## Irreducible dilations

An induced representation of an irreducible representation need not be irreducible. To find an irreducible representation of $G$ that contains a given one of $H$ we pass to states. A *quasi-state* of a C*-algebra is a positive functional of norm at most one, and a *pure state* is a nonzero extreme point of the set of quasi-states; the vector functional $a\mapsto\langle\sigma(a)\xi,\xi\rangle$ of a unit vector in an irreducible representation is a pure state, and every pure state arises in this way.

:::{prf:lemma} Extension of pure states
:label: lem-osi-pure-extension

Let $J\colon A\to B$ be a $*$-homomorphism of C*-algebras, $\varphi$ a pure state of $A$ and suppose that $\varphi=F\circ J$ for some quasi-state $F$ of $B$. Then $\varphi=\Phi\circ J$ for some pure state $\Phi$ of $B$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_pureState_extension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/IrreducibleDilation.lean#L59-L85).
:::

:::{prf:proof}

The set $\mathcal{E}$ of quasi-states $F$ of $B$ with $F\circ J=\varphi$ is convex, nonempty and compact for the weak* topology, so it has an extreme point $\Phi$ by the Krein–Milman theorem. We show that $\Phi$ is an extreme point of the set of all quasi-states of $B$. Let $\Phi=\frac12(F_1+F_2)$ with quasi-states $F_1$ and $F_2$. Then $\varphi=\frac12(F_1\circ J+F_2\circ J)$, and $F_1\circ J$ and $F_2\circ J$ are quasi-states of $A$; since $\varphi$ is extreme, both are equal to $\varphi$. So $F_1,F_2\in\mathcal{E}$, and $F_1=F_2=\Phi$. Moreover $\Phi\neq0$ as $\varphi\neq0$.
:::

:::{prf:theorem} Irreducible dilation
:label: thm-osi-irreducible-dilation

Let $J\colon A\to B$ be a $*$-homomorphism of C*-algebras and $\sigma$ an irreducible representation of $A$ that is contained in $\rho\circ J$ for some representation $\rho$ of $B$. Then $\sigma$ is contained in $\pi\circ J$ for some irreducible representation $\pi$ of $B$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_irreducible_dilation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/IrreducibleDilation.lean#L166-L189).
:::

:::{prf:proof}

Let $U\colon H_\sigma\to H_\rho$ be an isometry with $U\sigma(a)=\rho(J(a))U$, and let $\xi\in H_\sigma$ be a unit vector. Its vector state $\varphi$ is a pure state of $A$, and $\varphi=F\circ J$ for the quasi-state $F(b)=\langle\rho(b)U\xi,U\xi\rangle$. By {prf:ref}`lem-osi-pure-extension` there is a pure state $\Phi$ of $B$ with $\Phi\circ J=\varphi$. The Gelfand–Naimark–Segal representation $\pi$ of $\Phi$ is irreducible and $\Phi(b)=\langle\pi(b)\eta,\eta\rangle$ for some $\eta\in H_\pi$. For $a\in A$,

$$
\|\pi(J(a))\eta\|^2=\Phi(J(a^*a))=\varphi(a^*a)=\|\sigma(a)\xi\|^2,
$$

so $\sigma(a)\xi\mapsto\pi(J(a))\eta$ is a well-defined isometry on the subspace $\sigma(A)\xi$, which is dense because $\sigma$ is irreducible. Its extension $V$ to $H_\sigma$ satisfies $V\sigma(a)=\pi(J(a))V$.
:::

:::{prf:corollary} Irreducible representations of open subgroups
:label: cor-osi-irreducible-extension

Let $H$ be an open subgroup of a locally compact group $G$. Every irreducible unitary representation of $H$ is contained in the restriction to $H$ of an irreducible unitary representation of $G$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.OpenSubgroupEmbedding.exists_irreducible_isometry`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/OpenSubgroupCStarEmbedding.lean#L161-L185).
:::

:::{prf:proof}

Let $\sigma$ be an irreducible unitary representation of $H$. By {prf:ref}`thm-osi-induced` it is contained in the restriction to $H$ of a unitary representation $\rho$ of $G$, and passing to integrated forms, $\sigma$ is contained in $\rho|_H=\rho\circ J$, with $J$ as in {prf:ref}`thm-osi-lee`. {prf:ref}`thm-osi-irreducible-dilation` gives an irreducible representation $\pi$ of $C^*(G)$ such that $\sigma$ is contained in $\pi\circ J=\pi|_H$. By {prf:ref}`thm-igf-representations`, $\pi$ comes from an irreducible unitary representation of $G$, and an isometry intertwining the representations of $C^*(H)$ also intertwines those of $H$.
:::

:::{prf:proposition} Irreducible representations determine the norm
:label: prop-osi-irreducible-norm

For every nonzero element $b$ of a C*-algebra $B$ there is an irreducible representation $\pi$ of $B$ with $\|\pi(b)\|=\|b\|$. In particular, for every locally compact group $G$ and $a\in C^*(G)$, $\|a\|$ is the supremum of $\|\pi(a)\|$ over the irreducible unitary representations $\pi$ of $G$, and it is attained if $a\neq0$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_irreducible_norm_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/StarHomFamily.lean#L25-L45); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_irreducible_unitary_norm_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/StarHomFamily.lean#L94-L104); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.norm_le_of_forall_irreducible`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/StarHomFamily.lean#L108-L115).
:::

:::{prf:proof}

The set of quasi-states $F$ of $B$ with $F(b^*b)=\|b\|^2$ is nonempty, convex and weak* compact, and it is a face of the set of all quasi-states, because $F(b^*b)\leq\|b\|^2$ for each of them. An extreme point $\Phi$ of this face is a pure state. If $\pi$ is its Gelfand–Naimark–Segal representation, with $\Phi(c)=\langle\pi(c)\eta,\eta\rangle$ and $\|\eta\|\leq1$, then $\|\pi(b)\eta\|^2=\Phi(b^*b)=\|b\|^2$, so $\|\pi(b)\|\geq\|b\|$. The second claim follows from {prf:ref}`thm-igf-representations`.
:::

% formalisation-note
Every result of this entry is proved in Lean in the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers) (commit `4a4a2a5`, Lean 4.33.0 with Mathlib), in the files `OpenSubgroupInduction`, `OpenSubgroupCStarEmbedding`, `IrreducibleDilation`, `StarHomFamily` and `CitedOpenSubgroup` of `Papers/PedersenFellMooreRanks/Helpers`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The formal theorem replaces the inclusion of an open subgroup by an open embedding $\iota\colon B\to G$ of locally compact Hausdorff groups with independently chosen Haar measures; the extension of a function by zero is then multiplied by the ratio of the two measures, and the last sentence of {prf:ref}`thm-osi-lee` appears only inside the proof. In the formalisation of {cite}`CodenottiLupiniMilizia2026` the embedding theorem was an axiom in an earlier version; it is {prf:ref}`lem-fmr-open-subgroup-embedding`, and {prf:ref}`cor-osi-irreducible-extension` is used for Moore groups in [](#sec-mfi-moore-finite-index).
