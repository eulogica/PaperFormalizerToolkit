---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-fmr-ranks-moore-groups)=
# Fell and Pedersen ranks of Moore groups

The Pedersen rank and the Fell rank of a second countable Moore group are countable ordinals that measure how the dimensions of its irreducible unitary representations, and the ranks of the operators representing positive elements of its group C*-algebra, drop in the limit.
A locally compact group is a *Moore group* if all its irreducible unitary representations are finite dimensional; compact groups, Abelian groups and their finite extensions are examples.
On the unitary dual $\widehat G$, with the Fell topology, the dimension of a representation is lower semicontinuous but need not be locally constant.
The Pedersen rank $\operatorname{rk}_P(G)$ removes, step by step, the open set on which the dimension is locally constant and records how long this takes and which dimensions survive to the last step; the Fell rank $\operatorname{rk}_F(G)$ performs the same procedure locally, with the dimension replaced by the rank of $\pi(a)$ for a positive element $a$ of $C^*(G)$ chosen to make the result as small as possible.

The infinite dihedral group $D_\infty$ shows both ranks at work. Its irreducible representations are the characters at the two ends of a parameter interval $[0,\pi]$, two of them at each end, and a two-dimensional representation for each interior parameter; in $\widehat{D_\infty}$ a sequence of two-dimensional representations whose parameters tend to an end converges to both characters at that end. The dimension is therefore locally constant only at the interior points, the first step of the procedure removes them, and the four characters are removed at the second step: the Pedersen length is $2$ and the Pedersen rank is $\omega+1$. Its Fell rank is $1$, the smallest possible value.

These ranks were introduced for separable C*-algebras in {cite}`LupiniPreliminary2026`, where it is shown that they can take arbitrarily large countable values on separable C*-algebras all of whose irreducible representations are finite dimensional. A preprint of LogicArtificialis with Alessandro Codenotti and Francesco Milizia {cite}`CodenottiLupiniMilizia2026` shows that the structure of Moore groups forces much stronger restrictions, and determines all the pairs that occur: a pair of ordinals $(\alpha,\beta)$ is the pair of Fell and Pedersen ranks of a second countable Moore group exactly when $\alpha=\omega m+1$ for an integer $m\geq0$ and $\omega m+(m+1)\leq\beta<\omega^2$ ({prf:ref}`thm-fmr-classification`). The upper bound for the Pedersen rank combines a structure theorem of Robertson with a theorem of Pahor on homogeneous C*-algebras; the constraint between the two ranks comes from upper multiplicities, computed for Moore groups by Archbold and Kaniuth; and every admissible pair is realised by a finite product of finite groups, $SU(2)$, infinite dihedral groups and semidirect products $\mathbb{C}^d\rtimes F$ with $F$ finite. The same results, without formal links, are presented in the entry [Fell and Pedersen ranks of Moore groups](https://modernmath.com/topological-groups/ranks-moore-groups/). Statement numbers below refer to version 3 of the preprint.

This entry contains:

- unitary duals of groups and C*-algebras, their topology, and the background results on them used below ([](#sec-fmr-duals));

- weighted spaces, their stratification, and their orders and ranks ([](#sec-fmr-weighted-spaces));

- the Pedersen and Fell ranks of separable C*-algebras and of groups, and the form $\omega\alpha+1$ of pointwise Fell ranks ([](#sec-fmr-cstar-ranks));

- the bound $\operatorname{rk}_P(G)<\omega^2$ for second countable Moore groups ([](#sec-fmr-pedersen-bound));

- the constraints on the Fell rank, through upper multiplicity ([](#sec-fmr-fell-constraints));

- direct products and examples of Fell rank one ([](#sec-fmr-products-examples));

- semidirect products of Abelian groups by finite groups ([](#sec-fmr-semidirect));

- two families of semidirect products with higher Fell rank ([](#sec-fmr-families));

- the classification of the pairs of Fell and Pedersen ranks ([](#sec-fmr-classification)).

The results are formalised in Lean in the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks), and each statement links to its declaration.

(sec-fmr-duals)=
## Unitary duals and their topology

Groups are assumed locally compact and Hausdorff. Their representation theory is that of their group C*-algebras, and the topology on the dual is defined through kernels. This section fixes these notions and collects the background results on them that the arguments below use.

:::{prf:definition} Unitary representations and duals, Section 2.1 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-unitary-dual

Let $G$ be a topological group. A *unitary representation* $\pi$ of $G$ is a complex Hilbert space $H_\pi$ together with a continuous homomorphism $\pi\colon G\to U(H_\pi)$, where the unitary group $U(H_\pi)$ carries the strong operator topology. Its *dimension* $\dim(\pi)$ is the Hilbert dimension of $H_\pi$, a natural number or $\infty$. Two unitary representations are *equivalent* if there is a $G$-equivariant unitary isomorphism between their spaces. A *subrepresentation* is given by a closed $G$-invariant subspace, and $\pi$ is *irreducible* if $H_\pi\neq\{0\}$ and its only subrepresentations are $\{0\}$ and $H_\pi$. The *unitary dual* $\widehat G$ is the set of equivalence classes of irreducible unitary representations of $G$. For a C*-algebra $A$, representations are $*$-homomorphisms $\pi\colon A\to B(H_\pi)$, and equivalence, irreducibility and the dual $\widehat A$ are defined in the same way.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.GroupUnitaryRepresentation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/GroupAlgebras.lean#L52-L53); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.UnitaryDual`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/GroupAlgebras.lean#L44-L47); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.AlgebraDual`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Representations.lean#L202-L203).
:::

:::{prf:lemma} I.3.1.1 and I.3.2.9 of {cite}`Blackadar2006`
:label: lem-fmr-unitary-topologies

On the unitary group of a Hilbert space, the strong and the weak operator topologies coincide.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.unitaryStrongOperatorTopology_eq_weakOperatorTopology`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/UnitaryOperatorTopologies.lean#L93-L98).
:::

:::{prf:definition} Full group C*-algebra
:label: def-fmr-group-cstar-algebra

Let $G$ be a locally compact group with a left Haar measure. Every unitary representation $\pi$ of $G$ integrates to a $*$-representation of the convolution algebra $L^1(G)$, given by $\pi(f)=\int_G f(g)\pi(g)\,dg$. The *full group C*-algebra* $C^*(G)$ is the completion of $L^1(G)$ for the norm $\|f\|=\sup_\pi\|\pi(f)\|$, the supremum being over all unitary representations of $G$; each unitary representation $\pi$ of $G$ extends to a representation of $C^*(G)$, its *integrated form*, still denoted by $\pi$ (II.10.2 of {cite}`Blackadar2006`).

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.GroupAlgebra`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/GroupAlgebras.lean#L27-L30); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.groupAlgebraIdentification`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/GroupAlgebras.lean#L75-L75).
:::

:::{prf:lemma} II.10.2.2–II.10.2.4 of {cite}`Blackadar2006`
:label: lem-fmr-group-cstar-representations

Let $G$ be a locally compact group. The image of $L^1(G)$ is dense in $C^*(G)$, the integrated form of a unitary representation of $G$ is nondegenerate, and $\pi\mapsto\pi$ is a bijection from unitary representations of $G$ to nondegenerate representations of $C^*(G)$ that preserves equivalence, subrepresentations and irreducibility. In particular, the unitary duals $\widehat G$ and $\widehat{C^*(G)}$ are naturally identified.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.blackadarFullGroupCStarAnalytic_source`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/FullGroupCStarAnalyticClaims.lean#L110-L129); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.blackadar_integrated_form_nondegenerate`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/FullGroupCStarAlgebra.lean#L237-L248); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.blackadar_full_group_representation_classes_equiv_exists`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/FullGroupCStarAlgebra.lean#L364-L386).
:::

:::{prf:proof}

The image of $L^1(G)$ is dense by the construction of $C^*(G)$ as a completion. The other statements are {prf:ref}`thm-igf-representations`.
:::

:::{prf:definition} Weak containment and the Fell topology, Section 2.2 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-weak-containment

Let $A$ be a C*-algebra. A closed two-sided ideal of $A$ is *primitive* if it is the kernel of an irreducible representation, and the *primitive dual* $\operatorname{Prim}(A)$ is the set of primitive ideals. A representation $\pi$ of $A$ is *weakly contained* in a set $\mathcal{S}$ of representations of $A$ if

$$
\ker(\pi)\supseteq\bigcap_{\sigma\in\mathcal{S}}\ker(\sigma)
$$

{cite}`Fell1960`. This relation defines a closure operation, hence a topology, both on $\widehat A$ and on $\operatorname{Prim}(A)$, the *Fell topology*, and the map $\widehat A\to\operatorname{Prim}(A)$ sending the class of $\pi$ to $\ker(\pi)$ is continuous, open and surjective. For a locally compact group $G$, the dual $\widehat G$ receives the topology of $\widehat{C^*(G)}$, through the identification of {prf:ref}`lem-fmr-group-cstar-representations`.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.weakContainmentData`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/DualTopology.lean#L104-L107).
:::

Weak containment can also be defined within the representation theory of $G$, without C*-algebras (Definition F.1.1 of {cite}`BekkaHarpeValette2008`); the two definitions agree.

:::{prf:lemma} 18.1.3 and Proposition 18.1.4 of {cite}`Dixmier1977`
:label: lem-fmr-coefficient-kernel

Let $G$ be a locally compact group, $\pi$ a unitary representation of $G$ and $\mathcal{S}$ a set of unitary representations of $G$. Then $\pi$ is weakly contained in $\mathcal{S}$, as a representation of $C^*(G)$, if and only if every function $g\mapsto\langle\pi(g)\xi,\xi\rangle$ with $\xi\in H_\pi$ is the limit, uniformly on compact subsets of $G$, of finite sums of functions $g\mapsto\langle\sigma(g)\eta,\eta\rangle$ with $\sigma\in\mathcal{S}$ and $\eta\in H_\sigma$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.coefficientKernelWeakContainment_holds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/CoefficientKernelWeakContainment.lean#L106-L108).
:::

:::{prf:proof}

This is {prf:ref}`thm-wkc-coefficients`.
:::

:::{prf:definition} Type I and preliminary C*-algebras, Moore groups, Section 2.3 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-type-i-preliminary

A C*-algebra $A$ is *Type I* (also called postliminal, or GCR) if $\pi(A)$ contains all compact operators on $H_\pi$ for every irreducible representation $\pi$ of $A$ (Section 9.1 of {cite}`Dixmier1977`), (IV.1 of {cite}`Blackadar2006`). It is *preliminary* if all its irreducible representations are finite dimensional {cite}`LupiniPreliminary2026`; such algebras are also called FDI. A locally compact group $G$ is a *Moore group* if all its irreducible unitary representations are finite dimensional, that is, if $C^*(G)$ is preliminary, and it is *Type I* if $C^*(G)$ is Type I.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.IsTypeIAlgebra`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/AlgebraWeights.lean#L50-L51); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.IsPreliminaryAlgebra`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/AlgebraWeights.lean#L55-L56); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.IsMooreGroup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/GroupAlgebras.lean#L99-L100); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.IsTypeIGroup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/GroupAlgebras.lean#L104-L104).
:::

:::{prf:lemma} IV.1.3.3 of {cite}`Blackadar2006`
:label: lem-fmr-preliminary-liminal

If every irreducible representation of a C*-algebra $A$ is finite dimensional, then $\pi(A)=B(H_\pi)$ for every irreducible representation $\pi$ of $A$. In particular, every preliminary C*-algebra is Type I, and every Moore group is Type I.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.blackadar_finiteIrreducibles_are_liminal`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/AlgebraWeights.lean#L90-L93); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.finiteDimensional_representation_surjective`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/LiminaryCharacterization20261113/Helpers/FiniteRepresentationImage.lean#L129-L162).
:::

:::{prf:proof}

The first sentence is {prf:ref}`thm-prm-finite-dimensional`, and it implies that preliminary C*-algebras are Type I. For a Moore group apply it to $C^*(G)$, using {prf:ref}`lem-fmr-group-cstar-representations`.
:::

:::{prf:lemma} IV.1.3.6 and IV.1.5.7 of {cite}`Blackadar2006`
:label: lem-fmr-type-i-kernels

If a C*-algebra $A$ is Type I, then the map $\widehat A\to\operatorname{Prim}(A)$ is injective, hence a homeomorphism. Conversely, if $A$ is separable and this map is injective, then $A$ is Type I.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.typeIKernelCharacterizationStatement`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/TypeIKernelCharacterization.lean#L62-L68); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.typeIKernelCharacterization_holds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/TypeIKernelCharacterization.lean#L71-L73); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.typeIPrimitiveKernelHomeomorph`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/TypeIKernelCharacterization.lean#L34-L42).
:::

:::{prf:proof}

This is contained in {prf:ref}`thm-gli-type-one`.
:::

For a second countable Moore group $G$, {prf:ref}`lem-fmr-preliminary-liminal` and {prf:ref}`lem-fmr-type-i-kernels` identify $\widehat G$, $\widehat{C^*(G)}$ and $\operatorname{Prim}(C^*(G))$. Moore described the structure of these groups.

:::{prf:lemma} Theorems 2 and 3 of {cite}`Moore1972`
:label: lem-fmr-moore-structure

Every Moore group $G$ is the projective limit of its quotients $G/K$ by a directed family of compact normal subgroups $K$, where each $G/K$ has an open subgroup of finite index whose quotient by its centre is compact.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.mooreInverseLimitStructureStatement`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/MooreInverseLimitStructure.lean#L195-L200); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.mooreInverseLimitStructure_holds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/MooreInverseLimitStructure.lean#L205-L217).
:::

:::{prf:proof}

This is {prf:ref}`thm-mpl-moore`.
:::

(sec-fmr-weighted-spaces)=
## Weighted spaces and their ranks

The dual of a separable C*-algebra need not be Hausdorff, but it is locally compact, second countable and hereditarily Baire. A weight on such a space records a dimension that can only drop in the limit, with the dimensions of distinct limits adding up. A transfinite derivation, which removes the locus where the weight is locally constant, assigns to each point an order and a rank.

:::{prf:definition} Fell spaces, Definition 3.1 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-fell-space

A *Fell space* is a $T_0$ topological space that is second countable, locally compact (every point has a neighbourhood basis of compact sets) and hereditarily Baire (every closed subspace is a Baire space). A Fell space is not required to be Hausdorff. Open and closed subspaces of Fell spaces are Fell spaces.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.FellSpace`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/WeightedSpaces.lean#L56-L60).
:::

:::{prf:definition} Weights, Definition 3.2 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-weight

A *weight* on a second countable topological space $X$ is a function $w\colon X\to\mathbb{N}\cup\{\infty\}$ such that, for every sequence $(x_i)_{i\in\mathbb{N}}$ in $X$ with set of limits $L$,

$$
\sum_{x\in L}w(x)\leq\liminf_{i\to\infty}w(x_i).
$$

The *support* of $w$ is $\{x\in X: w(x)>0\}$; the weight is *finite* if it takes values in $\mathbb{N}$, and *fully supported* if its support is $X$.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.Weight`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/WeightedSpaces.lean#L139-L140); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.weightSupportData`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/WeightedSpaces.lean#L147-L148).
:::

A weight is lower semicontinuous, and the restriction of a finite weight to a subspace is a finite weight on it.

:::{prf:remark} Remark 3.3 of {cite}`CodenottiLupiniMilizia2026`
:label: rem-fmr-weight-sequences

It suffices to require the inequality for sequences all of whose accumulation points are limits. Given an arbitrary sequence with finite lower limit $q$ of the weights, pass to a subsequence on which the weight is constantly $q$, and then, using a countable basis and a diagonal argument, to a further subsequence for which, for each basic open set, either all terms or no terms lie in it. Every accumulation point of this subsequence is a limit, and every limit of the original sequence is still a limit of it.
:::

:::{prf:definition} Preliminary spaces, Definition 3.4 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-preliminary-space

A *preliminary space* is a Fell space $X$ with a fully supported finite weight $w_X$. Open and closed subsets of a preliminary space are preliminary spaces with the subspace topology and the restricted weight.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.PreliminarySpace`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/WeightedSpaces.lean#L152-L155).
:::

:::{prf:lemma} Lemma 2.2 of {cite}`LupiniPreliminary2026`
:label: lem-fmr-locally-constant-polish

If $X$ is a preliminary space whose weight is locally constant, then $X$ is Polish.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.polish_of_locallyConstant`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/WeightedSpaces.lean#L198-L227).
:::

:::{prf:proof}

Since $w_X$ is locally constant and positive, the weight inequality shows that every sequence in $X$ has at most one limit. A second countable space with this property is Hausdorff, and a second countable, locally compact Hausdorff space is Polish.
:::

:::{prf:definition} Derivatives and strata, Section 3.1 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-derivatives

Let $X$ be a preliminary space. For a subspace $Y\subseteq X$, write $w_Y$ for the restriction of the weight to $Y$ and $Y_{\mathrm{lc}}$ for the set of points of $Y$ at which $w_Y$ is locally constant. The *derivatives* of $X$ are defined by transfinite recursion:

$$
\partial_0X=X,\qquad \partial_{\alpha+1}X=\partial_\alpha X\setminus(\partial_\alpha X)_{\mathrm{lc}},\qquad \partial_\lambda X=\bigcap_{\alpha<\lambda}\partial_\alpha X\ \text{ for limit ordinals }\lambda.
$$

The *strata* are $\sigma_\alpha X=\partial_\alpha X\setminus\partial_{\alpha+1}X=(\partial_\alpha X)_{\mathrm{lc}}$.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.localConstancyLocus`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Derivatives.lean#L36-L38); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.weightDerivative`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Derivatives.lean#L60-L63); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.weightStratum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Derivatives.lean#L69-L71).
:::

:::{prf:lemma} Section 3.1 of {cite}`CodenottiLupiniMilizia2026`
:label: lem-fmr-derivative-exhaustion

Let $X$ be a preliminary space. The derivatives $\partial_\alpha X$ form a descending chain of closed subsets; whenever $\partial_\alpha X$ is nonempty, $(\partial_\alpha X)_{\mathrm{lc}}$ is a nonempty open subset of it; every stratum is Polish; and $\partial_\alpha X=\emptyset$ for some countable ordinal $\alpha$ (Lemma 2.3 of {cite}`LupiniPreliminary2026`).

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.weightDerivative_antitone`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Derivatives.lean#L306-L307); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.preliminary_derivative_closed_locus`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Derivatives.lean#L648-L655); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.preliminary_stratum_polish`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Derivatives.lean#L513-L591); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.preliminary_derivative_exhausts`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Derivatives.lean#L348-L442).
:::

:::{prf:proof}

If $Y=\partial_\alpha X$ is nonempty, the closed sets $\{w_Y\leq n\}$ cover the Baire space $Y$, so one of them contains a nonempty relatively open set $V$. If $m$ is the maximum of $w_Y$ on $V$, lower semicontinuity makes $V\cap\{w_Y>m-1\}$ a nonempty relatively open set on which the weight is constant, so $Y_{\mathrm{lc}}$ is a nonempty open subset of $Y$. The strata, being locally closed with locally constant weight, are Polish by {prf:ref}`lem-fmr-locally-constant-polish`. Finally, whenever $\partial_\alpha X$ is nonempty choose, from a fixed countable basis, an open set $B_\alpha$ meeting $\partial_\alpha X$ but not $\partial_{\alpha+1}X$. If $\alpha<\beta$, then $B_\alpha$ misses $\partial_\beta X$ while $B_\beta$ meets it, so the sets $B_\alpha$ are distinct, and only countably many derivatives are nonempty.
:::

:::{prf:definition} Order and rank, Definition 3.5 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-order-rank

Let $X$ be a preliminary space. The *order* $o_X(x)$ of a point $x\in X$ is the ordinal $\alpha$ with $x\in\sigma_\alpha X$, and its *rank* is $r_X(x)=\omega\, o_X(x)+w_X(x)$, where $\omega$ is the least infinite ordinal and multiplication is on the left. The *order* $o(X)$ of $X$ is the least $\alpha$ with $\partial_\alpha X=\emptyset$, equivalently the least ordinal greater than every $o_X(x)$, and the *rank* of $X$ is $r(X)=\sup\{r_X(x): x\in X\}$.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.orderRankData`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Derivatives.lean#L291-L293).
:::

Orders and ranks are countable ordinals, and they are nonzero unless $X$ is empty. If $o(X)$ is a limit ordinal, then $r(X)=\omega\,o(X)$; if $o(X)=\beta+1$, then $r(X)=\omega\beta+\sup\{n<\omega:\sigma_\beta X\cap\{w_X=n\}\neq\emptyset\}$.

:::{prf:lemma} Lemma 3.6 of {cite}`CodenottiLupiniMilizia2026`
:label: lem-fmr-rank-order-bounds

Let $X$ be a preliminary space. Then $r(X)\leq\omega\,o(X)$, and if $o(X)=\beta+1$, then $\omega\beta+1\leq r(X)\leq\omega(\beta+1)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.spaceRank_le_omega_order`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/WeightedRanks.lean#L29-L58).
:::

:::{prf:proof}

Every point $x$ has $o_X(x)<o(X)$ and finite weight, so $r_X(x)<\omega(o_X(x)+1)\leq\omega\,o(X)$; taking the supremum gives $r(X)\leq\omega\,o(X)$. If $o(X)=\beta+1$, then $\partial_\beta X$ is nonempty, so the stratum $\sigma_\beta X$ is nonempty by {prf:ref}`lem-fmr-derivative-exhaustion`, and any of its points has rank at least $\omega\beta+1$, because the weight is positive.
:::

:::{prf:lemma} Lemma 3.7 of {cite}`CodenottiLupiniMilizia2026`
:label: lem-fmr-open-restriction

Let $X$ be a preliminary space and $U\subseteq X$ an open subset, a preliminary space with the restricted weight. Then $\partial_\alpha U=U\cap\partial_\alpha X$ and $\sigma_\alpha U=U\cap\sigma_\alpha X$ for every ordinal $\alpha$. In particular, $o_U(u)=o_X(u)$ and $r_U(u)=r_X(u)$ for every $u\in U$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.openRestriction`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/OpenRestriction.lean#L137-L155).
:::

:::{prf:proof}

This is proved by transfinite induction on $\alpha$: local constancy of the weight at a point of $U\cap\partial_\alpha X$ can be tested in neighbourhoods contained in the open set $U$, which gives the successor step, and intersections commute with $U\cap{-}$ at limit stages.
:::

:::{prf:remark} Remark 3.8 of {cite}`CodenottiLupiniMilizia2026`
:label: rem-fmr-fell-subspace

If $X$ is a preliminary space and $Y\subseteq X$ is a subspace that is itself a Fell space, hence a preliminary space with the restricted weight, then $\partial_\alpha Y\subseteq\partial_\alpha X$ for every ordinal $\alpha$; in particular $r(Y)\leq r(X)$.
:::

:::{prf:lemma} Lemma 3.9 of {cite}`CodenottiLupiniMilizia2026`
:label: lem-fmr-neighbourhood-realises

Let $X$ be a preliminary space and $x\in X$. There is an open neighbourhood $U$ of $x$ with $r_X(x)=r(U)$, where $U$ carries the restricted weight.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_open_rank_eq_pointRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/WeightedRanks.lean#L64-L95).
:::

:::{prf:proof}

Let $\alpha=o_X(x)$ and $n=w_X(x)$. Then $x\in\sigma_\alpha X=(\partial_\alpha X)_{\mathrm{lc}}$, which is open in $\partial_\alpha X$, so $x$ has an open neighbourhood $U$ in $X$ with $U\cap\partial_\alpha X\subseteq\sigma_\alpha X\cap\{w_X=n\}$. By {prf:ref}`lem-fmr-open-restriction`, every point of $U$ has order at most $\alpha$ in $U$, and the points of order $\alpha$ have weight $n$; hence $r(U)\leq r_X(x)$. Conversely, $r_X(x)=r_U(x)\leq r(U)$ by the same lemma.
:::

:::{prf:lemma} Lemma 3.10 of {cite}`CodenottiLupiniMilizia2026`
:label: lem-fmr-finite-weight

Let $X$ be a preliminary space whose weight takes values in a finite set $\{v_1<v_2<\dots<v_N\}\subseteq\mathbb{N}$. Then $o(X)\leq N$ and $r(X)\leq\omega(N-1)+v_1$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.finiteWeight_rank_bounds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/FiniteWeights.lean#L122-L165).
:::

:::{prf:proof}

By lower semicontinuity of the weight, for every subspace $Y\subseteq X$ the set $Y_{\mathrm{lc}}$ contains the points of maximal weight in $Y$. Applying this to $Y=\partial_iX$ for $i=0,1,\dots$ shows that $\partial_NX=\emptyset$ and that $\partial_{N-1}X$ is either empty or consists of points of weight $v_1$. Both assertions follow.
:::

:::{prf:lemma} Lemma 3.11 of {cite}`CodenottiLupiniMilizia2026`
:label: lem-fmr-disjoint-open

Let $X$ be a preliminary space that is the disjoint union of open subsets on each of which $w_X$ takes at most $N$ values. Then $o(X)\leq N$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.disjointOpen_order_bound`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/FiniteWeights.lean#L171-L200).
:::

:::{prf:proof}

By {prf:ref}`lem-fmr-open-restriction`, it suffices to show that each open set $Y$ of the partition has order at most $N$, and this is {prf:ref}`lem-fmr-finite-weight`.
:::

(sec-fmr-cstar-ranks)=
## Pedersen and Fell ranks of C*-algebras

The dual of a separable Type I C*-algebra is a Fell space, and it carries two kinds of weights: the dimension of representations, when they are all finite dimensional, and the rank of the image of a fixed positive element. The first gives the Pedersen rank, a global invariant; the second, used near one point at a time and optimised over positive elements, gives the Fell rank. A reduction to weight one at the given point shows that pointwise Fell ranks are always successor ordinals of the form $\omega\alpha+1$.

:::{prf:lemma} Section 3 of {cite}`LupiniPreliminary2026`
:label: lem-fmr-primitive-dual-fell

For every separable C*-algebra $A$, the primitive dual $\operatorname{Prim}(A)$ is a Fell space. If $A$ is moreover Type I, then $\widehat A\to\operatorname{Prim}(A)$ is a homeomorphism, and $\widehat A$ is a Fell space.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.primitiveDualFellSpace_holds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/CitedPrimitiveDual.lean#L49-L55).
:::

:::{prf:proof}

These are {prf:ref}`cor-prm-fell-space` and {prf:ref}`thm-prm-type-one`.
:::

The space $\operatorname{Prim}(A)$ is $T_0$, second countable and locally compact by (II.6.5.6 and II.6.5.7 of {cite}`Blackadar2006`); it is hereditarily Baire because each closed subset is homeomorphic to $\operatorname{Prim}(A/I)$ for a closed ideal $I$ (II.6.5.4 of {cite}`Blackadar2006`), and primitive duals are Baire spaces (II.6.5.14 of {cite}`Blackadar2006`).

:::{prf:lemma} Theorem 2.4 and Corollary 2.5 of {cite}`ArchboldSomerset1993`
:label: lem-fmr-weight-inequalities

Let $A$ be a separable C*-algebra.

1. If $A$ is preliminary, the function $[\pi]\mapsto\dim(\pi)$ is a weight on $\widehat A$.
1. If $A$ is Type I, then for every positive element $a\in A_+$ the function $[\pi]\mapsto\operatorname{rank}(\pi(a))=\dim\bigl(\overline{\pi(a)H_\pi}\bigr)$ is a weight on $\widehat A$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.naturalAlgebraDimension_weight_inequality`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/AlgebraWeights.lean#L361-L388); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.positiveElementWeight_weight_inequality`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/AlgebraWeights.lean#L398-L407).
:::

:::{prf:proof}

Both statements are contained in {prf:ref}`cor-tre-weights`, which holds for every separable C*-algebra.
:::

The derivation of both inequalities from the trace and dimension estimates of Archbold and Somerset is (Proposition 3.1 of {cite}`LupiniPreliminary2026`).

:::{prf:definition} Pedersen weight, Definition 3.12 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-pedersen-weight

Let $A$ be a separable preliminary C*-algebra. The *Pedersen weight* of $A$ is the function $w_A\colon\widehat A\to\mathbb{N}$, $w_A([\pi])=\dim(\pi)$. It is a fully supported finite weight on the Fell space $\widehat A$, which makes $\widehat A$ a preliminary space.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.pedersenWeight`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/AlgebraWeights.lean#L122-L125).
:::

:::{prf:definition} Pedersen length and rank, Definition 3.13 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-pedersen-rank

Let $A$ be a separable preliminary C*-algebra, and give $\widehat A$ its Pedersen weight. The *Pedersen length* and the *Pedersen rank* of $A$ are $\ell_P(A)=o(\widehat A)$ and $\operatorname{rk}_P(A)=r(\widehat A)$; at a point $t\in\widehat A$ they are $\ell_P(t,A)=o_{\widehat A}(t)$ and $\operatorname{rk}_P(t,A)=r_{\widehat A}(t)$.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.algebraPedersenData`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/AlgebraWeights.lean#L131-L133).
:::

:::{prf:definition} Weight of a positive element, Definition 3.14 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-positive-element-weight

Let $A$ be a separable Type I C*-algebra. For a positive element $a\in A_+$, the function $w_a\colon\widehat A\to\mathbb{N}\cup\{\infty\}$, $w_a([\pi])=\operatorname{rank}(\pi(a))=\dim\bigl(\overline{\pi(a)H_\pi}\bigr)$, is a weight on $\widehat A$.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.positiveElementWeight`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/AlgebraWeights.lean#L147-L149).
:::

:::{prf:definition} Positive local sections, Definition 3.15 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-positive-local-section

Let $A$ be a separable Type I C*-algebra and $t\in\widehat A$. A *positive local section* around $t$ is a pair $(U,a)$ of an open neighbourhood $U$ of $t$ in $\widehat A$ and a positive element $a\in A_+$ such that the restriction of $w_a$ to $U$ is a fully supported finite weight, that is, $0<w_a<\infty$ on $U$. Its rank $r(U,a)$ and order $o(U,a)$ are those of the preliminary space $U$ with the weight $w_a$, and $o_{(U,a)}(t)$ denotes the order of $t$ in this space.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.PositiveLocalSection`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Sections.lean#L25-L33); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.localSectionOrderRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Sections.lean#L59-L60).
:::

:::{prf:definition} Fell rank, Definition 3.16 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-fell-rank

Let $A$ be a separable Type I C*-algebra. The *Fell rank* of $A$ at $t\in\widehat A$ is

$$
\operatorname{rk}_F(t,A)=\inf\{r(U,a): (U,a)\text{ a positive local section around }t\},
$$

with $\operatorname{rk}_F(t,A)=\infty$ if there is no positive local section around $t$; here $\infty$ is an additional symbol, not an ordinal. The *Fell rank* of $A$ is $\operatorname{rk}_F(A)=\sup\{\operatorname{rk}_F(t,A): t\in\widehat A\}$, with $\operatorname{rk}_F(A)=\infty$ if $\operatorname{rk}_F(t,A)=\infty$ for some $t$.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.pointFellRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Sections.lean#L93-L96); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.algebraFellRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Sections.lean#L101-L105); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.fellRankData`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Sections.lean#L111-L112).
:::

:::{prf:definition} Ranks of groups, Sections 3.2 and 3.3 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-group-ranks

Let $G$ be a second countable locally compact group and $A=C^*(G)$, a separable C*-algebra, and identify $\widehat G$ with $\widehat A$. If $G$ is a Moore group, then $A$ is preliminary, $\widehat G$ is a preliminary space with the *dimension weight* $w_G([\pi])=\dim(\pi)$, and

$$
\ell_P(G)=o(\widehat G),\qquad \operatorname{rk}_P(G)=r(\widehat G),\qquad \ell_P(t,G)=o_{\widehat G}(t),\qquad \operatorname{rk}_P(t,G)=r_{\widehat G}(t)
$$

for $t\in\widehat G$. If $G$ is Type I, its Fell ranks are $\operatorname{rk}_F(t,G)=\operatorname{rk}_F(t,A)$ and $\operatorname{rk}_F(G)=\operatorname{rk}_F(A)$.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.groupPedersenData`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/GroupRanks.lean#L31-L32); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.groupFellRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/GroupRanks.lean#L157-L158).
:::

:::{prf:lemma} Lemma 3.17 of {cite}`CodenottiLupiniMilizia2026`
:label: lem-fmr-fell-rank-at-point

Let $A$ be a separable Type I C*-algebra and $t\in\widehat A$. Then

$$
\operatorname{rk}_F(t,A)=\inf\{\omega\,o_{(U,a)}(t)+w_a(t): (U,a)\text{ a positive local section around }t\}.
$$

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.fellRank_eq_inf_pointSectionRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/SectionComparison.lean#L141-L158).
:::

:::{prf:proof}

Since $r(U,a)\geq\omega\,o_{(U,a)}(t)+w_a(t)$ for every positive local section, the left-hand side is at least the right-hand side. Conversely, if $(V,a)$ is a positive local section around $t$, {prf:ref}`lem-fmr-neighbourhood-realises` gives an open neighbourhood $U\subseteq V$ of $t$ with $r(U,a)=\omega\,o_{(U,a)}(t)+w_a(t)$, and $o_{(U,a)}(t)=o_{(V,a)}(t)$ by {prf:ref}`lem-fmr-open-restriction`; so $(U,a)$ is a positive local section of rank $\omega\,o_{(V,a)}(t)+w_a(t)$.
:::

A positive local section is the dual of a C*-algebra with its Pedersen weight. The proof uses the following standard facts on hereditary subalgebras and ideals.

:::{prf:lemma} II.3.4.2 of {cite}`Blackadar2006`
:label: lem-fmr-hereditary-generated

For a positive element $a$ of a C*-algebra $A$, the closure $\overline{aAa}$ is the smallest hereditary C*-subalgebra of $A$ containing $a$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.blackadarHereditaryGeneratedStatement`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/CitedHereditary.lean#L83-L92); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.isHereditary_hereditarySubalgebra`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/HereditaryIdeals.lean#L45-L54); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.hereditarySubalgebra_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/HereditaryIdeals.lean#L67-L106).
:::

:::{prf:proof}

This is {prf:ref}`thm-her-generated`.
:::

:::{prf:lemma} II.5.3.5 of {cite}`Blackadar2006`
:label: lem-fmr-hereditary-ideals

Let $B$ be a hereditary C*-subalgebra of a C*-algebra $A$, and $J_B$ the closed ideal of $A$ generated by $B$. Then $I\mapsto I\cap B$ is a bijection from the closed ideals of $A$ contained in $J_B$ onto the closed ideals of $B$, whose inverse sends a closed ideal of $B$ to the closed ideal of $A$ that it generates.

Formalised in part in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.blackadarHereditaryIdealCorrespondenceStatement`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/CitedHereditary.lean#L98-L109); Formalised in part in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_hereditaryIdealEquiv`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/HereditaryIdeals.lean#L313-L369).
:::

:::{prf:proof}

This is {prf:ref}`thm-her-ideals`.
:::

:::{prf:lemma} II.6.5.3 of {cite}`Blackadar2006`
:label: lem-fmr-ideals-open-sets

Every closed ideal $I$ of a C*-algebra $A$ is the intersection of the kernels of the irreducible representations of $A$ that vanish on $I$. Consequently, $I\mapsto\{[\pi]\in\widehat A:\pi(I)\neq0\}$ is a bijection from the closed ideals of $A$ onto the open subsets of $\widehat A$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.blackadarClosedIdealHullKernelStatement`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/CitedHereditary.lean#L116-L121); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.idealOfSet_idealOpenSet_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/LiminaryCharacterization20261113/Helpers/SpectrumFellSpace.lean#L54-L69); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.idealOpenSet_idealOfSet_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/LiminaryCharacterization20261113/Helpers/IdealOpenSets.lean#L144-L150).
:::

:::{prf:proof}

This is {prf:ref}`thm-prm-ideals-open-sets`(a) and (b).
:::

:::{prf:lemma} Theorem 5.5.2 of {cite}`Murphy1990`
:label: lem-fmr-hereditary-representation

Let $B$ be a hereditary C*-subalgebra of a C*-algebra $A$ and $\pi$ an irreducible representation of $A$. Then $\pi(B)H_\pi$ is a closed subspace of $H_\pi$, and if $\pi(B)\neq0$ the representation $b\mapsto\pi(b)|_{\pi(B)H_\pi}$ of $B$ is irreducible.

Formalised in part in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.murphyHereditaryRepresentationStatement`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/CitedHereditary.lean#L145-L159); Formalised in part in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.compressedAction_irreducible`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/HereditaryRepresentations.lean#L161-L175).
:::

:::{prf:proof}

That $\pi(B)H_\pi$ is closed follows from the factorisation theorem of Cohen and Hewitt; see {prf:ref}`rem-her-closed-span`, which also gives a direct argument when the operators have finite rank, the only case used below. The irreducibility is {prf:ref}`thm-her-restriction`.
:::

:::{prf:lemma} Theorem 5.5.5 of {cite}`Murphy1990`
:label: lem-fmr-hereditary-dual

Let $B$ be a hereditary C*-subalgebra of a C*-algebra $A$ and $I$ the closed ideal of $A$ generated by $B$. Sending the class of $\pi$ to the class of $b\mapsto\pi(b)|_{\pi(B)H_\pi}$ is a homeomorphism from the open set $\{[\pi]\in\widehat A:\pi(I)\neq0\}$ onto $\widehat B$.

Formalised in part in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.murphyHereditaryDualStatement`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/CitedHereditary.lean#L127-L140).
:::

:::{prf:proof}

This is {prf:ref}`thm-her-dual`.
:::

:::{prf:lemma} Lemma 3.18 of {cite}`CodenottiLupiniMilizia2026`
:label: lem-fmr-hereditary-section

Let $A$ be a separable Type I C*-algebra and $(U,a)$ a positive local section. Let $I$ be the closed ideal of $A$ corresponding to the open set $U\subseteq\widehat A\cong\operatorname{Prim}(A)$, and $B=I\cap\overline{aAa}$. Then $\widehat B$ is homeomorphic to $U$, and the Pedersen weight $w_B$ corresponds to the restriction of $w_a$ to $U$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.sectionSubalgebra_weightedDual`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/SectionComparison.lean#L413-L652).
:::

The lemma is (Lemma 3.3 of {cite}`LupiniPreliminary2026`); version 3 of the preprint cites it there, and the argument below is the one written out in its source.

:::{prf:proof}

By {prf:ref}`lem-fmr-hereditary-generated`, $\overline{aAa}$ is the hereditary C*-subalgebra generated by $a$; let $J_a$ be the closed ideal of $A$ generated by $a$. An irreducible representation vanishing on $a$ defines a point outside $U$, hence vanishes on $I$, so $I\subseteq J_a$ by {prf:ref}`lem-fmr-ideals-open-sets`. Under the correspondence of {prf:ref}`lem-fmr-hereditary-ideals`, $I$ corresponds to $I\cap\overline{aAa}=B$, so $I$ is the closed ideal of $A$ generated by the hereditary subalgebra $B$ of $A$. By {prf:ref}`lem-fmr-hereditary-dual`, $\widehat B$ is homeomorphic to $U$, the class of $\pi$ corresponding to that of $b\mapsto\pi(b)|_{\pi(B)H_\pi}$, where $\pi(B)H_\pi$ is closed by {prf:ref}`lem-fmr-hereditary-representation`. It remains to show that $\pi(B)H_\pi=\overline{\pi(a)H_\pi}$ for $[\pi]\in U$. Every element of $B$ is a norm limit of elements $axa$ with $x\in A$, so $\pi(B)H_\pi\subseteq\overline{\pi(a)H_\pi}$. Conversely, let $(\lambda_n)$ be an approximate unit of $I$. Since $[\pi]\in U$, the restriction of the irreducible representation $\pi$ to $I$ is nonzero, hence nondegenerate, so $\pi(\lambda_n)\to1$ strongly and $\pi(a\lambda_na)\xi\to\pi(a^2)\xi$ for every $\xi\in H_\pi$. As $\pi(B)H_\pi$ is closed, it contains $\overline{\pi(a^2)H_\pi}=\overline{\pi(a)H_\pi}$.
:::

:::{prf:remark} Remark 3.19 of {cite}`CodenottiLupiniMilizia2026`
:label: rem-fmr-subalgebra-weight

Let $B$ be as in {prf:ref}`lem-fmr-hereditary-section` and $b\in B_+\subseteq A_+$. The weight of $b$ on $\widehat B\cong U$ is the restriction of its weight on $\widehat A$, because $\overline{\pi(b)H_\pi}=\overline{\pi(b)\pi(B)H_\pi}$ for every $[\pi]\in U$.
:::

The estimate for Fell ranks replaces a positive local section by one of weight one at the given point. It uses three more standard facts: Fell's description of homogeneous C*-algebras, strictly positive elements, and positive lifts.

:::{prf:lemma} Theorem 3.2 of {cite}`Fell1961`
:label: lem-fmr-fell-homogeneous

Let $B$ be a separable C*-algebra, $n\geq1$, and $W\subseteq\widehat B$ an open set on which all irreducible representations have dimension $n$. Every point of $W$ has an open neighbourhood $V\subseteq W$ whose corresponding closed ideal of $B$ is isomorphic to $C_0(V,M_n(\mathbb{C}))$, the irreducible representations of the ideal corresponding to evaluations at points of $V$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_locallyTrivial_ideal`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/HomogeneousLocalForm.lean#L82-L181); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.fellDerivativeHomogeneousLocalForm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/FellHomogeneousDerivativeReading.lean#L68-L73).
:::

:::{prf:proof}

This is {prf:ref}`cor-hom-open-set`, together with the last statement of {prf:ref}`thm-hom-local-triviality`.
:::

:::{prf:lemma} 3.10.5 and 3.10.6 of {cite}`Pedersen2018`
:label: lem-fmr-strictly-positive

Let $J$ be a closed ideal of a separable C*-algebra $A$. There is a positive element $j\in J$ that is *strictly positive* in $J$, that is, the hereditary C*-subalgebra generated by $j$ is $J$; if $J=0$, then $j=0$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.strictlyPositiveInIdeal_exists`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/SectionEstimate.lean#L369-L384).
:::

:::{prf:proof}

This is {prf:ref}`thm-her-strictly-positive`(b).
:::

:::{prf:lemma} II.5.1.5 of {cite}`Blackadar2006`
:label: lem-fmr-positive-lift

Let $J$ be a closed ideal of a C*-algebra $B$. Every positive element of $B/J$ is the image of a positive element of $B$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.blackadarQuotientPositiveLift`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/PositiveLifts.lean#L38-L46).
:::

:::{prf:lemma} Lemma 3.20 of {cite}`CodenottiLupiniMilizia2026`
:label: lem-fmr-rank-one-reduction

Let $A$ be a separable Type I C*-algebra, $t\in\widehat A$ and $(U,a)$ a positive local section around $t$. Then $\operatorname{rk}_F(t,A)\leq\omega\,o_{(U,a)}(t)+1$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.fellRank_le_omega_sectionOrder_add_one`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/SectionEstimate.lean#L1375-L1617).
:::

The lemma is (Lemma 4.7 of {cite}`LupiniPreliminary2026`); as for {prf:ref}`lem-fmr-hereditary-section`, the argument below is the one written out in the source of the preprint.

:::{prf:proof}

Let $B$ be the subalgebra of {prf:ref}`lem-fmr-hereditary-section`, so that $U\cong\widehat B$, with the Pedersen weight $w_B$ equal to the restriction of $w_a$. By {prf:ref}`rem-fmr-subalgebra-weight` it suffices to find $b\in B_+$ and a positive local section $(U_b,b)$ around $t$ in $\widehat B$ with $r(U_b,b)\leq\omega\alpha+1$, where $\alpha=o_{(U,a)}(t)$, so that $t\in(\partial_\alpha U)_{\mathrm{lc}}$.

Let $J$ be the closed ideal of $B$ corresponding to the closed set $\partial_\alpha U$ ({prf:ref}`lem-fmr-ideals-open-sets`), so that $\partial_\alpha U\cong\widehat{B/J}$. The point $t$ has an open neighbourhood in $\partial_\alpha U$ on which $w_B$ is constant, equal to $n=w_B(t)$. By {prf:ref}`lem-fmr-fell-homogeneous`, $t$ has an open neighbourhood $V\subseteq\partial_\alpha U$ whose corresponding closed ideal $K$ of $B/J$ is isomorphic to $C_0(V,M_n(\mathbb{C}))$. Let $p\in K$ be a rank-one projection of $M_n(\mathbb{C})$ multiplied by a nonnegative function in $C_0(V)$ that does not vanish at $t$. Then $p\in(B/J)_+$ has rank one at $t$ and rank at most one at every point of $\partial_\alpha U$. Let $c\in B_+$ be a positive lift of $p$ ({prf:ref}`lem-fmr-positive-lift`), let $j\in J_+$ be strictly positive in $J$ ({prf:ref}`lem-fmr-strictly-positive`), and put $b=c+j\in B_+$. Then $w_b=w_B$ on $U\setminus\partial_\alpha U\cong\widehat J$, while $w_b\leq1$ on $\partial_\alpha U\cong\widehat{B/J}$ and $w_b(t)=1$.

Let $U_b=U\setminus\{w_b=0\}$, an open neighbourhood of $t$ on which $w_b$ is a fully supported finite weight. Applying {prf:ref}`lem-fmr-open-restriction` to the open subset $U\setminus\partial_\alpha U$ of $U$, on which $w_b$ and $w_B$ agree, gives $\partial_\alpha U_b\subseteq\partial_\alpha U$, and $w_b$ is constantly $1$ on $\partial_\alpha U_b$ when it is nonempty. Therefore $r(U_b,b)\leq\omega\alpha+1$.
:::

:::{prf:corollary} Corollary 3.21 of {cite}`CodenottiLupiniMilizia2026`
:label: cor-fmr-fell-rank-form

Let $A$ be a separable Type I C*-algebra and $t\in\widehat A$ a point that admits positive local sections. Then $\operatorname{rk}_F(t,A)=\omega\alpha+1$ for some ordinal $\alpha$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.fellRank_eq_omega_mul_add_one`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/T2.lean#L23-L76).
:::

The corollary is (Corollary 4.8 of {cite}`LupiniPreliminary2026`).

:::{prf:proof}

By {prf:ref}`lem-fmr-fell-rank-at-point` and {prf:ref}`lem-fmr-rank-one-reduction`, $\operatorname{rk}_F(t,A)$ is the minimum of a nonempty set of ordinals of the form $\omega\beta+1$, namely the ordinals $\omega\,o_{(U,a)}(t)+1$ for positive local sections $(U,a)$ around $t$.
:::

(sec-fmr-pedersen-bound)=
## An upper bound for the Pedersen rank

The Pedersen rank of a second countable Moore group is less than $\omega^2$. Robertson's theorem gives a closed normal subgroup $H$ of finite index whose commutator subgroup has compact closure; by Pahor's theorem, the dimension is locally constant on $\widehat H$; and finite-index reciprocity allows only $[G:H]$ dimensions over each piece of $\widehat H$. The dimension derivative of $\widehat G$ therefore stops after finitely many steps, although the dimensions of irreducible representations of $G$ need not be bounded.

:::{prf:theorem} Robertson's theorem, Theorem 1 of {cite}`Robertson1969`
:label: thm-fmr-robertson

A locally compact group $G$ is a Moore group if and only if it has a characteristic subgroup $H$ of finite index that admits a continuous injective homomorphism into a compact group and whose commutator subgroup $[H,H]$ has compact closure in $H$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.robertsonStatement`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/T4.lean#L26-L36); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Topology.isMoore_iff_exists_characteristic_finiteIndex`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/PedersenFellMooreRanksAThmRobertson/MooreGroups.lean#L467-L480).
:::

This is (Theorem 4.2 of {cite}`CodenottiLupiniMilizia2026`).

:::{prf:proof}

This is {prf:ref}`thm-rob-robertson`.
:::

:::{prf:lemma} Proposition 2.1 of {cite}`Moore1972`
:label: lem-fmr-moore-finite-index

Let $H$ be an open subgroup of finite index of a locally compact group $G$. Then $G$ is a Moore group if and only if $H$ is a Moore group.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.moore_openFiniteIndex_iff_source`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/MooreFiniteIndexCharacterization.lean#L41-L46).
:::

:::{prf:proof}

This is {prf:ref}`thm-mfi-moore`.
:::

:::{prf:theorem} Pahor's theorem, Corollary 4 of {cite}`Pahor1993`
:label: thm-fmr-pahor

Let $H$ be a second countable locally compact Type I group with a compact normal subgroup $K$ such that $H/K$ is Abelian. Then $\widehat H$ is the disjoint union of open subsets on each of which the dimension of representations is constant; equivalently, $C^*(H)$ is a $c_0$-direct sum of homogeneous C*-algebras.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.pahorFullC0Statement_holds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/PahorTheorem.lean#L61-L61); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.pahor_c0_iff_open_partition`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/PahorTheorem.lean#L81-L85); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.pahorStatement`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/T5.lean#L25-L32).
:::

:::{prf:proof}

The partition and the decomposition are given by {prf:ref}`thm-cba-pahor`. As both exist, they are equivalent under the hypotheses on $H$.
:::

This is (Theorem 4.3 of {cite}`CodenottiLupiniMilizia2026`). The proof of the bound also uses the continuity of restriction for weak containment of arbitrary, not necessarily irreducible, representations.

:::{prf:lemma} Proposition F.3.4 of {cite}`BekkaHarpeValette2008`
:label: lem-fmr-restriction-weak-containment

Let $H$ be a closed subgroup of a locally compact group $G$. If a unitary representation $\pi$ of $G$ is weakly contained in a set $\mathcal{S}$ of unitary representations of $G$, then $\pi|_H$ is weakly contained in $\{\sigma|_H:\sigma\in\mathcal{S}\}$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.restrictionWeakContainment_preserved_by_family`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Restriction.lean#L162-L189).
:::

:::{prf:proof}

This is {prf:ref}`thm-wkc-restriction`.
:::

:::{prf:lemma} Lemma 4.4 of {cite}`CodenottiLupiniMilizia2026`
:label: lem-fmr-restriction-closed

Let $H$ be a closed subgroup of a locally compact group $G$ and $X\subseteq\widehat H$. Then

$$
Y=\{[\pi]\in\widehat G:\pi|_H\text{ is weakly contained in }X\}
$$

is a closed subset of $\widehat G$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.restrictionWeakContainment_isClosed`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Restriction.lean#L196-L226).
:::

:::{prf:proof}

Let $[\pi]$ be in the closure of $Y$, so that $\pi$ is weakly contained in a set of representatives of $Y$. By {prf:ref}`lem-fmr-restriction-weak-containment`, $\pi|_H$ is weakly contained in $\{\rho|_H:[\rho]\in Y\}$. Each $\rho|_H$ with $[\rho]\in Y$ is weakly contained in $X$, so, weak containment being transitive, $\pi|_H$ is weakly contained in $X$ and $[\pi]\in Y$.
:::

:::{prf:theorem} Theorem 4.5 of {cite}`CodenottiLupiniMilizia2026`
:label: thm-fmr-pedersen-length-bound

Let $G$ be a second countable Moore group. Then $\ell_P(G)<\omega$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.pedersenLength_lt_omega`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/T6.lean#L1539-L1816).
:::

:::{prf:proof}

Let $H$ be the characteristic, hence normal, subgroup given by {prf:ref}`thm-fmr-robertson`. Replacing $H$ by its closure, we may assume that $H$ is closed; it is then open, being of finite index, and $[H,H]$ still has compact closure. By {prf:ref}`lem-fmr-moore-finite-index`, $H$ is a Moore group, hence Type I by {prf:ref}`lem-fmr-preliminary-liminal`, and $K=\overline{[H,H]}$ satisfies the hypotheses of {prf:ref}`thm-fmr-pahor`. Therefore $\widehat H=\bigsqcup_{i\geq1}X_i$, where $X_i$ is the set of classes of irreducible representations of dimension $i$, and each $X_i$ is open and closed. The action of $G$ on $\widehat H$ by conjugation preserves each $X_i$.

For an irreducible representation $\pi$ of $G$, the restriction $\pi|_H$ is a finite sum of irreducible representations of $H$ in a single $G$-orbit, all of the same dimension $i$; put $[\pi]$ in $Y_i$. Then $\widehat G=\bigsqcup_{i\geq1}Y_i$, and $[\pi]\in Y_i$ exactly when $\pi|_H$ is weakly contained in $X_i$: for the nontrivial direction, the irreducible subrepresentations of $\pi|_H$ are then weakly contained in $X_i$, and so belong to it because $X_i$ is closed.

If $[\pi]\in Y_i$ and $\rho$ is an irreducible subrepresentation of $\pi|_H$, then $\dim(\pi)=M\dim(\rho)=Mi$ for some $M\in\mathbb{N}$. By Frobenius reciprocity {cite}`Moore1962`, the induced representation $\mathrm{Ind}_H^G(\rho)$, of dimension $[G:H]\,i$, contains $\pi$, so $M\leq[G:H]$ and $\dim(\pi)\in\{i,2i,\dots,[G:H]\,i\}$. Thus the dimension takes at most $[G:H]$ values on each $Y_i$, and by {prf:ref}`lem-fmr-disjoint-open` it remains to show that each $Y_i$ is open. Its complement is the set of $[\pi]$ such that $\pi|_H$ is weakly contained in $\widehat H\setminus X_i$, which is closed by {prf:ref}`lem-fmr-restriction-closed`.
:::

:::{prf:theorem} Theorem 4.1 of {cite}`CodenottiLupiniMilizia2026`
:label: thm-fmr-pedersen-rank-bound

Let $G$ be a second countable Moore group. Then $\operatorname{rk}_P(G)<\omega^2$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.pedersenRank_lt_omega_sq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/T3.lean#L25-L38).
:::

:::{prf:proof}

By {prf:ref}`lem-fmr-rank-order-bounds`, $\operatorname{rk}_P(G)\leq\omega\,\ell_P(G)$, and $\ell_P(G)<\omega$ by {prf:ref}`thm-fmr-pedersen-length-bound`.
:::

(sec-fmr-fell-constraints)=
## Constraints on the Fell rank

The Fell rank of a separable preliminary C*-algebra is at most its Pedersen rank. For Moore groups more is true: the Fell rank is $\omega M+1$ for an integer $M$, and the Pedersen rank is then at least $\omega M+(M+1)$. The second bound comes from upper multiplicity, which controls the Fell rank at a point and which, for Moore groups, is bounded by the dimension.

:::{prf:proposition} Proposition 5.1 of {cite}`CodenottiLupiniMilizia2026`
:label: prop-fmr-fell-below-pedersen

Let $A$ be a separable preliminary C*-algebra. Then $\operatorname{rk}_F(t,A)\leq\operatorname{rk}_P(t,A)$ for every $t\in\widehat A$, and $\operatorname{rk}_F(A)\leq\operatorname{rk}_P(A)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.fellRank_le_pedersenRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/T7.lean#L42-L186).
:::

This is (Proposition 4.6 of {cite}`LupiniPreliminary2026`).

:::{prf:proof}

By {prf:ref}`lem-fmr-strictly-positive`, applied to the ideal $A$, there is a strictly positive element $h\in A_+$; it satisfies $\operatorname{rank}(\pi(h))=\dim(\pi)$ for every irreducible representation $\pi$, so $w_h=w_A$. Hence $(\widehat A,h)$ is a positive local section around every point, and {prf:ref}`lem-fmr-fell-rank-at-point` gives $\operatorname{rk}_F(t,A)\leq\omega\,o_{\widehat A}(t)+w_A(t)=\operatorname{rk}_P(t,A)$. Taking suprema over $t$ gives the second inequality.
:::

Upper multiplicity was introduced by Archbold, through pure states.

:::{prf:lemma} Lemma 2.1 of {cite}`Archbold1994`
:label: lem-fmr-upper-multiplicity-states

The upper multiplicity $M_U(\pi)\in\{1,2,\dots,\infty\}$ of an irreducible representation $\pi$ of a C*-algebra, defined by Archbold from a pure state associated with $\pi$, does not depend on the choice of that pure state.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.upperMultiplicityOfPureState_eq_of_unitary`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/UpperMultiplicity.lean#L370-L376).
:::

:::{prf:proof}

The definition of the upper multiplicity is {prf:ref}`def-upm-upper-multiplicity`, and the independence is {prf:ref}`thm-upm-independence`.
:::

:::{prf:theorem} Theorem 2.5 of {cite}`ArchboldSomersetSpielberg1997`
:label: thm-fmr-upper-multiplicity

Let $A$ be a C*-algebra, $k$ a positive integer and $[\pi]\in\widehat A$. The following conditions are equivalent:

1. the upper multiplicity of $\pi$ is at most $k$;
1. there are $a\in A_+$ and an open neighbourhood $U$ of $[\pi]$ in $\widehat A$ such that $1\leq\operatorname{rank}(\sigma(a))\leq k$ for every $[\sigma]\in U$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.upperMultiplicityCharacterization_proved`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/T8.lean#L102-L126); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.archboldSomersetSpielberg_theorem_2_5_upperMultiplicity_rank_characterization`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/T8.lean#L41-L56).
:::

This is (Theorem 5.2 of {cite}`CodenottiLupiniMilizia2026`).

:::{prf:proof}

This is the equivalence of the conditions (i) and (iii) of {prf:ref}`thm-upm-ranks`. The Fell topology of $\widehat A$ is the topology used there, whose open sets are given by the closed ideals of $A$.
:::

:::{prf:proposition} Proposition 5.3 of {cite}`CodenottiLupiniMilizia2026`
:label: prop-fmr-multiplicity-fell-bound

Let $A$ be a separable Type I C*-algebra and $t=[\pi]\in\widehat A$. If the upper multiplicity of $\pi$ is a natural number $M$, then $\operatorname{rk}_F(t,A)\leq\omega(M-1)+1$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.fellRank_bound_of_upperMultiplicity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/T9.lean#L107-L121).
:::

:::{prf:proof}

Take $a$ and $U$ as in {prf:ref}`thm-fmr-upper-multiplicity` with $k=M$. Then $(U,a)$ is a positive local section around $t$, and its weight takes values in $\{1,\dots,M\}$, so $r(U,a)\leq\omega(M-1)+1$ by {prf:ref}`lem-fmr-finite-weight`.
:::

:::{prf:corollary} Section 5 of {cite}`CodenottiLupiniMilizia2026`
:label: cor-fmr-fell-rank-moore-form

Let $G$ be a second countable Moore group. Then $\operatorname{rk}_F(G)=\omega M+1$ for some $M\in\mathbb{N}$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.groupFellRank_finite_form`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/ClassificationNecessary.lean#L73-L111).
:::

:::{prf:proof}

By {prf:ref}`prop-fmr-fell-below-pedersen` and {prf:ref}`thm-fmr-pedersen-rank-bound`, $\operatorname{rk}_F(t,G)\leq\operatorname{rk}_P(t,G)\leq\operatorname{rk}_P(G)<\omega^2$ for every $t\in\widehat G$. In particular every point admits positive local sections, so by {prf:ref}`cor-fmr-fell-rank-form` each $\operatorname{rk}_F(t,G)$ is of the form $\omega m_t+1$ with $m_t\in\mathbb{N}$. Since the supremum of these ordinals is less than $\omega^2$, the integers $m_t$ are bounded, and $\operatorname{rk}_F(G)=\omega M+1$ with $M=\max_tm_t$.
:::

The second constraint uses the subgroup of elements with relatively compact conjugacy classes, through which Archbold and Kaniuth compute upper multiplicities.

:::{prf:definition} The subgroup $G_{\mathrm{FC}}$, Section 5 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-fc-subgroup

For a locally compact group $G$, the subgroup $G_{\mathrm{FC}}$ consists of the elements $g\in G$ whose conjugacy class $\{hgh^{-1}:h\in G\}$ has compact closure.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.fellConstraintFCSubgroup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/FCSubgroup.lean#L24-L26).
:::

:::{prf:lemma} proof of Proposition 5.4 of {cite}`CodenottiLupiniMilizia2026`
:label: lem-fmr-fc-subgroup-open

If $G$ is a Moore group, then $G_{\mathrm{FC}}$ is an open subgroup of finite index of $G$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.fcSubgroup_open_finiteIndex_of_isMoore`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/CitedMultiplicity.lean#L46-L139).
:::

The preprint states this following {cite}`ArchboldKaniuth1999`.

:::{prf:proof}

This is {prf:ref}`cor-rob-fc`.
:::

:::{prf:lemma} Theorem 2.1 of {cite}`ArchboldKaniuth1999`
:label: lem-fmr-archbold-kaniuth

Let $G$ be a second countable Moore group, $\pi$ an irreducible unitary representation of $G$ and $\sigma$ an irreducible subrepresentation of $\pi|_{G_{\mathrm{FC}}}$. Then the upper multiplicity of $\pi$ equals the multiplicity of $\pi$ in the induced representation $\mathrm{Ind}_{G_{\mathrm{FC}}}^G\sigma$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.archboldKaniuthMultiplicityStatement`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/ArchboldKaniuth.lean#L376-L414); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.archboldKaniuthMultiplicityStatement_hilbert`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/CitedMultiplicityHilbert.lean#L64-L68).
:::

:::{prf:proof}

This is {prf:ref}`thm-akm-formula`, in which $G$ need not be second countable.
:::

:::{prf:lemma} Frobenius reciprocity, Sections 2 and 4 of {cite}`Moore1962`
:label: lem-fmr-frobenius-bound

Let $G$ be a locally compact group such that $G_{\mathrm{FC}}$ is open and of finite index, $\pi$ a finite-dimensional unitary representation of $G$ and $\sigma$ an irreducible subrepresentation of $\pi|_{G_{\mathrm{FC}}}$. Then the multiplicity of $\pi$ in $\mathrm{Ind}_{G_{\mathrm{FC}}}^G\sigma$, which by Frobenius reciprocity is the multiplicity of $\sigma$ in $\pi|_{G_{\mathrm{FC}}}$, is at most $\dim(\pi)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.mooreFrobeniusMultiplicityBound`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/CitedMultiplicity.lean#L281-L310).
:::

:::{prf:proposition} Proposition 5.4 of {cite}`CodenottiLupiniMilizia2026`
:label: prop-fmr-fell-constraint

Let $G$ be a second countable Moore group with $\operatorname{rk}_F(G)=\omega M+1$. Then $\operatorname{rk}_P(G)\geq\omega M+(M+1)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.pedersenRank_lower_bound_of_fellRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/T10.lean#L141-L293).
:::

:::{prf:proof}

Let $t=[\pi]\in\widehat G$ and let $\sigma$ be an irreducible subrepresentation of $\pi|_{G_{\mathrm{FC}}}$; the subgroup $G_{\mathrm{FC}}$ is open and of finite index by {prf:ref}`lem-fmr-fc-subgroup-open`. By {prf:ref}`lem-fmr-archbold-kaniuth`, the upper multiplicity of $\pi$ is the multiplicity of $\pi$ in $\mathrm{Ind}_{G_{\mathrm{FC}}}^G\sigma$, which is at most $\dim(\pi)$ by {prf:ref}`lem-fmr-frobenius-bound`. {prf:ref}`prop-fmr-multiplicity-fell-bound` then gives

$$
\operatorname{rk}_F(t,G)\leq\omega(\dim(\pi)-1)+1.
$$

Now fix $t=[\pi]$ with $\operatorname{rk}_F(t,G)=\omega M+1$, which exists because the supremum $\operatorname{rk}_F(G)=\omega M+1$ is a successor ordinal. The displayed bound gives $\dim(\pi)\geq M+1$. By {prf:ref}`prop-fmr-fell-below-pedersen`, $\omega M+1\leq\operatorname{rk}_P(t,G)=\omega\,\ell_P(t,G)+\dim(\pi)$, so $\ell_P(t,G)\geq M$ and $\operatorname{rk}_P(t,G)\geq\omega M+\dim(\pi)\geq\omega M+(M+1)$. The conclusion follows, since $\operatorname{rk}_P(G)\geq\operatorname{rk}_P(t,G)$.
:::

(sec-fmr-products-examples)=
## Direct products and examples of Fell rank one

A factor of Fell rank one does not change the Fell rank of a direct product, while Pedersen lengths add pointwise. Together with compact groups and the infinite dihedral group, this gives groups of Fell rank one and every Pedersen rank below $\omega^2$.

:::{prf:lemma} Remark 2.14, Proposition A.1 and Remark A.3 of {cite}`Choi2023`
:label: lem-fmr-product-duals

Let $G$ and $L$ be locally compact groups. Then $C^*(G\times L)$ is canonically isomorphic to $C^*(G)\otimes_{\max}C^*(L)$. If $G$ or $L$ is a Moore group, or is second countable and Type I, then $[\pi\otimes\rho]\mapsto([\pi],[\rho])$ is a homeomorphism $\widehat{G\times L}\cong\widehat G\times\widehat L$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.productDualIdentification`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/ProductsData.lean#L61-L63); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.choi_productGroupAlgebra_exists`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/ProductGroupAlgebraTensor.lean#L122-L145); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.choi_productDual_exists`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/ProductDualTopology.lean#L487-L498).
:::

:::{prf:proof}

These are {prf:ref}`thm-pdp-group-algebra` and {prf:ref}`thm-pdp-dual`. Choi states the second part for every Type I group $G$ or $L$, without a condition of countability. The case stated here contains the products of two Moore groups, to which the lemma is applied below.
:::

:::{prf:lemma} Lemma 6.1 of {cite}`CodenottiLupiniMilizia2026`
:label: lem-fmr-product-fell

Let $G$ and $L$ be second countable Moore groups. Then $\operatorname{rk}_F(G\times L)\geq\operatorname{rk}_F(G)$, and if $\operatorname{rk}_F(L)=1$, then $\operatorname{rk}_F(G\times L)=\operatorname{rk}_F(G)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.fellRank_product`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/ProductFellRank.lean#L96-L142).
:::

:::{prf:proof}

Let $p\colon C^*(G\times L)\cong C^*(G)\otimes_{\max}C^*(L)\to C^*(G)$ be the homomorphism induced by the identity of $C^*(G)$ and the trivial representation $\mathrm{triv}_L$ of $L$ ({prf:ref}`lem-fmr-product-duals`). For $[\pi]\in\widehat G$ and $a\in C^*(G\times L)_+$, we have $p(a)\in C^*(G)_+$ and $\operatorname{rank}((\pi\otimes\mathrm{triv}_L)(a))=\operatorname{rank}(\pi(p(a)))$. Let $(U,a)$ be a positive local section around $([\pi],[\mathrm{triv}_L])$ and $V=\{t\in\widehat G:(t,[\mathrm{triv}_L])\in U\}$. Then $(V,p(a))$ is a positive local section around $[\pi]$, whose weight is that of $w_a$ on $V\times\{[\mathrm{triv}_L]\}\cong V$. By {prf:ref}`rem-fmr-fell-subspace`, $r(U,a)\geq r(V,p(a))\geq\operatorname{rk}_F([\pi],G)$. Hence $\operatorname{rk}_F(([\pi],[\mathrm{triv}_L]),G\times L)\geq\operatorname{rk}_F([\pi],G)$, and the first assertion follows by taking suprema.

Suppose that $\operatorname{rk}_F(L)=1$. Given $([\pi],[\rho])\in\widehat G\times\widehat L$ and a positive local section $(U,a)$ around $[\pi]$, there is a positive local section $(V,b)$ around $[\rho]$ with $r(V,b)=1$, and $(U\times V,a\otimes b)$ is a positive local section around $([\pi],[\rho])$ with weight $(t,s)\mapsto w_a(t)w_b(s)=w_a(t)$. By transfinite induction, $\partial_\alpha(U\times V)=(\partial_\alpha U)\times V$ for every $\alpha$, so $r(U\times V,a\otimes b)=r(U,a)$. Therefore $\operatorname{rk}_F(([\pi],[\rho]),G\times L)\leq\operatorname{rk}_F([\pi],G)\leq\operatorname{rk}_F(G)$.
:::

:::{prf:lemma} Lemma 6.2 of {cite}`CodenottiLupiniMilizia2026`
:label: lem-fmr-product-pedersen

Let $G$ and $L$ be second countable Moore groups. Then, for every $(x,y)\in\widehat G\times\widehat L\cong\widehat{G\times L}$,

$$
\ell_P((x,y),G\times L)=\ell_P(x,G)+\ell_P(y,L).
$$

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.pedersenPointOrder_product`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/ProductPedersenLength.lean#L28-L61).
:::

:::{prf:proof}

Write $X=\widehat G$ and $Y=\widehat L$ with their Pedersen weights. The argument uses only that $X$ and $Y$ are preliminary spaces whose points have finite order ({prf:ref}`thm-fmr-pedersen-length-bound`) and that $X\times Y$ with the weight $w(x,y)=w_X(x)w_Y(y)$ is a preliminary space, namely the dual of $G\times L$. It suffices to prove

$$
\partial_k(X\times Y)=\bigcup_{i+j=k}\partial_iX\times\partial_jY\qquad(k\in\mathbb{N}),
$$

by induction on $k$, the case $k=0$ being trivial. Assuming it for $k$, we must show that $w$ restricted to the right-hand side is locally constant exactly at the points of the sets $\sigma_iX\times\sigma_jY$ with $i+j=k$. If $(x,y)\in\sigma_iX\times\sigma_jY$ with $i+j=k$, then $x$ has an open neighbourhood $U$ on which $w_X$ is constant on $U\cap\partial_iX$, so that $U$ misses $\partial_{i+1}X$, and similarly for a neighbourhood $V$ of $y$; then only $\partial_iX\times\partial_jY$ among the sets on the right-hand side meets $U\times V$, and $w$ is constant on this intersection. If instead $(x,y)\in\sigma_iX\times\sigma_jY$ with $i+j>k$, say with $i>0$, then $(x,y)\in\partial_{i-1}X\times\partial_jY\subseteq\partial_k(X\times Y)$, and the restriction of $w$ to $\partial_{i-1}X\times\partial_jY$ is locally constant only at the points of $\sigma_{i-1}X\times\sigma_jY$. This proves the identity, from which $\sigma_k(X\times Y)=\bigcup_{i+j=k}\sigma_iX\times\sigma_jY$, which is the assertion.
:::

:::{prf:lemma} Theorem 5.2 and Proposition 7.4 of {cite}`Folland1995`
:label: lem-fmr-compact-groups

Every irreducible unitary representation of a compact group is finite dimensional, and the unitary dual of a compact group is discrete.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.compactIrreducible_finiteDimensional`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/CitedCompactGroups.lean#L52-L54); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.compactFullDualDiscreteStatement_holds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/CitedCompactGroups.lean#L106-L107).
:::

:::{prf:proof}

These are {prf:ref}`thm-cpd-finite-dimensional` and {prf:ref}`thm-cpd-discrete`.
:::

:::{prf:proposition} Section 6.2 of {cite}`CodenottiLupiniMilizia2026`
:label: prop-fmr-compact-ranks

Let $G$ be a second countable compact group. Then $\operatorname{rk}_P(G)\leq\omega$ is the supremum of the dimensions of the irreducible unitary representations of $G$, and $\operatorname{rk}_F(G)=1$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.compactGroup_pedersenRank_eq_iSup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/ElementaryProductRanks.lean#L23-L28); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.compactGroup_pedersenRank_le_omega`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/ElementaryCompactRanks.lean#L361-L363); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.compactGroup_fellRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/ElementaryCompactRanks.lean#L373-L376).
:::

:::{prf:proof}

By {prf:ref}`lem-fmr-compact-groups`, $G$ is a Moore group and $\widehat G$ is discrete, so every point has order $0$ and rank equal to its dimension, and $\operatorname{rk}_P(G)\leq\omega$ is the supremum of the dimensions. By {prf:ref}`cor-fmr-fell-rank-moore-form`, $\operatorname{rk}_F(G)=\omega M+1$ for some $M\in\mathbb{N}$, and {prf:ref}`prop-fmr-fell-constraint` gives $\omega M+(M+1)\leq\operatorname{rk}_P(G)\leq\omega$, so $M=0$.
:::

:::{prf:definition} The groups $\Gamma_k$, Section 6.2 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-gamma

For $k\geq1$, let $\Gamma_k=(C_2)^k\rtimes C_k$, where $C_i$ denotes a cyclic group of order $i$ and $C_k$ acts on $(C_2)^k$ by cyclically permuting the coordinates.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.gammaGroup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/ElementaryFiniteGroups.lean#L58-L60).
:::

:::{prf:proposition} Section 6.2 of {cite}`CodenottiLupiniMilizia2026`
:label: prop-fmr-gamma-ranks

For every $k\geq1$, $\operatorname{rk}_P(\Gamma_k)=k$ and $\operatorname{rk}_F(\Gamma_k)=1$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.gamma_rankPair`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/ElementaryGammaRanks.lean#L283-L286).
:::

:::{prf:proof}

The irreducible representations of $\Gamma_k$ have dimensions equal to the divisors of $k$, so $\operatorname{rk}_P(\Gamma_k)=k$ and $\operatorname{rk}_F(\Gamma_k)=1$ by {prf:ref}`prop-fmr-compact-ranks`.
:::

:::{prf:proposition} Section 6.2 of {cite}`CodenottiLupiniMilizia2026`
:label: prop-fmr-su2-ranks

The group $SU(2)$ has $\operatorname{rk}_P(SU(2))=\omega$ and $\operatorname{rk}_F(SU(2))=1$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.su2_rankPair`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/ElementaryCompactRanks.lean#L399-L402).
:::

:::{prf:proof}

The compact group $SU(2)$ has irreducible unitary representations of every finite dimension, so both assertions follow from {prf:ref}`prop-fmr-compact-ranks`.
:::

:::{prf:definition} The infinite dihedral group, Section 6.2 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-dihedral

The *infinite dihedral group* is the discrete group $D_\infty=\langle t,r\mid r^2,\ rtrt\rangle$.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.infiniteDihedralGroup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/ElementaryDihedral.lean#L19-L19).
:::

:::{prf:proposition} Section 6.2 of {cite}`CodenottiLupiniMilizia2026`
:label: prop-fmr-dihedral-ranks

The infinite dihedral group has $\ell_P(D_\infty)=2$, $\operatorname{rk}_P(D_\infty)=\omega+1$ and $\operatorname{rk}_F(D_\infty)=1$.

Formalised in part in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.dihedral_pedersen_length_rank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/ElementaryDihedralRanks.lean#L221-L230); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.dihedral_rankPair`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/ElementaryDihedralRanks.lean#L256-L259).
:::

:::{prf:proof}

For $u\in[0,\pi]$, let $\pi_u$ be the representation on $\mathbb{C}^2$ with

$$
\pi_u(t)=\begin{pmatrix}e^{iu}&0\\0&e^{-iu}\end{pmatrix},\qquad \pi_u(r)=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$

For $u\in(0,\pi)$ these are pairwise inequivalent irreducible representations, while for $u\in\{0,\pi\}$ the representation splits into two distinct one-dimensional representations; these are all the irreducible representations. The dual is a non-Hausdorff segment whose two endpoints are doubled, with Pedersen weight $2$ in the interior and $1$ at the four endpoints. Hence $\ell_P(D_\infty)=2$ and $\operatorname{rk}_P(D_\infty)=\omega+1$. By {prf:ref}`cor-fmr-fell-rank-moore-form`, $\operatorname{rk}_F(D_\infty)=\omega M+1$, and {prf:ref}`prop-fmr-fell-constraint` gives $\omega M+(M+1)\leq\omega+1$, so $M=0$.
:::

:::{prf:proposition} Section 6.2 of {cite}`CodenottiLupiniMilizia2026`
:label: prop-fmr-fell-rank-one-products

All the groups below have Fell rank $1$, and

1. $\operatorname{rk}_P(D_\infty^m\times SU(2))=\omega(m+1)$ for every $m\geq0$;
1. $\operatorname{rk}_P(D_\infty^m\times\Gamma_k)=\omega m+k$ for every $m\geq0$ and $k\geq1$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.dihedral_times_su2_ranks`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/ElementaryProductRanks.lean#L60-L77); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.dihedral_times_gamma_ranks`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/ElementaryProductRanks.lean#L82-L99); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.PedersenFellMooreRanks.withDihedralFactors_pedersenRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/WithDihedralFactors.lean#L142-L161); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.PedersenFellMooreRanks.withDihedralFactors_fellRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/WithDihedralFactors.lean#L126-L137).
:::

:::{prf:proof}

The Fell ranks equal $1$ by {prf:ref}`lem-fmr-product-fell`, since every factor has Fell rank $1$. By {prf:ref}`lem-fmr-product-pedersen` and the description of $\widehat{D_\infty}$, a point of $\widehat{D_\infty^m}\times\widehat L$, with $L=SU(2)$ or $L=\Gamma_k$, has order equal to the number of its $m$ coordinates in $\widehat{D_\infty}$ that are endpoints; the points of the maximal order $m$ have all these coordinates of dimension one, so their weight is the dimension of the coordinate in $\widehat L$. For $L=\Gamma_k$ these weights are at most $k$, with $k$ attained, so the rank is $\omega m+k$; for $L=SU(2)$ they are unbounded, so the rank is $\omega m+\omega=\omega(m+1)$.
:::

(sec-fmr-semidirect)=
## Semidirect products by finite groups

The groups of higher Fell rank are semidirect products $\mathbb{C}^k\rtimes F$ with $F$ finite. Their duals are described by the little-group method: every irreducible representation is induced from a character of $\mathbb{C}^k$ and an irreducible representation of its stabiliser in $F$, and convergence in the dual is controlled by convergence of the characters. The general statements hold for any second countable locally compact Abelian group $B$ in place of $\mathbb{C}^k$; the field $\mathbb{F}_p$ also appears below, through the finite groups $F$.

:::{prf:definition} Representations lying over a character, Definition 6.3 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-lies-over

Let $B$ be a second countable locally compact Abelian group, $F$ a finite group acting on $B$ by continuous automorphisms, and $G=B\rtimes F$. Let $X=\widehat B$, each $x\in X$ being represented by a character $\chi_x\colon B\to U(1)$, and let $F$ act on $X$ by $\chi_{f\cdot x}(t)=\chi_x(f^{-1}tf)$; the stabiliser of $x$ in $F$ is $H_x$. An irreducible representation $\pi$ of $G$, or its class in $\widehat G$, *lies over* $x\in X$ if $\pi|_B$ contains $\chi_x$ as an irreducible summand.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.liesOver`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Semidirect.lean#L235-L238); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.semidirectDualData`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Semidirect.lean#L220-L220); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.semidirectStabilizer`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Semidirect.lean#L226-L227).
:::

:::{prf:lemma} Section 6.3 of {cite}`CodenottiLupiniMilizia2026`
:label: lem-fmr-semidirect-moore

In the setting of {prf:ref}`def-fmr-lies-over`, the group $G=B\rtimes F$ is a Moore group.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.semidirectGroup_moore`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Semidirect.lean#L313-L318).
:::

:::{prf:proof}

The group $G$ is virtually Abelian: $B$ is an open Abelian subgroup of finite index, and the irreducible unitary representations of an Abelian group are one dimensional. {prf:ref}`lem-fmr-moore-finite-index` applies.
:::

:::{prf:remark} Remark 6.4 of {cite}`CodenottiLupiniMilizia2026`
:label: rem-fmr-lies-over

A finite-dimensional representation $\pi$ of $G$ decomposes as $H_\pi=\bigoplus_xV_x$, where $t\in B$ acts on $V_x$ as $\chi_x(t)$, and $\pi(f)V_x=V_{f\cdot x}$ for $f\in F$. If $\pi$ is irreducible, the spaces $V_x\neq\{0\}$ form a single $F$-orbit. Hence every $[\pi]\in\widehat G$ lies over some $x\in X$, and if it lies over $x_1$, it lies over $x_2$ exactly when $x_2=f\cdot x_1$ for some $f\in F$.
:::

:::{prf:definition} Induced representations $\pi_{x,\sigma}$, Section 6.3 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-little-group

For $x\in X$, a subgroup $H\leq H_x$ and a unitary representation $\sigma$ of $H$, the representation $\chi_x\otimes\sigma$ of $B\rtimes H$ induces the representation $\pi_{x,\sigma}=\mathrm{Ind}_{B\rtimes H}^G(\chi_x\otimes\sigma)$ of $G$, of dimension $[F:H]\dim(\sigma)$.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.littleGroupInduction`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/InducedCore.lean#L329-L337).
:::

:::{prf:remark} Section 6.3 of {cite}`CodenottiLupiniMilizia2026`
:label: rem-fmr-little-group

If $\sigma$ is irreducible, so is $\chi_x\otimes\sigma$, and if moreover $H=H_x$, then $\pi_{x,\sigma}$ is irreducible, as Frobenius reciprocity shows. Conversely, if $[\pi]\in\widehat G$ lies over $x$, then $H_x$ acts irreducibly on $V_x$ by a representation $\sigma$, and $\pi$ is equivalent to $\pi_{x,\sigma}$. So every irreducible representation of $G$ is equivalent to some $\pi_{x,\sigma}$ with $\sigma$ an irreducible representation of $H_x$.
:::

:::{prf:lemma} Lemma 6.5 of {cite}`CodenottiLupiniMilizia2026`
:label: lem-fmr-little-group-multiplicity

Let $x\in X$, $H\leq H_x$ and $\sigma$ an irreducible representation of $H$. For every irreducible representation $\rho$ of $H_x$, the multiplicity of $\pi_{x,\rho}$ in $\pi_{x,\sigma}$ equals the multiplicity of $\sigma$ in $\rho|_H$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.littleGroup_multiplicity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Induced.lean#L29-L39).
:::

:::{prf:proof}

By Frobenius reciprocity, $\mathrm{Hom}(\pi_{x,\rho},\pi_{x,\sigma})\cong\mathrm{Hom}(\pi_{x,\rho}|_{B\rtimes H},\chi_x\otimes\sigma)$. The restriction $\pi_{x,\rho}|_{B\rtimes H}$ contains $\chi_x\otimes\rho|_H$, on the subspace where $B$ acts by $\chi_x$, and only this part can map nontrivially to $\chi_x\otimes\sigma$. Therefore

$$
\mathrm{Hom}(\pi_{x,\rho},\pi_{x,\sigma})\cong\mathrm{Hom}(\chi_x\otimes\rho|_H,\chi_x\otimes\sigma)\cong\mathrm{Hom}(\rho|_H,\sigma).
$$
:::

:::{prf:lemma} Theorem 2.9 of {cite}`Lee1983`
:label: lem-fmr-open-subgroup-embedding

If $H$ is an open subgroup of a locally compact group $G$, the inclusion $L^1(H)\subseteq L^1(G)$ extends to an injective $*$-homomorphism $C^*(H)\to C^*(G)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.lee_openSubgroupCStarEmbedding_exists`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/CitedOpenSubgroup.lean#L31-L47).
:::

:::{prf:proof}

This is {prf:ref}`thm-osi-lee`.
:::

:::{prf:lemma} Lemma 6.6 of {cite}`CodenottiLupiniMilizia2026`
:label: lem-fmr-limits-lie-over

Let $[\pi_i]\to[\pi]$ be a convergent sequence in $\widehat G$, with $[\pi_i]$ lying over $x_i\in X$. Then $(x_i)$ has accumulation points in $X$, and $\pi$ lies over each of them.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.liesOver_clusterPoints`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/SemidirectConvergence.lean#L72-L84).
:::

:::{prf:proof}

It suffices to show that, if $\pi$ lies over $x$, then the distance from $x_i$ to the orbit $Fx$ tends to $0$. Under the isomorphism $C^*(B)\cong C_0(X)$, the character $\chi_y$ corresponds to evaluation at $y$. Let $h\in C_0(X)$ be $F$-invariant, supported in an arbitrarily small neighbourhood of $Fx$, with $h(x)=1$. Then $h\in C_0(X)\cong C^*(B)\subseteq C^*(G)$ by {prf:ref}`lem-fmr-open-subgroup-embedding`, and $\rho(h)=h(y)\mathrm{Id}$ for every irreducible representation $\rho$ of $G$ lying over $y$. The set $\{[\rho]\in\widehat G:\rho(h)\neq0\}$ is open, its complement being the hull of the closed ideal generated by $h$. Since $[\pi_i]\to[\pi]$ and $\pi(h)\neq0$, eventually $\pi_i(h)\neq0$, so $x_i$ eventually lies in the support of $h$.
:::

:::{prf:lemma} Lemma 6.7 of {cite}`CodenottiLupiniMilizia2026`
:label: lem-fmr-lifting-limits

If $[\pi]\in\widehat G$ lies over $x$ and $(x_i)$ is a sequence in $X$ converging to $x$, then there is a sequence $([\pi_i])$ in $\widehat G$ converging to $[\pi]$ with each $\pi_i$ lying over $x_i$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_convergent_liesOver_lifts`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/SemidirectConvergence.lean#L92-L99).
:::

:::{prf:proof}

Eventually $H_{x_i}\leq H_x$, and since there are finitely many possible subgroups, it suffices to treat finitely many subsequences on each of which $H_{x_i}=H\leq H_x$ is constant. Write $\pi=\pi_{x,\sigma}$ with $\sigma$ an irreducible representation of $H_x$ ({prf:ref}`rem-fmr-little-group`), choose an irreducible constituent $\tau$ of $\sigma|_H$, and put $\pi_i=\pi_{x_i,\tau}$. On a fixed finite-dimensional Hilbert space, the matrix coefficients of $\pi_{x_i,\tau}$ converge to those of $\pi_{x,\tau}$, and $\pi=\pi_{x,\sigma}$ is contained, hence weakly contained, in $\pi_{x,\tau}$ by {prf:ref}`lem-fmr-little-group-multiplicity`. Therefore $[\pi_i]\to[\pi]$.
:::

:::{prf:definition} Linear actions and dual actions, Section 6.3 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-linear-dual-action

Let $\mathbb{K}$ be $\mathbb{C}$ or $\mathbb{F}_p$ for a prime $p$, $B=\mathbb{K}^k$, and let $F$ act on $B$ by $\mathbb{K}$-linear maps, $ftf^{-1}=M_ft$. The dual $X$ is identified with $\mathbb{K}^k$, with characters $\chi_x(t)=e^{i\operatorname{Re}\langle x,t\rangle}$ for the canonical Hermitian product when $\mathbb{K}=\mathbb{C}$, and $\chi_x(t)=e^{2\pi i\langle x,t\rangle/p}$ with $\langle x,t\rangle=\sum_jx_jt_j\in\mathbb{F}_p$ when $\mathbb{K}=\mathbb{F}_p$. The action on $X$ is $f\cdot x=(M_f^{-1})^*x$, where ${}^*$ is the conjugate transpose, or the transpose when $\mathbb{K}=\mathbb{F}_p$. Every linear action of $F$ on $X$ arises in this way, so the groups below are specified by a linear action of $F$ on $X=\mathbb{C}^k$.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.linearDualAction`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/LinearDualAction.lean#L557-L568).
:::

(sec-fmr-families)=
## Two families of groups with higher Fell rank

For $m\geq1$ and $k>m$, the group $A_{m,k}$ has Fell rank $\omega m+1$ and Pedersen rank $\omega m+k$; a variant $B_m$ has Fell rank $\omega m+1$ and Pedersen rank $\omega(m+1)+1$. Both are semidirect products $\mathbb{C}^k\rtimes F$ with $F$ an extension of a cyclic group by a vector space over a finite field. The stabilisers of nonzero points of $\mathbb{C}^k$ are subspaces whose codimension drops along suitable sequences, which produces $m$ steps of the derivation, and a distinguished $k$-dimensional representation $\tau$ over the origin keeps the Fell rank at $\omega m+1$.

:::{prf:definition} The first family, Section 6.3 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-first-family

Let $m$ and $k$ be positive integers with $k>m$. Fix a prime $p\equiv1\pmod k$, which exists by Dirichlet's theorem, and an element $r\in\mathbb{F}_p^\times$ of order $k$. Let $N=\mathbb{F}_p^m$ and $F=N\rtimes C_{k^2}$, where $C_{k^2}=\langle b\rangle$ is cyclic of order $k^2$ and

$$
b(n_1,\dots,n_m)b^{-1}=(rn_1,r^2n_2,\dots,r^mn_m).
$$

For $j\in\mathbb{Z}$, define linear maps $v_j\colon N\to\mathbb{F}_p$ by $v_j(n)=\sum_{i=1}^mr^{ij}n_i$, and put $\lambda_j=v_j-v_{j+1}$; then $v_j(bnb^{-1})=v_{j+1}(n)$ and $\lambda_j(bnb^{-1})=\lambda_{j+1}(n)$. Let $F$ act on $X=\mathbb{C}^k$, with coordinates indexed by $\{0,\dots,k-1\}$, by

$$
n\cdot(x_0,\dots,x_{k-1})=\bigl(e^{2\pi i\lambda_0(n)/p}x_0,\dots,e^{2\pi i\lambda_{k-1}(n)/p}x_{k-1}\bigr),\qquad b\cdot(x_0,\dots,x_{k-1})=e^{2\pi i/k^2}(x_1,\dots,x_{k-1},x_0)
$$

for $n\in N$; the identity $\lambda_j(bnb^{-1})=\lambda_{j+1}(n)$ makes this an action. The group $A_{m,k}$ is $\mathbb{C}^k\rtimes F$, with the action on $\mathbb{C}^k$ determined by this action on $X$ as in {prf:ref}`def-fmr-linear-dual-action`.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.firstFamilyParameters`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/FirstFamilyParameters.lean#L510-L517); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.firstFamilyAction`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/FirstFamilyAction.lean#L509-L510); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.firstFamilyGroup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/FirstFamilyAction.lean#L539-L542).
:::

:::{prf:remark} Remark 6.8 of {cite}`CodenottiLupiniMilizia2026`
:label: rem-fmr-span

The functionals $\lambda_j$ span the dual of $N$. Indeed, if $n\in N$ is such that $v_j(n)$ does not depend on $j$, then the polynomial $P(T)=\sum_{i=1}^mn_iT^i$ takes the same value at the $k>m$ distinct points $r^0,\dots,r^{k-1}$, so it is constant and $n=0$.
:::

:::{prf:lemma} Lemma 6.9 of {cite}`CodenottiLupiniMilizia2026`
:label: lem-fmr-first-family-stabiliser

For every nonzero $x\in X$, the stabiliser $H_x$ of $x$ in $F$ is contained in $N$; in particular it is Abelian.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.firstFamily_stabilizer_le_vectorGroup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Stabilizers.lean#L100-L349).
:::

:::{prf:proof}

We show that an element $nb^s\in F$, with $s$ not divisible by $k^2$, fixes only $0$. Suppose that it fixes $x=(x_0,\dots,x_{k-1})$, with indices read modulo $k$. Then

$$
e^{2\pi is/k^2}\bigl(e^{2\pi i\lambda_0(n)/p}x_s,\ e^{2\pi i\lambda_1(n)/p}x_{s+1},\dots\bigr)=(x_0,x_1,\dots).
$$

Let $L=k/\gcd(k,s)$ be the least positive integer with $sL$ divisible by $k$. Iterating, for every $i$,

$$
x_i=e^{2\pi isL/k^2}\,e^{2\pi i(\lambda_i+\lambda_{i+s}+\dots+\lambda_{i+(L-1)s})(n)/p}\,x_i.
$$

Since $k^2$ and $p$ are coprime, if some $x_i\neq0$ then both exponentials equal $1$, so $k^2$ divides $sL$. But $sL$ is the least common multiple of $s$ and $k$, which is divisible by $k^2$ only if $k^2$ divides $s$. Hence $x=0$.
:::

:::{prf:definition} Stabilisers and their codimension, Section 6.3 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-first-family-codimension

For a nonzero $x\in X$, {prf:ref}`lem-fmr-first-family-stabiliser` and the definition of the action give

$$
H_x=\bigcap_{x_i\neq0}\ker\lambda_i\leq N,
$$

and $r(x)\in\{1,\dots,m\}$ denotes the codimension of $H_x$ in $N$.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.firstFamilyStabilizerKernel`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Stabilizers.lean#L359-L362); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.firstFamilyCodimension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/Stabilizers.lean#L371-L375).
:::

:::{prf:remark} Section 6.3 of {cite}`CodenottiLupiniMilizia2026`
:label: rem-fmr-first-family-dimensions

Since the irreducible representations of the Abelian group $H_x$ are one dimensional, every irreducible representation of $A_{m,k}$ lying over a nonzero $x$ has dimension $[F:H_x]=k^2p^{r(x)}$. The irreducible representations lying over $0$ correspond to the irreducible representations of $F=H_0$. Applying the same analysis to $F=N\rtimes\langle b\rangle$, with $\mathbb{K}=\mathbb{F}_p$, the stabiliser in $\langle b\rangle$ of every point of $\widehat N$ contains $\langle b^k\rangle$, so every irreducible representation of $F$ has dimension at most $k$.
:::

:::{prf:definition} The representation $\tau$, Section 6.3 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-tau

The representation $\tau$ of $F$, and of $A_{m,k}$ through the quotient map onto $F$, on $\mathbb{C}^k$ is given, with indices modulo $k$, by

$$
(n\xi)_j=e^{2\pi iv_j(n)/p}\xi_j\quad(n\in N),\qquad (b\xi)_j=\xi_{j+1}.
$$

It is irreducible of dimension $k$: it is the representation lying over the point $(1,\dots,1)\in\mathbb{F}_p^m\cong\widehat N$, whose stabiliser in $\langle b\rangle$ is $\langle b^k\rangle$, with the trivial representation of the stabiliser.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.distinguishedRepresentation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/RealizationRepresentations.lean#L52-L60).
:::

:::{prf:proposition} Proposition 6.10 of {cite}`CodenottiLupiniMilizia2026`
:label: prop-fmr-first-family-pedersen

For all positive integers $m<k$, $\operatorname{rk}_P(A_{m,k})=\omega m+k$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.firstFamily_pedersenRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/T11.lean#L34-L45).
:::

:::{prf:proof}

By the formula for $H_x$ and {prf:ref}`rem-fmr-span`, every nonzero $x$ with $r(x)<m$ is a limit of points $y$ with $r(y)=r(x)+1$, and $0$ is a limit of nonzero points $y$ with $r(y)=1$. By {prf:ref}`lem-fmr-lifting-limits` and the dimension formula of {prf:ref}`rem-fmr-first-family-dimensions`, $\ell_P(A_{m,k})\geq m+1$, and more precisely $\partial_m\widehat{A_{m,k}}$ contains all the representations lying over $0$. On the other hand, every nonzero $x$ has a neighbourhood containing only points $y$ with $r(y)\geq r(x)$, so by {prf:ref}`lem-fmr-limits-lie-over` every $[\pi]$ lying over a nonzero $x$ has order at most $m-r(x)$. Thus $\partial_m\widehat{A_{m,k}}$ consists exactly of the classes lying over $0$; it is homeomorphic to $\widehat F$, which is discrete, so all its points lie in the stratum $\sigma_m\widehat{A_{m,k}}$. Their weights are at most $k$, and $[\tau]$ has weight $k$. Hence $\operatorname{rk}_P(A_{m,k})=\omega m+k$.
:::

:::{prf:proposition} Proposition 6.11 of {cite}`CodenottiLupiniMilizia2026`
:label: prop-fmr-first-family-fell

For all positive integers $m<k$, $\operatorname{rk}_F(A_{m,k})=\omega m+1$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.firstFamily_fellRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/T12.lean#L34-L48).
:::

:::{prf:proof}

By {prf:ref}`prop-fmr-first-family-pedersen`, {prf:ref}`prop-fmr-fell-below-pedersen` and {prf:ref}`cor-fmr-fell-rank-moore-form`, $\operatorname{rk}_F(A_{m,k})\leq\omega m+1$. Let $(U,a)$ be a positive local section around $[\tau]$; it suffices to show that $[\tau]\in\partial_mU$, for the weight $w_a$.

For a nonzero $x\in X$, partition $\{0,\dots,k-1\}$ by putting $j_1$ and $j_2$ in the same *piece* over $x$ when $v_{j_1}=v_{j_2}$ on $H_x$. For a piece $C$, let $\chi_C$ be the character $n\mapsto e^{2\pi iv_j(n)/p}$ of $H_x$, for any $j\in C$. The multiplicity of $\chi_C$ in $\tau|_{H_x}$ is $|C|$, and by {prf:ref}`lem-fmr-little-group-multiplicity` it is also the multiplicity of $\tau$ in $\pi_{0,\chi_C}$.

First, there is a ball $W$ around $0$ such that $[\pi_{x,\chi_C}]\in U$ and $w_a(\pi_{x,\chi_C})\geq|C|\,w_a(\tau)$ for every $x\in W\setminus\{0\}$ and every piece $C$ over $x$. Otherwise there would be $x^{(i)}\to0$ and pieces $C^{(i)}$ violating this, and by finiteness we may assume that $H=H_{x^{(i)}}$ and $C=C^{(i)}$ are constant. On a fixed Hilbert space, the matrix coefficients of $\pi_{x^{(i)},\chi_C}$ converge to those of $\pi_{0,\chi_C}$, which contains $\tau$ with multiplicity $|C|$; by lower semicontinuity of the rank of matrices, eventually $w_a(\pi_{x^{(i)},\chi_C})\geq|C|\,w_a(\tau)$, and since $[\pi_{x^{(i)},\chi_C}]\to[\tau]$, eventually $[\pi_{x^{(i)},\chi_C}]\in U$, a contradiction.

Next, for $x\in W\setminus\{0\}$ and every piece $C$ over $x$, we show $[\pi_{x,\chi_C}]\in\partial_{m-r(x)}U$ by downward induction on $r(x)$, the case $r(x)=m$ being trivial. If $r(x)<m$, then $H_x\neq\{0\}$, so by {prf:ref}`rem-fmr-span` the piece $C$ is not everything: there is $j\in C$ with $j+1\notin C$, which means that $\lambda_j$ does not vanish on $H_x$, and in particular $x_j=0$. Let $x^{(i)}\to x$ be obtained from $x$ by changing the $j$-th coordinate to small nonzero values, and let $C^{(i)}$ be the piece over $x^{(i)}$ containing $j$; it contains $C$ and also the piece $D$ over $x$ containing $j+1$. Passing to a subsequence, $C'=C^{(i)}$ is constant. The matrix coefficients of $\pi_{x^{(i)},\chi_{C'}}$ converge to those of $\pi_{x,\chi_{C'}}$, which contains both $\pi_{x,\chi_C}$ and $\pi_{x,\chi_D}$ by {prf:ref}`lem-fmr-little-group-multiplicity`. Hence, for large $i$,

$$
w_a(\pi_{x^{(i)},\chi_{C'}})\geq w_a(\pi_{x,\chi_C})+w_a(\pi_{x,\chi_D})\geq w_a(\pi_{x,\chi_C})+|D|\,w_a(\tau)>w_a(\pi_{x,\chi_C}).
$$

By the induction hypothesis $[\pi_{x^{(i)},\chi_{C'}}]\in\partial_{m-r(x)-1}U$, and these points converge to $[\pi_{x,\chi_C}]$ with strictly larger weight, so $[\pi_{x,\chi_C}]\in\partial_{m-r(x)}U$.

Finally, there are nonzero points $x$ with $r(x)=1$ converging to $0$, and by {prf:ref}`lem-fmr-lifting-limits` the representations $\pi_{x,\chi_C}$, for pieces $C$ with at least two elements, give points of $\partial_{m-1}U$ converging to $[\tau]$ with weight at least $2w_a(\tau)$. Therefore $[\tau]\in\partial_mU$.
:::

:::{prf:definition} The second family, Section 6.3 of {cite}`CodenottiLupiniMilizia2026`
:label: def-fmr-second-family

Let $m$ be a positive integer and $k>m$ a prime, and let $F$ and its action on $X\cong\mathbb{C}^k$ be as in {prf:ref}`def-fmr-first-family`. Extend the action to $X\oplus\mathbb{C}$ by letting $N$ act trivially on the new summand and $b$ act on it by multiplication by $e^{2\pi i/k}$. The group $B_m$ is $\mathbb{C}^{k+1}\rtimes F$ with the corresponding action.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.secondFamilyGroup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/SecondFamily.lean#L320-L324).
:::

:::{prf:remark} Section 6.3 of {cite}`CodenottiLupiniMilizia2026`
:label: rem-fmr-second-family-dimensions

An irreducible representation of $B_m$ lying over $(x,w)$ with $x\neq0$ has dimension $k^2p^{r(x)}$, the stabiliser being $H_x$. One lying over $(0,w)$ with $w\neq0$ has dimension $k$, the stabiliser being the Abelian group $N\times\langle b^k\rangle$. Those lying over $(0,0)$ correspond to the irreducible representations of $F$, of dimensions $1$ and $k$, since $k$ is prime.
:::

:::{prf:proposition} Proposition 6.12 of {cite}`CodenottiLupiniMilizia2026`
:label: prop-fmr-second-family

For every positive integer $m$, $\operatorname{rk}_P(B_m)=\omega(m+1)+1$ and $\operatorname{rk}_F(B_m)=\omega m+1$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.secondFamily_ranks`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/T13.lean#L33-L78).
:::

:::{prf:proof}

As in the proof of {prf:ref}`prop-fmr-first-family-pedersen`, a representation lying over $(x,w)$ with $x\neq0$ lies in the stratum of index $m-r(x)\in\{0,\dots,m-1\}$. Thus $\partial_m\widehat{B_m}$ consists of the representations lying over points $(0,w)$, of dimensions $1$ and $k$. The next step removes those of dimension $k$ and leaves the one-dimensional representations in the stratum of index $m+1$, so $\operatorname{rk}_P(B_m)=\omega(m+1)+1$.

By {prf:ref}`cor-fmr-fell-rank-moore-form`, $\operatorname{rk}_F(B_m)=\omega M+1$, and {prf:ref}`prop-fmr-fell-constraint` gives $\omega M+(M+1)\leq\omega(m+1)+1$, so $M\leq m$. Conversely, $\widehat{B_m}$ contains $\widehat{A_{m,k}}$ as the closed subspace of representations lying over $X\times\{0\}$, and positive local sections for $B_m$ restrict to positive local sections for $A_{m,k}$ with the same weights; by {prf:ref}`rem-fmr-fell-subspace` and {prf:ref}`prop-fmr-first-family-fell`, $\operatorname{rk}_F(B_m)\geq\operatorname{rk}_F(A_{m,k})=\omega m+1$.
:::

(sec-fmr-classification)=
## The classification

The remaining admissible pairs are obtained from the two families by direct products with the groups of Fell rank one.

:::{prf:proposition} Section 6.3 of {cite}`CodenottiLupiniMilizia2026`
:label: prop-fmr-remaining-pairs

Let $m\geq1$. All the groups below have Fell rank $\omega m+1$, and

1. $\operatorname{rk}_P(A_{m,k}\times SU(2))=\omega(m+1)$ for every $k>m$;
1. $\operatorname{rk}_P(B_m\times D_\infty^n\times SU(2))=\omega(m+n+2)$ for every $n\geq0$;

1. $\operatorname{rk}_P(B_m\times D_\infty^n\times\Gamma_k)=\omega(m+n+1)+k$ for every $n\geq0$ and $k\geq1$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.firstFamily_times_su2_ranks`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/RealizationRankTable.lean#L22-L43); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.secondFamily_dihedral_times_su2_ranks`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/RealizationRankTable.lean#L59-L83); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.secondFamily_dihedral_times_gamma_ranks`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/Helpers/RealizationRankTable.lean#L90-L113).
:::

:::{prf:proof}

The Fell ranks follow from {prf:ref}`lem-fmr-product-fell`, since $SU(2)$, $D_\infty$ and $\Gamma_k$ have Fell rank $1$. For the Pedersen ranks, {prf:ref}`lem-fmr-product-pedersen` adds the orders of the coordinates, and weights multiply. The points of maximal order in $\widehat{A_{m,k}}$ have order $m$; in $\widehat{B_m}$ they have order $m+1$ and weight $1$; in $\widehat{D_\infty^n}$ they have order $n$ and weight $1$; and all points of $\widehat{SU(2)}$ and $\widehat{\Gamma_k}$ have order $0$, with unbounded weights for $SU(2)$ and weights at most $k$, attained, for $\Gamma_k$. The points of maximal order of the products therefore have orders $m$, $m+n+1$ and $m+n+1$, with unbounded weights in the first two cases and weights up to $k$ in the third, which gives the three ranks.
:::

:::{prf:theorem} Classification of rank pairs, Theorem 1.1 of {cite}`CodenottiLupiniMilizia2026`
:label: thm-fmr-classification

Let $\alpha$ and $\beta$ be ordinals. There is a second countable Moore group $G$ with $(\operatorname{rk}_F(G),\operatorname{rk}_P(G))=(\alpha,\beta)$ if and only if there is an integer $m\geq0$ such that

$$
\alpha=\omega m+1\qquad\text{and}\qquad\omega m+(m+1)\leq\beta<\omega^2.
$$

Every such pair is realised by a finite direct product of finite groups, $SU(2)$, infinite dihedral groups and semidirect products $\mathbb{C}^d\rtimes F$ with $F$ finite.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.classification`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks/T1.lean#L45-L62).
:::

:::{prf:proof}

If $G$ is a second countable Moore group, then $\operatorname{rk}_F(G)=\omega m+1$ for some integer $m\geq0$ by {prf:ref}`cor-fmr-fell-rank-moore-form`, $\operatorname{rk}_P(G)\geq\omega m+(m+1)$ by {prf:ref}`prop-fmr-fell-constraint`, and $\operatorname{rk}_P(G)<\omega^2$ by {prf:ref}`thm-fmr-pedersen-rank-bound`.

Conversely, let $\alpha=\omega m+1$ and write $\beta=\omega a+b$ with integers $a,b\geq0$. If $m=0$, then $\beta\geq1$; the pair is realised by $D_\infty^a\times\Gamma_b$ if $b\geq1$, and by $D_\infty^{a-1}\times SU(2)$ if $b=0$ ({prf:ref}`prop-fmr-fell-rank-one-products`). If $m\geq1$, then $\beta\geq\omega m+(m+1)$ forces $a\geq m$. If $a=m$, then $b\geq m+1$ and $A_{m,b}$ realises the pair ({prf:ref}`prop-fmr-first-family-pedersen` and {prf:ref}`prop-fmr-first-family-fell`). If $a=m+1$ and $b=0$, it is realised by $A_{m,k}\times SU(2)$ for any $k>m$; if $a\geq m+2$ and $b=0$, by $B_m\times D_\infty^{a-m-2}\times SU(2)$; and if $a\geq m+1$ and $b\geq1$, by $B_m\times D_\infty^{a-m-1}\times\Gamma_b$ ({prf:ref}`prop-fmr-remaining-pairs`). All these groups are finite products of the stated kind.
:::

% formalisation-note

The formalisation is in the directory `Papers/PedersenFellMooreRanks/` of the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/PedersenFellMooreRanks) (commit `9b008cc`, Lean 4.33.0 with Mathlib), together with vendored code from Tau Ceti for the irreducible representations of $SU(2)$ and further external files for Pontryagin duality and C*-tensor products. It was first written in November 2026, was extended in December 2026 with proofs of cited results, and follows a manuscript close to version 3 of the preprint, in which the lemma that preliminary spaces with locally constant weight are Polish was a numbered lemma, and the proofs of {prf:ref}`lem-fmr-hereditary-section`, {prf:ref}`lem-fmr-rank-one-reduction` and of the weight inequalities were written out; versions 1 and 2 on Zenodo are different papers. Every definition, lemma, proposition, theorem and corollary of the preprint is formalised, including the classification; the remarks have no separate Lean statement. Ranks are ordinals in a fixed universe, the Fell rank takes values in the ordinals with a top element added, and positive local sections are defined for separable Type I algebras only. {prf:ref}`prop-fmr-first-family-pedersen`, {prf:ref}`prop-fmr-first-family-fell` and {prf:ref}`prop-fmr-second-family` carry as hypotheses the conventions of the construction (the phase $e^{2\pi ia/p}$ attached to a residue $a$, the product topology on semidirect products, stabilisers as the elements fixing a character, and accumulation points as limits of subsequences), all of which are proved and discharged in the proof of {prf:ref}`thm-fmr-classification`.

The code of the paper declares no axioms and contains no `sorry`, and none of its results takes a published theorem as a hypothesis. All of them, including {prf:ref}`thm-fmr-classification`, depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`, as reported by Lean's command `#print axioms`.

The published results quoted on this page are proved in the formalisation as well, in the form in which the paper uses them. The formal versions of {prf:ref}`lem-fmr-hereditary-ideals`, {prf:ref}`lem-fmr-hereditary-representation` and {prf:ref}`lem-fmr-hereditary-dual` concern the special cases described in the link notes. The proofs are written out on the pages on the group C*-algebra ([](#sec-igf-integrated-forms)), weak containment ([](#sec-wkc-weak-containment)), duals of compact groups ([](#sec-cpd-compact-duals)), open subgroups ([](#sec-osi-open-subgroups)), subgroups of finite index in Moore groups ([](#sec-mfi-moore-finite-index)), the Archbold–Kaniuth formula ([](#sec-akm-archbold-kaniuth)), direct products ([](#sec-pdp-direct-products)), compact normal subgroups with Abelian quotient ([](#sec-cba-compact-by-abelian)), the structure of Moore groups ([](#sec-rob-moore-structure)), Moore groups as projective limits ([](#sec-mpl-projective-limits)), the primitive ideal space ([](#sec-prm-primitive-ideals)), hereditary subalgebras ([](#sec-her-hereditary)), the trace estimate ([](#sec-tre-trace-estimate)), homogeneous C*-algebras ([](#sec-hom-homogeneous)), irreducible representations ([](#sec-kte-irreducible-representations)), representations with the same kernel ([](#sec-gli-same-kernel)) and upper multiplicity ([](#sec-upm-upper-multiplicity)). Until December 2026 the formalisation assumed these results as axioms.
