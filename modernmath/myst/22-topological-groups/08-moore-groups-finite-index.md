---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-mfi-moore-finite-index)=
# Moore groups and subgroups of finite index

A locally compact group is a Moore group if all its irreducible unitary representations are finite dimensional. Compact groups and Abelian groups are Moore groups. The group $\mathbb{R}^n\rtimes F$, where a finite group $F$ acts on $\mathbb{R}^n$ by linear maps, is neither compact nor Abelian in general, but it has the Abelian subgroup $\mathbb{R}^n$ of finite index. Is it a Moore group? More generally, can the property be tested on a subgroup of finite index?

Moore proved that an open subgroup of finite index is a Moore group exactly when the whole group is (Proposition 2.1 of {cite}`Moore1972`). The two implications are of different kinds. If $G$ is a Moore group, then so is every open subgroup, of any index, because an irreducible representation of the subgroup is contained in one of $G$. If $H$ has finite index and is a Moore group, an irreducible representation $\pi$ of $G$ must be shown to contain an irreducible representation of $H$; then $\pi$ is spanned by finitely many translates of it. The existence of the irreducible subrepresentation is the main point, since a restriction to a subgroup need not contain any irreducible subrepresentation in general. It is proved here by a counting argument: a finite sum over the cosets of $H$ assigns to every $H$-invariant closed subspace a number that decreases by at least one when the subspace shrinks.

This entry contains:

- [](#sec-mfi-energy): the energy of an invariant subspace and the existence of irreducible subrepresentations for $H$ ({prf:ref}`prop-mfi-minimal`);

- [](#sec-mfi-moore): Moore's theorem ({prf:ref}`thm-mfi-moore`) and semidirect products with finite groups ({prf:ref}`cor-mfi-semidirect`).

Unitary representations and Moore groups are those of {prf:ref}`def-fmr-unitary-dual` and {prf:ref}`def-fmr-type-i-preliminary`.

(sec-mfi-energy)=
## The energy of an invariant subspace

Let $G$ be a topological group, $H$ a subgroup of finite index, not assumed to be open or closed, and $\pi$ an irreducible unitary representation of $G$. We choose representatives $g_1,\dots,g_n$ of the left cosets of $H$ in $G$.

:::{prf:definition} Energy
:label: def-mfi-energy

Let $V\subseteq H_\pi$ be a closed subspace, with orthogonal projection $P_V$. The *energy* of $V$ at $\xi\in H_\pi$ is

$$
e_V(\xi)=\sum_{j=1}^n\|P_V\pi(g_j)^{-1}\xi\|^2 .
$$

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.FiniteIndexClifford.energy`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/FiniteIndexMoore.lean#L134-L135).
:::

:::{prf:lemma} Energy is constant
:label: lem-mfi-energy-constant

If $V$ is invariant under $\pi(H)$, then $e_V$ is constant on the unit sphere of $H_\pi$. We write $e(V)$ for its value there.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.FiniteIndexClifford.energy_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/FiniteIndexMoore.lean#L141-L170).
:::

:::{prf:proof}

Since $V$ is invariant under $\pi(h)$ and $\pi(h)^*=\pi(h^{-1})$ for $h\in H$, the projection $P_V$ commutes with $\pi(H)$. Hence $\pi(g)P_V\pi(g)^{-1}$ depends only on the coset $gH$, and the operator $S=\sum_j\pi(g_j)P_V\pi(g_j)^{-1}$ commutes with $\pi(G)$, because conjugation by $\pi(x)$ permutes its terms. By Schur's lemma ({prf:ref}`thm-cpd-schur`) $S=c1$ for some scalar $c$. Finally $\langle S\xi,\xi\rangle=\sum_j\|P_V\pi(g_j)^{-1}\xi\|^2=e_V(\xi)$.
:::

:::{prf:lemma} Energy drops by at least one
:label: lem-mfi-energy-drop

Let $V$ be a closed subspace of $H_\pi$ invariant under $\pi(H)$.

- (a) If $V\neq0$, then $e(V)\geq1$.

- (b) If $W\subsetneq V$ is a closed subspace invariant under $\pi(H)$, then $e(W)+1\leq e(V)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.FiniteIndexClifford.one_le_energy`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/FiniteIndexMoore.lean#L174-L195); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.FiniteIndexClifford.energy_add_one_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/FiniteIndexMoore.lean#L225-L248).
:::

:::{prf:proof}

(a) Compute $e(V)$ at a unit vector $\xi\in V$. One of the representatives, say $g_1$, lies in $H$, so $\pi(g_1)^{-1}\xi\in V$, and the first term of the sum is $\|\xi\|^2=1$.

(b) Let $Z=V\cap W^\perp$, a closed nonzero subspace, which is invariant under $\pi(H)$. The subspaces $W$ and $Z$ of $V$ are orthogonal, so $\|P_W\eta\|^2+\|P_Z\eta\|^2\leq\|P_V\eta\|^2$ for every $\eta$. Summing over $\eta=\pi(g_j)^{-1}\xi$ gives $e(W)+e(Z)\leq e(V)$, and $e(Z)\geq1$ by (a).
:::

:::{prf:proposition} Irreducible subrepresentations of the restriction
:label: prop-mfi-minimal

Let $H$ be a subgroup of finite index in $G$ and $\pi$ an irreducible unitary representation of $G$. There is a nonzero closed subspace $V$ of $H_\pi$, invariant under $\pi(H)$, on which $H$ acts irreducibly.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.FiniteIndexClifford.exists_minimal`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/FiniteIndexMoore.lean#L252-L276).
:::

:::{prf:proof}

Among the nonzero closed $\pi(H)$-invariant subspaces, of which $H_\pi$ is one, choose $V$ such that the integer part of $e(V)$ is as small as possible. If $W\subseteq V$ is a nonzero closed $\pi(H)$-invariant subspace different from $V$, then $e(W)\leq e(V)-1$ by {prf:ref}`lem-mfi-energy-drop`(b), so $W$ has a smaller integer part, a contradiction.
:::

(sec-mfi-moore)=
## Moore's theorem

:::{prf:theorem} From the subgroup to the group
:label: thm-mfi-finite-index

Let $H$ be a subgroup of finite index of a topological group $G$, not necessarily open. If all irreducible unitary representations of $H$ are finite dimensional, then so are those of $G$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.isMooreGroup_of_finiteIndex`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/FiniteIndexMoore.lean#L318-L320).
:::

:::{prf:proof}

Let $\pi$ be an irreducible unitary representation of $G$ and $V$ the subspace of {prf:ref}`prop-mfi-minimal`. It is finite dimensional by hypothesis. Let $M=\sum_j\pi(g_j)V$, a finite-dimensional and hence closed subspace. Every $g\in G$ is $g_jh$ with $h\in H$, so $\pi(g)V=\pi(g_j)V\subseteq M$, and therefore $M$ is invariant under $\pi(G)$. As $\pi$ is irreducible and $M\neq0$, $M=H_\pi$.
:::

:::{prf:theorem} From the group to open subgroups
:label: thm-mfi-open-subgroup

Every open subgroup of a Moore group is a Moore group.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.isMooreGroup_of_isOpen`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/MooreFiniteIndexCharacterization.lean#L26-L36).
:::

:::{prf:proof}

Let $H$ be an open subgroup of a Moore group $G$ and $\sigma$ an irreducible unitary representation of $H$. By {prf:ref}`cor-osi-irreducible-extension`, $H_\sigma$ embeds isometrically in $H_\pi$ for some irreducible unitary representation $\pi$ of $G$, and $H_\pi$ is finite dimensional.
:::

:::{prf:theorem} Moore, Proposition 2.1 of {cite}`Moore1972`
:label: thm-mfi-moore

Let $H$ be an open subgroup of finite index of a locally compact group $G$. Then $G$ is a Moore group if and only if $H$ is a Moore group.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.moore_openFiniteIndex_iff_source`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/MooreFiniteIndexCharacterization.lean#L41-L46).
:::

:::{prf:proof}

Combine {prf:ref}`thm-mfi-finite-index` and {prf:ref}`thm-mfi-open-subgroup`.
:::

:::{prf:corollary} Abelian groups and finite extensions
:label: cor-mfi-semidirect

- (a) Every Abelian locally compact group is a Moore group.

- (b) Let $B$ be an Abelian locally compact group and $F$ a finite group acting on $B$ by continuous automorphisms. Then $B\rtimes F$ is a Moore group.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.isMooreGroup_of_commute`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/FiniteIndexMoore.lean#L323-L326); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.mooreFiniteAbelianSemidirectProduct_source`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers/Semidirect.lean#L293-L310).
:::

:::{prf:proof}

Part (a) is {prf:ref}`cor-cpd-abelian`. For (b), the kernel of the projection $B\rtimes F\to F$ is an Abelian subgroup of index $|F|$, so its irreducible unitary representations have dimension one, and {prf:ref}`thm-mfi-finite-index` applies.
:::

:::{prf:example}
:label: ex-mfi-heisenberg

The infinite dihedral group and the groups $\mathbb{C}^k\rtimes F$ with $F$ finite are Moore groups by {prf:ref}`cor-mfi-semidirect`. The hypothesis of finite index in {prf:ref}`thm-mfi-finite-index` cannot be dropped: the discrete Heisenberg group of integer upper triangular $3\times3$ matrices with ones on the diagonal has a normal Abelian subgroup isomorphic to $\mathbb{Z}^2$ with quotient $\mathbb{Z}$, but it has irreducible unitary representations of infinite dimension. Indeed, for irrational $\theta$, sending the two standard generators to the shift $e_n\mapsto e_{n+1}$ and to the multiplication operator $e_n\mapsto e^{2\pi in\theta}e_n$ on $\ell^2(\mathbb{Z})$ defines a representation; a bounded operator commuting with it commutes with the multiplication operator, whose eigenvalues are distinct, so it is diagonal, and it commutes with the shift, so it is a scalar.
:::

% formalisation-note
Every theorem, proposition, lemma and corollary of this entry is proved in Lean in the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/PedersenFellMooreRanks/Helpers) (commit `acd74a4`, Lean 4.33.0 with Mathlib), in the files `FiniteIndexMoore`, `MooreFiniteIndexCharacterization` and `Semidirect` of `Papers/PedersenFellMooreRanks/Helpers`; {prf:ref}`ex-mfi-heisenberg` is not formalised, apart from the statement that the two families of groups in its first sentence are Moore groups. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In the formalisation of {cite}`CodenottiLupiniMilizia2026` the results were two axioms in an earlier version, for {prf:ref}`lem-fmr-moore-finite-index` and {prf:ref}`lem-fmr-semidirect-moore`. Moore's structure theorem for Moore groups ({prf:ref}`lem-fmr-moore-structure`) is a different result; it is proved in [](#sec-mpl-projective-limits).
