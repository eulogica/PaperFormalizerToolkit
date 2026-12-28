---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-bgt-polish-spaces-borel-sets)=
# Polish spaces and Borel sets

Polish spaces are the separable completely metrizable spaces; with their Borel sets, their Baire category, the groups carrying such a topology and the actions of these groups, they form the setting of descriptive set theory.

The real line, the Cantor space $2^{\mathbb{N}}$ and the Baire space $\mathbb{N}^{\mathbb{N}}$ are Polish. So is the set of irrational numbers: the usual metric on it is not complete, but it is a $G_\delta$ subset of $\mathbb{R}$, hence Polish ({prf:ref}`prop-bgt-polish-subspaces`), and it is dense, hence comeagre ({prf:ref}`prop-bgt-meagre-ideal`). The group $S_\infty$ of all permutations of $\mathbb{N}$, with the topology of pointwise convergence, is a Polish group in which the open subgroups form a neighbourhood basis of the identity ({prf:ref}`def-bgt-nonarchimedean-group`).

This entry gathers the definitions and results of this kind that the formalised papers of the PaperFormalizer toolkit take from Mathlib. Lupini's paper on complexity classes of Polish subgroups {cite}`LupiniPolishSubgroupsArXiv2026` determines which classes of the Borel hierarchy contain the Polish subgroups of a Polish group, with sharper results for subgroups that are non-Archimedean in their own Polish topology, through ranks that are countable ordinals; its proofs use meagre sets and the Baire property, coset equivalence relations, analytic sets, and refinements of a Polish topology that keep its Borel sets. Codenotti and Lupini's paper on the universal valued Abelian groups of Niemiec {cite}`CodenottiLupiniNiemiec2026` applies the Baire category theorem in Polish spaces of values and in Polish groups, to show that generic values and topological generators form comeagre sets. Lupini's solution of Dixmier's problem on spectra of C*-algebras {cite}`LupiniDixmierSpectra2026` compares quotients of standard Borel spaces by orbit equivalence relations through measurable embeddings and a Schröder–Bernstein theorem; under the continuum hypothesis $2^{\aleph_0}=\aleph_1$ it builds isomorphisms of such quotients by a recursion of length $\omega_1$. The papers of Codenotti, Lupini and Milizia on Pedersen and Fell ranks of Moore groups {cite}`CodenottiLupiniMilizia2026` and of Lupini on (pre)liminary C*-algebras {cite}`LupiniPreliminary2026` use the Polish and Baire spaces, the continuity of Borel maps in a finer Polish topology and the countable ordinals of this entry.

This entry contains:

- [](#sec-bgt-polish-spaces): Polish spaces, $G_\delta$ sets, the Polish subspaces and products of Polish spaces, and Polish and non-Archimedean groups;

- [](#sec-bgt-borel-sets): measurable spaces, Borel sets and Borel maps, measurable embeddings and their Schröder–Bernstein theorem, {prf:ref}`thm-bgt-schroeder-bernstein`, quotient $\sigma$-algebras and countably separated spaces;

- [](#sec-bgt-baire-category): meagre and comeagre sets, the Baire category theorem, {prf:ref}`thm-bgt-baire-category`, its consequences in Baire spaces, and the Baire property;

- [](#sec-bgt-standard-borel): standard Borel spaces, the Lusin–Souslin theorem, {prf:ref}`thm-bgt-lusin-souslin`, finer Polish topologies with the same Borel sets, and analytic sets with the separation theorems of Lusin and Souslin;

- [](#sec-bgt-ordinals): ordinals, transfinite recursion, the alephs, the countable ordinals and the continuum;

- [](#sec-bgt-borel-hierarchy): the Borel hierarchy;

- [](#sec-bgt-group-actions): Polish $G$-spaces, orbit equivalence relations and coset equivalence relations.

The results are formalised in Lean, in Mathlib, and each statement links to its Mathlib declaration, except the statements on the Borel hierarchy, which Mathlib lacks at the commit used; {prf:ref}`prop-bgt-polish-subspaces` is formalised only in part.

(sec-bgt-polish-spaces)=
## Polish spaces and Polish groups

Separability and a compatible complete metric are the two hypotheses behind the results of this entry: the first supplies countable bases and countable separating families, the second the Baire category theorem.

:::{prf:definition} Polish space, Definition 3.1 of {cite}`Kechris1995`
:label: def-bgt-polish-space

A topological space $X$ is *completely metrizable* if its topology is induced by a metric $d$ for which $(X,d)$ is complete. A *Polish space* is a separable completely metrizable space. A metrizable space is separable if and only if it is second countable, so the Polish spaces are the second countable completely metrizable spaces.

Defined in Mathlib as [`PolishSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/MetricSpace/Polish.lean#L62-L69); Defined in Mathlib as [`TopologicalSpace.IsCompletelyMetrizableSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Metrizable/CompletelyMetrizable.lean#L154-L156); Defined in Mathlib as [`TopologicalSpace.upgradeIsCompletelyMetrizable`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Metrizable/CompletelyMetrizable.lean#L205-L208).
:::

:::{prf:definition} $G_\delta$ and $F_\sigma$ sets, Section 1.A of {cite}`Kechris1995`
:label: def-bgt-gdelta

A subset of a topological space $X$ is a *$G_\delta$ set* if it is the intersection of a sequence of open subsets of $X$, equivalently of a countable family of open subsets, the intersection of the empty family being $X$. It is an *$F_\sigma$ set* if its complement is a $G_\delta$ set, that is, if it is the union of a sequence of closed sets.

Defined in Mathlib as [`IsGδ`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/GDelta/Basic.lean#L63-L64); Defined in Mathlib as [`isGδ_iff_eq_iInter_nat`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/GDelta/Basic.lean#L90-L101).
:::

:::{prf:proposition}
:label: prop-bgt-gdelta-operations

Let $X$ and $Y$ be topological spaces.

1. Every open subset of $X$ is a $G_\delta$ set, and so are the intersection of a countable family of $G_\delta$ subsets of $X$ and the union of finitely many.
1. If $f\colon X\to Y$ is continuous and $B\subseteq Y$ is a $G_\delta$ set, then $f^{-1}(B)$ is a $G_\delta$ set.

1. If $X$ is metrizable, every closed subset of $X$ is a $G_\delta$ set (Proposition 3.7 of {cite}`Kechris1995`).

Formalised in Mathlib as [`IsOpen.isGδ`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/GDelta/Basic.lean#L67-L70); Formalised in Mathlib as [`IsGδ.iInter`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/GDelta/Basic.lean#L104-L109); Formalised in Mathlib as [`IsGδ.inter`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/GDelta/Basic.lean#L123-L125); Formalised in Mathlib as [`IsGδ.union`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/GDelta/Basic.lean#L128-L134); Formalised in Mathlib as [`IsGδ.biUnion`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/GDelta/Basic.lean#L145-L148); Formalised in Mathlib as [`IsGδ.preimage`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/GDelta/Basic.lean#L155-L161); Formalised in Mathlib as [`IsClosed.isGδ`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Separation/GDelta.lean#L111-L122).
:::

:::{prf:proposition} Proposition 3.3 and Theorem 3.11 of {cite}`Kechris1995`
:label: prop-bgt-polish-subspaces

1. A subspace of a Polish space is Polish if and only if it is a $G_\delta$ subset. In particular, closed subspaces and open subspaces of a Polish space are Polish.
1. A space that admits a closed embedding into a Polish space is Polish; in particular, a space homeomorphic to a Polish space is Polish.

1. The product of a finite or countable family of Polish spaces is Polish.

Formalised in part in Mathlib as [`IsClosed.polishSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/MetricSpace/Polish.lean#L97-L99); Formalised in part in Mathlib as [`IsOpen.polishSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/MetricSpace/Polish.lean#L245-L249); Formalised in part in Mathlib as [`Topology.IsClosedEmbedding.polishSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/MetricSpace/Polish.lean#L80-L88); Formalised in part in Mathlib as [`Equiv.polishSpace_induced`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/MetricSpace/Polish.lean#L91-L94); Formalised in part in Mathlib as [`TopologicalSpace.IsCompletelyMetrizableSpace.pi_countable`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Metrizable/CompletelyMetrizable.lean#L220-L223); Formalised in part in Mathlib as [`TopologicalSpace.IsCompletelyMetrizableSpace.prod`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Metrizable/CompletelyMetrizable.lean#L234-L238).
:::

:::{prf:example} Section 3.A of {cite}`Kechris1995`
:label: ex-bgt-polish-spaces

The spaces $\mathbb{R}^n$ and $[0,1]$ and every countable discrete space are Polish, and so are the Cantor space $2^{\mathbb{N}}$, the Baire space $\mathbb{N}^{\mathbb{N}}$ and the Hilbert cube $[0,1]^{\mathbb{N}}$, by {prf:ref}`prop-bgt-polish-subspaces` (3). The set $\mathbb{R}\setminus\mathbb{Q}$ of irrational numbers is the intersection of the open sets $\mathbb{R}\setminus\{q\}$, $q\in\mathbb{Q}$, so it is a Polish subspace of $\mathbb{R}$ by {prf:ref}`prop-bgt-polish-subspaces` (1), although the usual metric on it is not complete.
:::

:::{prf:definition} Polish group, Definition 9.2 of {cite}`Kechris1995`
:label: def-bgt-polish-group

A *topological group* is a group $G$ with a topology for which multiplication $G\times G\to G$ and inversion $G\to G$ are continuous. A *Polish group* is a topological group whose topology is Polish. The additive group $\mathbb{R}$, the countable discrete groups, the compact metrizable groups and the group $S_\infty$ of all permutations of $\mathbb{N}$, with the topology of pointwise convergence, are Polish groups; $S_\infty$ is a $G_\delta$ subset of $\mathbb{N}^{\mathbb{N}}$.

Defined in Mathlib as [`IsTopologicalGroup`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/Group/Defs.lean#L110-L111); Defined in Mathlib as [`PolishSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/MetricSpace/Polish.lean#L62-L69).
:::

:::{prf:definition} Non-Archimedean group, Section 2.4 of {cite}`Gao2009`
:label: def-bgt-nonarchimedean-group

A topological group $G$ is *non-Archimedean* if every neighbourhood of the identity contains an open subgroup of $G$, that is, if the open subgroups form a neighbourhood basis of the identity. The group $S_\infty$ is non-Archimedean: the pointwise stabilisers of the finite subsets of $\mathbb{N}$ are open subgroups and form a neighbourhood basis of the identity.

Defined in Mathlib as [`NonarchimedeanGroup`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/Nonarchimedean/Basic.lean#L43-L45).
:::

(sec-bgt-borel-sets)=
## Borel sets and measurable maps

A topology determines a $\sigma$-algebra, its Borel sets, and descriptive set theory often keeps only the $\sigma$-algebra. Measurable embeddings and quotient $\sigma$-algebras are the terms in which the Dixmier paper compares spectra.

:::{prf:definition} Measurable spaces, Section 10.A of {cite}`Kechris1995`
:label: def-bgt-measurable-space

A *$\sigma$-algebra* on a set $X$ is a family $\mathcal{S}$ of subsets of $X$ that contains $\emptyset$ and is closed under complements and countable unions; the pair $(X,\mathcal{S})$ is a *measurable space*, and the members of $\mathcal{S}$ are its *measurable sets*. A map $f\colon X\to Y$ between measurable spaces is *measurable* if $f^{-1}(B)$ is measurable for every measurable $B\subseteq Y$, and an *isomorphism* if it is bijective and $f$ and $f^{-1}$ are measurable. A subset $Y\subseteq X$ carries the *subspace $\sigma$-algebra* $\{A\cap Y:A\in\mathcal{S}\}$, and the product of a finite or countable family of measurable spaces carries the *product $\sigma$-algebra*, generated by the sets $\pi_i^{-1}(A)$ with $\pi_i$ a coordinate projection and $A$ measurable.

Defined in Mathlib as [`MeasurableSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/Defs.lean#L49-L61); Defined in Mathlib as [`MeasurableSet`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/Defs.lean#L64-L65); Defined in Mathlib as [`Measurable`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/Defs.lean#L493-L499); Defined in Mathlib as [`MeasurableEquiv`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/Embedding.lean#L179-L186); Defined in Mathlib as [`Subtype.instMeasurableSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/Constructions.lean#L185-L187); Defined in Mathlib as [`Prod.instMeasurableSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/Constructions.lean#L376-L378); Defined in Mathlib as [`MeasurableSpace.pi`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/Constructions.lean#L575-L576).
:::

:::{prf:definition} Borel sets and Borel maps, Sections 11.A and 11.C of {cite}`Kechris1995`
:label: def-bgt-borel-sets

The *Borel sets* of a topological space $X$ form the $\sigma$-algebra $\mathbf{B}(X)$ generated by the open sets; if $\tau$ is a topology on $X$, we also write $\mathbf{B}(\tau)$. A map between topological spaces is *Borel* if it is measurable for the Borel $\sigma$-algebras, and a *Borel isomorphism* if it is an isomorphism of these measurable spaces. A topological space is given its Borel $\sigma$-algebra whenever it is regarded as a measurable space.

Defined in Mathlib as [`borel`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean#L51-L52); Defined in Mathlib as [`BorelSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean#L113-L115); Defined in Mathlib as [`OpensMeasurableSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean#L107-L109).
:::

:::{prf:proposition}
:label: prop-bgt-continuous-borel

Let $X$ and $Y$ be topological spaces.

1. Open, closed, $G_\delta$ and $F_\sigma$ subsets of $X$ are Borel.
1. A map $f\colon X\to Y$ is Borel if and only if $f^{-1}(U)$ is Borel for every open $U\subseteq Y$. In particular, continuous maps are Borel.

Formalised in Mathlib, in a more general form, as [`IsOpen.measurableSet`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean#L222-L223); Formalised in Mathlib, in a more general form, as [`IsClosed.measurableSet`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean#L256-L257); Formalised in Mathlib, in a more general form, as [`IsGδ.measurableSet`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean#L248-L250); Formalised in Mathlib, in a more general form, as [`measurable_of_isOpen`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean#L304-L307); Formalised in Mathlib, in a more general form, as [`Continuous.measurable`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean#L492-L493).
:::

:::{prf:proof}

(1) The $\sigma$-algebra $\mathbf{B}(X)$ contains the open sets and is closed under complements and countable unions, hence under countable intersections. (2) Since preimages commute with complements and unions, the sets $B\subseteq Y$ with $f^{-1}(B)\in\mathbf{B}(X)$ form a $\sigma$-algebra. If it contains the open sets, it contains $\mathbf{B}(Y)$.
:::

:::{prf:proposition}
:label: prop-bgt-borel-products-subspaces

1. If $(X_i)_{i\in I}$ is a finite or countable family of second countable spaces, the Borel $\sigma$-algebra of $\prod_iX_i$ is the product of the Borel $\sigma$-algebras of the spaces $X_i$. In particular, this holds for Polish spaces $X_i$.
1. If $Y$ is a subspace of a topological space $X$, then $\mathbf{B}(Y)=\{B\cap Y:B\in\mathbf{B}(X)\}$.

Formalised in Mathlib, in a more general form, as [`Prod.borelSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean#L656-L658); Formalised in Mathlib, in a more general form, as [`Pi.borelSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean#L645-L648); Formalised in Mathlib, in a more general form, as [`Subtype.borelSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean#L187-L189).
:::

:::{prf:definition} Measurable embedding, Section 2.5 of {cite}`LupiniDixmierSpectra2026`
:label: def-bgt-measurable-embedding

A map $f\colon X\to Y$ between measurable spaces is a *measurable embedding* if it is injective and measurable and $f(A)$ is measurable for every measurable $A\subseteq X$. Equivalently, $f$ is injective, $f(X)$ is measurable, and $f$ is an isomorphism of $X$ with $f(X)$, the latter with the subspace $\sigma$-algebra; this is the form in which the Dixmier paper defines measurable embeddings. Isomorphisms are measurable embeddings, and so is the inclusion of a measurable subset with its subspace $\sigma$-algebra.

Defined in Mathlib as [`MeasurableEmbedding`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/Embedding.lean#L60-L68); Defined in Mathlib as [`MeasurableEmbedding.measurableSet_range`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/Embedding.lean#L92-L94); Defined in Mathlib as [`MeasurableEmbedding.equivRange`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/Embedding.lean#L703-L705); Defined in Mathlib as [`MeasurableEmbedding.of_measurable_inverse_on_range`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/Embedding.lean#L707-L713); Defined in Mathlib as [`MeasurableEquiv.measurableEmbedding`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/Embedding.lean#L349-L352); Defined in Mathlib as [`MeasurableEmbedding.subtype_coe`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/Embedding.lean#L87-L90).
:::

:::{prf:theorem} Schröder–Bernstein theorem for measurable embeddings, Lemma 2.11 of {cite}`LupiniDixmierSpectra2026`
:label: thm-bgt-schroeder-bernstein

Let $X$ and $Y$ be measurable spaces, and let $f\colon X\to Y$ and $g\colon Y\to X$ be measurable embeddings. There are measurable sets $A\subseteq X$ and $B\subseteq Y$ with $f(A)=Y\setminus B$ and $g(B)=X\setminus A$, and the map equal to $f$ on $A$ and to $g^{-1}$ on $X\setminus A$ is an isomorphism of $X$ with $Y$.

Formalised in Mathlib as [`MeasurableEmbedding.schroederBernstein`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/Embedding.lean#L721-L772).
:::

:::{prf:proof}

By definition, $f$ and $g$ map measurable sets to measurable sets. For $C\subseteq X$ put $F(C)=X\setminus g(Y\setminus f(C))$. The map $F$ sends measurable sets to measurable sets, and since $f$ and $g$ are injective, $F(\bigcap_nC_n)=\bigcap_nF(C_n)$ for every sequence $(C_n)$ of subsets of $X$. Let $A=\bigcap_nF^n(X)$, a measurable set. As $F^0(X)=X$ contains $F(X)$, we get $F(A)=\bigcap_nF^{n+1}(X)=A$. The set $B=Y\setminus f(A)$ is measurable, $f(A)=Y\setminus B$, and $g(B)=X\setminus F(A)=X\setminus A$. Hence the map $h$ equal to $f$ on $A$ and to $g^{-1}$ on $X\setminus A$ is a bijection of $X$ onto $Y$. Since $f$ restricts to an isomorphism of $A$ with $Y\setminus B$, and $g$ to an isomorphism of $B$ with $X\setminus A$, and all four sets are measurable, $h$ and $h^{-1}$ are measurable.
:::

:::{prf:definition} Quotient $\sigma$-algebra, Section 2.5 of {cite}`LupiniDixmierSpectra2026`
:label: def-bgt-quotient-sigma-algebra

Let $(X,\mathcal{S})$ be a measurable space, $E$ an equivalence relation on $X$, and $q\colon X\to X/E$ the map sending a point to its class. The *quotient $\sigma$-algebra* on $X/E$ consists of the sets $S\subseteq X/E$ with $q^{-1}(S)\in\mathcal{S}$. It is the largest $\sigma$-algebra on $X/E$ for which $q$ is measurable, and a map $h$ from $X/E$ to a measurable space is measurable if and only if $h\circ q$ is measurable.

Defined in Mathlib as [`Quotient.instMeasurableSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/Constructions.lean#L134-L138); Defined in Mathlib as [`measurableSet_quotient`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/Constructions.lean#L143-L145); Defined in Mathlib as [`measurable_from_quotient`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/Constructions.lean#L147-L151); Defined in Mathlib as [`measurable_quotient_mk”`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/Constructions.lean#L156-L159).
:::

:::{prf:definition} Countably separated measurable space
:label: def-bgt-countably-separated

A family $\mathcal{A}$ of subsets of a set $X$ *separates points* if for all distinct $x,y\in X$ some $A\in\mathcal{A}$ contains exactly one of $x$ and $y$. A measurable space is *countably separated* if some countable family of measurable sets separates its points.

Defined in Mathlib as [`MeasurableSpace.CountablySeparated`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/CountablyGenerated.lean#L320-L321); Defined in Mathlib as [`HasCountableSeparatingOn`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Order/Filter/CountableSeparatingOn.lean#L87-L89).
:::

:::{prf:proposition}
:label: prop-bgt-countably-separated-cantor

Let $X$ be a measurable space, and give the Cantor space $2^{\mathbb{N}}$ its Borel $\sigma$-algebra.

1. $X$ is countably separated if and only if there is an injective measurable map $X\to2^{\mathbb{N}}$.
1. If $X$ is countably separated, every singleton of $X$ is measurable.

Formalised in part in Mathlib as [`MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/CountablyGenerated.lean#L448-L452); Formalised in part in Mathlib as [`MeasurableSpace.measurableSingletonClass_of_countablySeparated`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/CountablyGenerated.lean#L457-L463).
:::

:::{prf:proof}

By {prf:ref}`prop-bgt-borel-products-subspaces`, the Borel $\sigma$-algebra of $2^{\mathbb{N}}$ is generated by the sets $V_n=\{y:y(n)=1\}$, and these sets separate points. (1) If measurable sets $A_n$ separate the points of $X$, the map $c\colon X\to2^{\mathbb{N}}$ with $c(x)(n)=1$ if and only if $x\in A_n$ is injective, and it is measurable because $c^{-1}(V_n)=A_n$. Conversely, if $c\colon X\to2^{\mathbb{N}}$ is injective and measurable, the measurable sets $c^{-1}(V_n)$ separate points. (2) If the measurable sets $A_n$ separate points and $x\in X$, then $\{x\}$ is the intersection of the sets $A_n$ that contain $x$ and of the complements of the others.
:::

(sec-bgt-baire-category)=
## Baire category and the Baire property

Meagre sets are the topological counterpart of null sets. In a nonempty Polish space a comeagre set is dense and nonempty, so a property that holds on a comeagre set has instances: this is how the Niemiec paper finds its generic values and generators, and the Polish subgroups paper argues in the same way throughout.

:::{prf:definition} Nowhere dense, meagre and comeagre sets, Section 8.A of {cite}`Kechris1995`
:label: def-bgt-meagre

A subset $A$ of a topological space $X$ is *nowhere dense* if its closure has empty interior. It is *meagre* if it is contained in the union of a sequence of nowhere dense sets, equivalently if it is the union of such a sequence, and *comeagre* if $X\setminus A$ is meagre.

Defined in Mathlib as [`IsNowhereDense`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/GDelta/Basic.lean#L200-L200); Defined in Mathlib as [`IsMeagre`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/GDelta/Basic.lean#L260-L260); Defined in Mathlib as [`residual`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/GDelta/Basic.lean#L170-L171); Defined in Mathlib as [`isMeagre_iff_countable_union_isNowhereDense`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/GDelta/Basic.lean#L296-L307).
:::

:::{prf:proposition} Section 8.A of {cite}`Kechris1995`
:label: prop-bgt-meagre-ideal

Let $X$ be a topological space.

1. The empty set and every nowhere dense set are meagre, every subset of a meagre set is meagre, and the union of a countable family of meagre sets is meagre.
1. A set $A\subseteq X$ is comeagre if and only if it contains the intersection of a sequence of dense open subsets of $X$. In particular, dense open sets and dense $G_\delta$ sets are comeagre, and the comeagre sets are closed under supersets and countable intersections.

Formalised in Mathlib as [`IsMeagre.empty`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/GDelta/Basic.lean#L263-L265); Formalised in Mathlib as [`IsNowhereDense.isMeagre`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/GDelta/Basic.lean#L315-L317); Formalised in Mathlib as [`IsMeagre.mono`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/GDelta/Basic.lean#L269-L270); Formalised in Mathlib as [`isMeagre_iUnion`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/GDelta/Basic.lean#L282-L285); Formalised in Mathlib as [`mem_residual_iff`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/GDelta/Basic.lean#L188-L191); Formalised in Mathlib as [`residual_of_dense_open`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/GDelta/Basic.lean#L177-L178); Formalised in Mathlib as [`residual_of_dense_Gδ`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/GDelta/Basic.lean#L181-L185); Formalised in Mathlib as [`countableInterFilter_residual`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/GDelta/Basic.lean#L173-L174).
:::

:::{prf:definition} Baire space, Proposition 8.1 and Definition 8.2 of {cite}`Kechris1995`
:label: def-bgt-baire-space

A topological space is a *Baire space* if the intersection of every sequence of dense open subsets of it is dense.

Defined in Mathlib as [`BaireSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Defs/Basic.lean#L232-L233).
:::

:::{prf:theorem} Baire category theorem, Theorem 8.4 of {cite}`Kechris1995`
:label: thm-bgt-baire-category

Every completely metrizable space, and in particular every Polish space, is a Baire space.

Formalised in Mathlib, in a more general form, as [`BaireSpace.of_completelyPseudoMetrizable`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Baire/CompleteMetrizable.lean#L26-L117); Formalised in Mathlib, in a more general form, as [`dense_iInter_of_isOpen`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Baire/Lemmas.lean#L142-L144).
:::

:::{prf:proposition}
:label: prop-bgt-comeagre-baire

Let $X$ be a Baire space.

1. A set $A\subseteq X$ is comeagre if and only if it contains a dense $G_\delta$ set. Every comeagre set is dense, and the intersection of two dense $G_\delta$ sets is a dense $G_\delta$ set.
1. No nonempty open subset of $X$ is meagre. If $X$ is nonempty, no comeagre subset of $X$ is meagre; in particular, every comeagre subset of $X$ is nonempty.

Formalised in Mathlib as [`mem_residual`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Baire/Lemmas.lean#L147-L154); Formalised in Mathlib as [`dense_of_mem_residual`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Baire/Lemmas.lean#L162-L164); Formalised in Mathlib as [`Dense.inter_of_Gδ`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Baire/Lemmas.lean#L197-L200); Formalised in Mathlib as [`not_isMeagre_of_isOpen`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Baire/Lemmas.lean#L170-L174); Formalised in Mathlib as [`not_isMeagre_of_mem_residual`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Baire/Lemmas.lean#L270-L274).
:::

:::{prf:proof}

(1) By {prf:ref}`prop-bgt-meagre-ideal`, a comeagre set contains the intersection of a sequence of dense open sets, which is a $G_\delta$ set and, as $X$ is a Baire space, dense; conversely, dense $G_\delta$ sets are comeagre. Hence comeagre sets are dense. The intersection of two dense $G_\delta$ sets is a $G_\delta$ set by {prf:ref}`prop-bgt-gdelta-operations` and comeagre by {prf:ref}`prop-bgt-meagre-ideal`, hence dense. (2) If a nonempty open set $U$ were meagre, $X\setminus U$ would be comeagre, hence dense, although it misses $U$. If $A$ is both comeagre and meagre, then $\emptyset=A\cap(X\setminus A)$ is comeagre, hence dense, so $X$ is empty.
:::

:::{prf:proposition}
:label: prop-bgt-meagre-open-maps

Let $f\colon X\to Y$ be a continuous open map between topological spaces. If $B\subseteq Y$ is meagre, then $f^{-1}(B)$ is meagre; equivalently, the preimage of a comeagre subset of $Y$ is comeagre in $X$.

Formalised in Mathlib as [`IsMeagre.preimage_of_isOpenMap`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Baire/BaireMeasurable.lean#L172-L174); Formalised in Mathlib as [`tendsto_residual_of_isOpenMap`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Baire/BaireMeasurable.lean#L165-L169).
:::

:::{prf:proof}

The closure of a nowhere dense set is closed and nowhere dense, so $B$ is contained in the union of a sequence of closed nowhere dense sets $N_n$. Each $f^{-1}(N_n)$ is closed, and its interior $U$ is empty, for otherwise $f(U)$ would be a nonempty open subset of $N_n$. So each $f^{-1}(N_n)$ is nowhere dense, and $f^{-1}(B)\subseteq\bigcup_nf^{-1}(N_n)$ is meagre.
:::

:::{prf:definition} Baire property, Section 8.F of {cite}`Kechris1995`
:label: def-bgt-baire-property

A subset $A$ of a topological space $X$ has the *Baire property* if there is an open set $U\subseteq X$ such that the symmetric difference $A\mathbin{\triangle}U=(A\setminus U)\cup(U\setminus A)$ is meagre.

Defined in Mathlib as [`BaireMeasurableSet`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Baire/BaireMeasurable.lean#L64-L65); Defined in Mathlib as [`BaireMeasurableSet.iff_residualEq_isOpen`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Baire/BaireMeasurable.lean#L155-L157).
:::

:::{prf:proposition}
:label: prop-bgt-baire-property

Let $X$ and $Y$ be topological spaces.

1. The subsets of $X$ with the Baire property form a $\sigma$-algebra that contains the open sets and the meagre sets; in particular, every Borel set has the Baire property (Proposition 8.22 of {cite}`Kechris1995`).
1. A set $A\subseteq X$ has the Baire property if and only if there is a Borel set $B\subseteq X$ such that $A\mathbin{\triangle}B$ is meagre.

1. If $f\colon X\to Y$ is continuous and open and $B\subseteq Y$ has the Baire property, then $f^{-1}(B)$ has the Baire property.

Formalised in Mathlib as [`BaireMeasurableSet.compl`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Baire/BaireMeasurable.lean#L83-L83); Formalised in Mathlib as [`BaireMeasurableSet.iUnion`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Baire/BaireMeasurable.lean#L90-L92); Formalised in Mathlib as [`IsOpen.baireMeasurableSet`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Baire/BaireMeasurable.lean#L79-L81); Formalised in Mathlib as [`IsMeagre.baireMeasurableSet`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Baire/BaireMeasurable.lean#L87-L88); Formalised in Mathlib as [`MeasurableSet.baireMeasurableSet`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Baire/BaireMeasurable.lean#L74-L77); Formalised in Mathlib as [`BaireMeasurableSet.residualEq_isOpen`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Baire/BaireMeasurable.lean#L147-L152); Formalised in Mathlib as [`BaireMeasurableSet.preimage`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Baire/BaireMeasurable.lean#L177-L182).
:::

:::{prf:proof}

(1) is (Proposition 8.22 of {cite}`Kechris1995`). (2) Open sets are Borel, which gives one direction. Conversely, if $B$ is Borel and $A\mathbin{\triangle}B$ is meagre, (1) gives an open set $U$ with $B\mathbin{\triangle}U$ meagre, and $A\mathbin{\triangle}U\subseteq(A\mathbin{\triangle}B)\cup(B\mathbin{\triangle}U)$ is meagre by {prf:ref}`prop-bgt-meagre-ideal`. (3) If $U\subseteq Y$ is open and $B\mathbin{\triangle}U$ is meagre, then $f^{-1}(U)$ is open and $f^{-1}(B)\mathbin{\triangle}f^{-1}(U)=f^{-1}(B\mathbin{\triangle}U)$ is meagre by {prf:ref}`prop-bgt-meagre-open-maps`.
:::

(sec-bgt-standard-borel)=
## Standard Borel spaces and analytic sets

A standard Borel space keeps only the Borel sets of a Polish topology. The Lusin–Souslin theorem makes this category rigid: a Borel injection is an isomorphism onto a Borel image, and refining a Polish topology does not change its Borel sets.

:::{prf:definition} Standard Borel space, Definition 12.5 of {cite}`Kechris1995`
:label: def-bgt-standard-borel

A measurable space $(X,\mathcal{S})$ is *standard Borel* if there is a Polish topology on $X$ whose Borel $\sigma$-algebra is $\mathcal{S}$; equivalently, if it is isomorphic to $(Y,\mathbf{B}(Y))$ for some Polish space $Y$.

Defined in Mathlib as [`StandardBorelSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L81-L83); Defined in Mathlib as [`upgradeStandardBorel`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L98-L101); Defined in Mathlib as [`eq_borel_upgradeStandardBorel`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L105-L108).
:::

:::{prf:proposition}
:label: prop-bgt-standard-borel-closure

1. Every Polish space, with its Borel $\sigma$-algebra, is a standard Borel space.
1. The product of a finite or countable family of standard Borel spaces is standard Borel (Section 12.B of {cite}`Kechris1995`).

1. A Borel subset of a standard Borel space, with the subspace $\sigma$-algebra, is standard Borel (Corollary 13.4 of {cite}`Kechris1995`).
1. A standard Borel space is countably separated, its $\sigma$-algebra is generated by a countable family of sets, and its singletons are measurable.

Formalised in Mathlib as [`standardBorel_of_polish`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L117-L120); Formalised in Mathlib as [`StandardBorelSpace.prod`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L146-L149); Formalised in Mathlib as [`StandardBorelSpace.pi_countable`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L152-L159); Formalised in Mathlib as [`MeasurableSet.standardBorel`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L1108-L1112); Formalised in Mathlib as [`countablyGenerated_of_standardBorel`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L128-L133); Formalised in Mathlib as [`measurableSingleton_of_standardBorel`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L134-L137); Formalised in Mathlib as [`MeasurableSpace.separatesPoints_of_measurableSingletonClass`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/CountablyGenerated.lean#L354-L359); Formalised in Mathlib as [`MeasurableSpace.countablySeparated_of_separatesPoints`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/CountablyGenerated.lean#L380-L386).
:::

:::{prf:proof}

(1) is the definition. (2) Choose Polish topologies inducing the $\sigma$-algebras of the factors. Their product is Polish by {prf:ref}`prop-bgt-polish-subspaces`, and its Borel $\sigma$-algebra is the product $\sigma$-algebra by {prf:ref}`prop-bgt-borel-products-subspaces`. (3) is (Corollary 13.4 of {cite}`Kechris1995`). (4) Let $(U_n)$ be a countable basis of a Polish topology inducing the $\sigma$-algebra. The sets $U_n$ generate the Borel sets, since every open set is a union of some of them, and they separate points, since the topology is Hausdorff; singletons are closed, hence measurable.
:::

:::{prf:theorem} Lusin–Souslin theorem, Theorem 15.1 and Corollary 15.2 of {cite}`Kechris1995`
:label: thm-bgt-lusin-souslin

Let $X$ be a standard Borel space, $Y$ a countably separated measurable space, for instance a standard Borel space, and $f\colon X\to Y$ a measurable map. If $A\subseteq X$ is Borel and $f$ is injective on $A$, then $f(A)$ is measurable. Consequently, every injective measurable map from $X$ to $Y$ is a measurable embedding, and two standard Borel spaces that admit Borel injections into each other are Borel isomorphic (Theorem 15.7 of {cite}`Kechris1995`).

Formalised in Mathlib as [`MeasurableSet.image_of_measurable_injOn`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L834-L850); Formalised in Mathlib as [`Measurable.measurableEmbedding`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L881-L887); Formalised in Mathlib as [`PolishSpace.borelSchroederBernstein`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L1125-L1129).
:::

:::{prf:proof}

If $Y$ is standard Borel, the first assertion is (Theorem 15.1 and Corollary 15.2 of {cite}`Kechris1995`). In general, {prf:ref}`prop-bgt-countably-separated-cantor` gives an injective measurable map $c\colon Y\to2^{\mathbb{N}}$. Then $c\circ f$ is injective on $A$ and $2^{\mathbb{N}}$ is standard Borel, so $c(f(A))$ is Borel, and $f(A)=c^{-1}(c(f(A)))$ is measurable. The second assertion follows, since the measurable subsets of $X$ are its Borel sets. For the third, standard Borel spaces are countably separated by {prf:ref}`prop-bgt-standard-borel-closure`, so the two Borel injections are measurable embeddings, and {prf:ref}`thm-bgt-schroeder-bernstein` applies.
:::

:::{prf:corollary}
:label: cor-bgt-finer-topology-borel

Let $\tau\subseteq\tau'$ be Polish topologies on a set $X$. Then $\mathbf{B}(\tau)=\mathbf{B}(\tau')$.

Formalised in Mathlib as [`MeasureTheory.borel_eq_borel_of_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L890-L899).
:::

:::{prf:proof}

Every $\tau$-open set is $\tau'$-open, so $\mathbf{B}(\tau)\subseteq\mathbf{B}(\tau')$. Conversely, the identity map from $(X,\tau')$ to $(X,\tau)$ is continuous, hence Borel by {prf:ref}`prop-bgt-continuous-borel`, and injective. Both spaces are standard Borel by {prf:ref}`prop-bgt-standard-borel-closure`, so {prf:ref}`thm-bgt-lusin-souslin` shows that every $\tau'$-Borel set, which is its own image under the identity, is $\tau$-Borel.
:::

:::{prf:theorem} Theorem 13.11 of {cite}`Kechris1995`
:label: thm-bgt-borel-map-continuous

Let $(X,\tau)$ be a Polish space, $Y$ a second countable space and $f\colon X\to Y$ a Borel map. There is a Polish topology $\tau'\supseteq\tau$ on $X$ for which $f$ is continuous; by {prf:ref}`cor-bgt-finer-topology-borel`, $\tau'$ has the same Borel sets as $\tau$.

Formalised in Mathlib, in a more general form, as [`Measurable.exists_continuous`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L329-L347); Formalised in Mathlib, in a more general form, as [`MeasureTheory.borel_eq_borel_of_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L890-L899).
:::

:::{prf:definition} Analytic sets, Definition 14.1 of {cite}`Kechris1995`
:label: def-bgt-analytic

A subset $A$ of a Polish space $X$ is *analytic* if there are a Polish space $Y$ and a continuous map $f\colon Y\to X$ with $f(Y)=A$; equivalently, $A$ is empty or the image of a continuous map from $\mathbb{N}^{\mathbb{N}}$ to $X$. A set is *coanalytic* if its complement is analytic.

Defined in Mathlib as [`MeasureTheory.AnalyticSet`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L184-L185); Defined in Mathlib as [`MeasureTheory.analyticSet_iff_exists_polishSpace_range`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L210-L224).
:::

:::{prf:proposition} Section 14.A and Proposition 14.4 of {cite}`Kechris1995`
:label: prop-bgt-analytic-images

Let $X$ be a standard Borel space, $Y$ a Polish space and $f\colon X\to Y$ a Borel map. For every Borel set $A\subseteq X$, the image $f(A)$ is analytic. In particular, every Borel subset of a Polish space is analytic.

Formalised in Mathlib, in a more general form, as [`MeasurableSet.analyticSet_image`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L351-L361); Formalised in Mathlib, in a more general form, as [`MeasurableSet.analyticSet`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L315-L325).
:::

:::{prf:theorem} Lusin separation theorem, Theorem 14.7 of {cite}`Kechris1995`
:label: thm-bgt-lusin-separation

Let $X$ be a Polish space and $A,B\subseteq X$ disjoint analytic sets. There is a Borel set $C\subseteq X$ with $A\subseteq C$ and $C\cap B=\emptyset$.

Formalised in Mathlib, in a more general form, as [`MeasureTheory.AnalyticSet.measurablySeparable`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L510-L518); Formalised in Mathlib, in a more general form, as [`MeasureTheory.MeasurablySeparable`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L378-L379).
:::

:::{prf:corollary} Souslin's theorem, Theorem 14.11 of {cite}`Kechris1995`
:label: cor-bgt-souslin

Let $X$ be a Polish space. A set $A\subseteq X$ is Borel if and only if it is both analytic and coanalytic.

Formalised in Mathlib, in a more general form, as [`MeasureTheory.AnalyticSet.measurableSet_of_compl`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L522-L526); Formalised in Mathlib, in a more general form, as [`MeasurableSet.analyticSet`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L315-L325).
:::

:::{prf:proof}

Borel sets and their complements are analytic by {prf:ref}`prop-bgt-analytic-images`. If $A$ and $X\setminus A$ are analytic, {prf:ref}`thm-bgt-lusin-separation` gives a Borel set $C$ with $A\subseteq C$ and $C\cap(X\setminus A)=\emptyset$, that is, $A=C$.
:::

(sec-bgt-ordinals)=
## Ordinals and cardinals

Ranks of Borel sets and of subgroups are countable ordinals, and the continuum hypothesis of the Dixmier paper is a statement about cardinals. This section fixes the vocabulary.

:::{prf:definition} Ordinals, Definitions 2.9 and 2.10 of {cite}`Jech2003`
:label: def-bgt-ordinal

A set is *transitive* if each of its elements is a subset of it, and an *ordinal* is a transitive set that is well-ordered by $\in$; ordinals are compared by $\alpha<\beta$ if $\alpha\in\beta$. Every well-ordered set is isomorphic to exactly one ordinal, its *order type*. The *successor* of an ordinal $\alpha$ is $\alpha+1=\alpha\cup\{\alpha\}$, and an ordinal is a *limit ordinal* if it is neither $0=\emptyset$ nor a successor. The least limit ordinal is $\omega$, the order type of $\mathbb{N}$. The *sum* $\alpha+\beta$ is the order type of the disjoint union of $\alpha$ and $\beta$, ordered so that every element of $\alpha$ precedes every element of $\beta$.

Defined in Mathlib as [`Ordinal`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Ordinal/Basic.lean#L105-L106); Defined in Mathlib as [`Ordinal.type`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Ordinal/Basic.lean#L142-L143); Defined in Mathlib as [`Order.IsSuccLimit`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Order/SuccPred/Limit.lean#L90-L94); Defined in Mathlib as [`Ordinal.omega0`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Ordinal/Basic.lean#L795-L799).
:::

:::{prf:proposition} Transfinite induction and recursion, Theorems 2.14 and 2.15 of {cite}`Jech2003`
:label: prop-bgt-transfinite-induction

1. Every ordinal is $0$, a successor ordinal or a limit ordinal.
1. If a class $C$ of ordinals contains $0$, contains $\alpha+1$ whenever it contains $\alpha$, and contains every limit ordinal $\lambda$ such that it contains every $\xi<\lambda$, then $C$ contains every ordinal.

1. Given a set $a$ and operations $S$ and $L$, there is exactly one function $F$ on the ordinals with $F(0)=a$, with $F(\alpha+1)=S(\alpha,F(\alpha))$ for every ordinal $\alpha$, and with $F(\lambda)=L(\lambda,F|\lambda)$ for every limit ordinal $\lambda$, where $F|\lambda$ is the restriction of $F$ to $\lambda$.

Formalised in part in Mathlib as [`Ordinal.zero_or_succ_or_isSuccLimit`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Ordinal/Arithmetic.lean#L149-L150); Formalised in part in Mathlib as [`Ordinal.limitRecOn`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Ordinal/Arithmetic.lean#L158-L163); Formalised in part in Mathlib as [`Ordinal.limitRecOn_zero`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Ordinal/Arithmetic.lean#L164-L167); Formalised in part in Mathlib as [`Ordinal.limitRecOn_add_one`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Ordinal/Arithmetic.lean#L168-L172); Formalised in part in Mathlib as [`Ordinal.limitRecOn_limit`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Ordinal/Arithmetic.lean#L178-L180).
:::

:::{prf:definition} Cardinals, alephs and the continuum, p. 30 and p. 37 of {cite}`Jech2003`
:label: def-bgt-cardinal

The *cardinality* $|X|$ of a set $X$ is the least ordinal in bijection with $X$; the ordinals of this form are the *cardinals*, and $X$ is *countable* if $|X|\le\aleph_0=\omega$. For every ordinal $\alpha$ the infinite cardinal $\aleph_\alpha$, written $\omega_\alpha$ when it is used as an ordinal, is defined by recursion: $\aleph_0=\omega$, $\aleph_{\alpha+1}$ is the least cardinal greater than $\aleph_\alpha$, and $\aleph_\lambda$ is the supremum of the cardinals $\aleph_\alpha$, $\alpha<\lambda$, for a limit ordinal $\lambda$. Thus $\omega_1$ is the least uncountable ordinal. The *continuum* is $\mathfrak{c}=2^{\aleph_0}=|\mathcal{P}(\mathbb{N})|$, and the *continuum hypothesis* is the statement $2^{\aleph_0}=\aleph_1$.

Defined in Mathlib as [`Cardinal`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Cardinal/Defs.lean#L81-L82); Defined in Mathlib as [`Cardinal.mk`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Cardinal/Defs.lean#L87-L91); Defined in Mathlib as [`Cardinal.ord`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Ordinal/Basic.lean#L1039-L1045); Defined in Mathlib as [`Ordinal.card`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Ordinal/Basic.lean#L598-L601); Defined in Mathlib as [`Cardinal.aleph0`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Cardinal/Defs.lean#L478-L482); Defined in Mathlib as [`Cardinal.aleph`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Cardinal/Aleph.lean#L414-L418); Defined in Mathlib as [`Ordinal.omega`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Cardinal/Aleph.lean#L205-L209); Defined in Mathlib as [`Cardinal.ord_aleph`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Cardinal/Aleph.lean#L436-L437); Defined in Mathlib as [`Cardinal.continuum`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Cardinal/Continuum.lean#L31-L36).
:::

:::{prf:proposition}
:label: prop-bgt-countable-ordinals

Let $\alpha$ and $\beta$ be ordinals.

1. $\beta<\omega_\alpha$ if and only if $|\beta|<\aleph_\alpha$. In particular, $\beta<\omega_1$ if and only if $\beta$ is countable, and a cardinal $\kappa$ satisfies $\kappa<\aleph_1$ if and only if $\kappa\le\aleph_0$.
1. Every $\omega_\alpha$ is a limit ordinal, and $\omega<\omega_1$.

1. The supremum of a countable set of countable ordinals is a countable ordinal.
1. Every limit ordinal $\lambda$ satisfies $\omega\le\lambda$, and $1+\beta=\beta$ for every $\beta\ge\omega$.

1. The set of ordinals smaller than $\alpha$ has cardinality $|\alpha|$.

Formalised in Mathlib as [`Cardinal.lt_omega_iff_card_lt`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Cardinal/Aleph.lean#L522-L525); Formalised in Mathlib as [`Cardinal.lt_aleph_one_iff`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Cardinal/Aleph.lean#L534-L535); Formalised in Mathlib as [`Cardinal.mk_le_aleph0_iff`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Cardinal/Basic.lean#L442-L445); Formalised in Mathlib as [`Cardinal.isSuccLimit_omega`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Cardinal/Aleph.lean#L508-L512); Formalised in Mathlib as [`Ordinal.omega0_lt_omega_one`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Cardinal/Aleph.lean#L252-L254); Formalised in Mathlib as [`Ordinal.iSup_lt_omega_one`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Cardinal/Regular.lean#L100-L105); Formalised in Mathlib as [`Ordinal.omega0_le_of_isSuccLimit`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Ordinal/Arithmetic.lean#L955-L956); Formalised in Mathlib as [`Ordinal.one_add_of_omega0_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Ordinal/Arithmetic.lean#L977-L978); Formalised in Mathlib as [`Cardinal.mk_Iio_ordinal`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Ordinal/Basic.lean#L785-L790).
:::

:::{prf:proof}

(1) The ordinal $\omega_\alpha$ is the least ordinal of cardinality $\aleph_\alpha$. If $\beta<\omega_\alpha$, then $\beta\subseteq\omega_\alpha$, so $|\beta|\le\aleph_\alpha$, and $|\beta|\ne\aleph_\alpha$ by minimality; if $\beta\ge\omega_\alpha$, then $|\beta|\ge\aleph_\alpha$. The rest follows because $\aleph_1$ is the least cardinal greater than $\aleph_0$. (2) An infinite ordinal $\gamma$ is in bijection with $\gamma+1$, so the least ordinal of a given infinite cardinality is not a successor; and $\omega$ is countable. (3) The supremum of a set of ordinals is its union, and a countable union of countable sets is countable. (4) The first assertion holds because $\omega$ is the least limit ordinal. If $\beta\ge\omega$, then $\beta=\omega+\delta$ for some ordinal $\delta$, and $1+\beta=(1+\omega)+\delta=\omega+\delta=\beta$, since $1+\omega$ is the order type of $\mathbb{N}$ with one point added below, which is again $\omega$. (5) The set of ordinals smaller than $\alpha$ is $\alpha$ itself.
:::

:::{prf:proposition} (4.1), p. 37, and Theorem 4.1 of {cite}`Jech2003`
:label: prop-bgt-continuum

$|\mathbb{R}|=\mathfrak{c}$ and $\aleph_0<\mathfrak{c}$. Hence $\aleph_1\le\mathfrak{c}$, and the continuum hypothesis says that $\mathbb{R}$ is in bijection with $\omega_1$.

Formalised in Mathlib as [`Cardinal.mk_real`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Real/Cardinality.lean#L185-L195); Formalised in Mathlib as [`Cardinal.aleph0_lt_continuum`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Cardinal/Continuum.lean#L65-L66); Formalised in Mathlib as [`Cardinal.aleph_one_le_continuum`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Cardinal/Continuum.lean#L85-L89); Formalised in Mathlib as [`Cardinal.two_power_aleph0`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/SetTheory/Cardinal/Continuum.lean#L37-L40).
:::

(sec-bgt-borel-hierarchy)=
## The Borel hierarchy

Sorting Borel sets by the number of alternations of countable unions and complements needed to obtain them from open sets gives the Borel hierarchy, indexed by the countable ordinals. The Polish subgroups paper classifies Polish subgroups by their position in it.

:::{prf:definition} Borel hierarchy, Section 11.B of {cite}`Kechris1995`
:label: def-bgt-borel-hierarchy

Let $X$ be a metrizable space. For $1\le\xi<\omega_1$ define by transfinite recursion

$$
\boldsymbol{\Sigma}^0_1(X)=\{U\subseteq X:U\text{ is open}\},\qquad
\boldsymbol{\Pi}^0_\xi(X)=\{X\setminus A:A\in\boldsymbol{\Sigma}^0_\xi(X)\},
$$

and, for $\xi>1$, let $\boldsymbol{\Sigma}^0_\xi(X)$ consist of the sets $\bigcup_nA_n$ with $A_n\in\boldsymbol{\Pi}^0_{\xi_n}(X)$ for some $1\le\xi_n<\xi$. Put $\boldsymbol{\Delta}^0_\xi(X)=\boldsymbol{\Sigma}^0_\xi(X)\cap\boldsymbol{\Pi}^0_\xi(X)$. Thus $\boldsymbol{\Sigma}^0_1$ and $\boldsymbol{\Pi}^0_1$ consist of the open and the closed sets, and $\boldsymbol{\Sigma}^0_2$ and $\boldsymbol{\Pi}^0_2$ of the $F_\sigma$ and the $G_\delta$ sets.
:::

:::{prf:proposition} Section 11.B, Proposition 22.1 and Theorem 22.4 of {cite}`Kechris1995`
:label: prop-bgt-borel-hierarchy

Let $X$ be a metrizable space and $1\le\xi<\omega_1$.

1. $\boldsymbol{\Sigma}^0_\xi(X)\cup\boldsymbol{\Pi}^0_\xi(X)\subseteq\boldsymbol{\Delta}^0_{\xi+1}(X)$, and $\mathbf{B}(X)$ is the union of the classes $\boldsymbol{\Sigma}^0_\eta(X)$, $1\le\eta<\omega_1$.
1. The classes $\boldsymbol{\Sigma}^0_\xi(X)$, $\boldsymbol{\Pi}^0_\xi(X)$ and $\boldsymbol{\Delta}^0_\xi(X)$ are closed under finite unions, finite intersections and preimages by continuous maps between metrizable spaces; $\boldsymbol{\Sigma}^0_\xi(X)$ is closed under countable unions, $\boldsymbol{\Pi}^0_\xi(X)$ under countable intersections, and $\boldsymbol{\Delta}^0_\xi(X)$ under complements.

1. If $X$ is an uncountable Polish space, then $\boldsymbol{\Sigma}^0_\xi(X)\ne\boldsymbol{\Pi}^0_\xi(X)$, so that $\boldsymbol{\Delta}^0_\xi(X)\subsetneq\boldsymbol{\Sigma}^0_\xi(X)\subsetneq\boldsymbol{\Delta}^0_{\xi+1}(X)$.
:::

(sec-bgt-group-actions)=
## Group actions and orbit equivalence relations

Polish groups enter descriptive set theory through their actions. In the Dixmier paper the spectrum of a separable C*-algebra is the quotient of a Polish space of irreducible representations by unitary equivalence, the orbit equivalence relation of a unitary group, and in the Polish subgroups paper a subgroup is studied through its coset equivalence relation.

:::{prf:definition} Polish $G$-spaces and orbit equivalence relations, Section 3.1 of {cite}`Gao2009`
:label: def-bgt-polish-g-space

An *action* of a group $G$ on a set $X$ is a map $G\times X\to X$, $(g,x)\mapsto g\cdot x$, with $1\cdot x=x$ and $g\cdot(h\cdot x)=(gh)\cdot x$. If $G$ is a Polish group, a *Polish $G$-space* is a Polish space $X$ with an action of $G$ that is continuous as a map $G\times X\to X$ (Section 2.1 of {cite}`BeckerKechris1996`). The *orbit* of $x\in X$ is $G\cdot x=\{g\cdot x:g\in G\}$, and the *orbit equivalence relation* $E^X_G$ relates $x$ and $y$ if $y\in G\cdot x$. The orbit space $X/G=X/E^X_G$ of a Polish $G$-space carries the quotient $\sigma$-algebra of $\mathbf{B}(X)$; more generally, the quotient of a standard Borel space by an equivalence relation that is a Borel subset of $X\times X$, with the quotient $\sigma$-algebra, is a *quotient Borel space* (Section 2.5 of {cite}`LupiniDixmierSpectra2026`).

Defined in Mathlib as [`MulAction`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Group/Action/Defs.lean#L135-L137); Defined in Mathlib as [`ContinuousSMul`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/MulAction.lean#L46-L51); Defined in Mathlib as [`MulAction.orbit`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/GroupTheory/GroupAction/Defs.lean#L49-L50); Defined in Mathlib as [`MulAction.orbitRel`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/GroupTheory/GroupAction/Defs.lean#L282-L284); Defined in Mathlib as [`MulAction.orbitRel_apply`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/GroupTheory/GroupAction/Defs.lean#L289-L290); Defined in Mathlib as [`MulAction.orbitRel.Quotient`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/GroupTheory/GroupAction/Defs.lean#L344-L345); Defined in Mathlib as [`Quotient.instMeasurableSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/MeasurableSpace/Constructions.lean#L134-L138).
:::

:::{prf:definition} Coset equivalence relation
:label: def-bgt-coset-equivalence

Let $H$ be a subgroup of a group $G$. The *left coset relation* of $H$ relates $x,y\in G$ if $x^{-1}y\in H$, that is, if $xH=yH$; its classes are the left cosets of $H$, and its quotient is $G/H$. It is the orbit equivalence relation of the action of $H$ on $G$ given by $h\cdot x=xh^{-1}$. If $G$ is a topological group and $H$ carries a group topology for which the inclusion $H\to G$ is continuous, for instance the subspace topology, this action is continuous.

Defined in Mathlib as [`QuotientGroup.leftRel`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/GroupTheory/Coset/Defs.lean#L66-L67); Defined in Mathlib as [`QuotientGroup.leftRel_apply`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/GroupTheory/Coset/Defs.lean#L71-L79).
:::

% formalisation-note

The statements of this entry are formalised in Mathlib, the mathematical library of Lean 4 ([leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d), commit `db584cd6d46c92f209a44c0f1c829460d327499d`, the commit pinned by the PaperFormalizer toolkit, with Lean 4.33.0), released under the Apache License 2.0; as Mathlib background they rest on no axiom beyond those of Lean. Some statements are not formalised, or only in part, at this commit. Mathlib has no Borel hierarchy, so {prf:ref}`def-bgt-borel-hierarchy` and {prf:ref}`prop-bgt-borel-hierarchy` have no Mathlib counterpart; the formalisation of {cite}`LupiniPolishSubgroupsArXiv2026` defines the hierarchy itself, by the recursion of {prf:ref}`def-bgt-borel-hierarchy`. Mathlib does not prove that $G_\delta$ subspaces of Polish spaces are Polish, nor the converse, in {prf:ref}`prop-bgt-polish-subspaces` (1); the same formalisation proves the first of these for its own use. Mathlib does not state the uniqueness in {prf:ref}`prop-bgt-transfinite-induction` (3) or the converse in {prf:ref}`prop-bgt-countably-separated-cantor` (1), both of which follow at once from what it does state. Tau Ceti ([TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti), commits `a6027b1d24fcb935c53bd5b50d11b40991cda418` and `7550358f47732d3a41117cdb6dc90d7aae03dcad`, also under the Apache License 2.0) contributes no declaration to this entry: the papers take these notions from Mathlib alone. The toolkit vendors part of Tau Ceti, from these two commits, in `Papers/PedersenFellMooreRanks/Helpers/External/TauCeti`; that copy concerns representations of compact groups, completions of C*-algebras and Haar measure, not the topics of this entry. The formalised papers that use this entry are in `Papers/ComplexityPolishSubgroups20261115`, `Papers/NiemiecUniversalGroups260925151v1`, `Papers/DixmierSpectra260926319v2`, `Papers/PedersenFellMooreRanks` and `Papers/LiminaryCharacterization20261113` of the toolkit, at commit `fdd2ef93c54e5afc60b4aab396a30083c38550fe`.
