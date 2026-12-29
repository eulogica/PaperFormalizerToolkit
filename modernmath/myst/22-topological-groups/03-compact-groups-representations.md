---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-bgg-compact-groups-representations)=
# Haar measure and representations of compact groups

A compact group carries a unique invariant regular Borel probability measure, its normalised Haar measure, and averaging over this measure makes every finite-dimensional continuous representation of the group equivalent to a unitary one.

This entry gathers the background on topological groups and their
representations that two formalised preprints take from Mathlib and from Tau
Ceti. The preprint of LogicArtificialis with Alessandro Codenotti and Francesco
Milizia on Pedersen and Fell ranks of Moore groups
{cite}`CodenottiLupiniMilizia2026` realises its rank pairs with finite groups,
the group $SU(2)$, the infinite dihedral group and semidirect products
$\mathbb{C}^d\rtimes F$ with $F$ finite; it needs the Haar measure for the group
algebra $L^1(G)$, the dual group of a locally compact abelian group, unitary
representations, unitarisation of representations of compact groups and the
irreducible representations of $SU(2)$. The preprint of LogicArtificialis with
Alessandro Codenotti on the universal valued abelian groups of Niemiec
{cite}`CodenottiLupiniNiemiec2026` works with group norms (called values there), the
completions of the metrics they define, the normalised Haar measures of finite
groups and amenability. For example, the group $SU(2)$ acts on the space of
homogeneous polynomials of degree $d$ in two variables; this representation is
irreducible of dimension $d+1$, and averaging an inner product over $SU(2)$
makes it unitary ({prf:ref}`cor-bgg-su2-unitary-irreducibles`). So $SU(2)$ has
irreducible unitary representations of every finite dimension, which is why its
Pedersen rank is $\omega$ (Section 6.2 of {cite}`CodenottiLupiniMilizia2026`).

This entry contains:

- {prf:ref}`def-bgg-haar-measure`, {prf:ref}`thm-bgg-haar-existence`
  and {prf:ref}`thm-bgg-haar-uniqueness`: Haar measures, their existence and
  their uniqueness up to a constant;

- {prf:ref}`thm-bgg-haar-probability`: the normalised Haar measure of a
  compact group;

- {prf:ref}`def-bgg-modular-function` and
  {prf:ref}`prop-bgg-unimodular`: the modular function, and the
  unimodularity of compact and of abelian groups;

- {prf:ref}`def-bgg-dual-group`, {prf:ref}`ex-bgg-dual-groups` and
  {prf:ref}`thm-bgg-pontryagin-duality`: characters, the dual group and
  Pontryagin duality;

- {prf:ref}`def-bgg-representation`,
  {prf:ref}`def-bgg-unitary-representation` and
  {prf:ref}`thm-bgg-schur`: representations, unitary representations and
  Schur's lemma;

- {prf:ref}`thm-bgg-unitarian-trick` and
  {prf:ref}`cor-bgg-unitary-model`: Weyl's unitarian trick and the unitary
  model of a finite-dimensional representation of a compact group;

- {prf:ref}`def-bgg-su2-symmetric-power`,
  {prf:ref}`thm-bgg-su2-irreducible` and
  {prf:ref}`thm-bgg-su2-classification`: the irreducible representations of
  $SU(2)$ as symmetric powers;

- {prf:ref}`def-bgg-semidirect-product`,
  {prf:ref}`def-bgg-dihedral` and
  {prf:ref}`prop-bgg-dihedral-structure`: semidirect products and dihedral
  groups;

- {prf:ref}`def-bgg-group-norm` and
  {prf:ref}`prop-bgg-norm-metric`: group norms and invariant metrics;

- {prf:ref}`def-bgg-amenable` and
  {prf:ref}`thm-bgg-foelner-amenable`: amenable and extremely amenable groups,
  and Følner sequences.

Throughout, groups are written multiplicatively unless they are abelian groups
with a group norm, and $\mathbb{T}=\{z\in\mathbb{C}:|z|=1\}$ is the circle group
under multiplication. A *locally compact group* is a topological group whose
topology is locally compact and Hausdorff.

(sec-bgg-haar-measure)=
## Haar measure

A locally compact group carries a left invariant measure, unique up to a
positive factor. On a compact group the measure is finite, and the normalised
measure is invariant on both sides and under inversion; this is the measure
against which the averaging arguments of
[](#sec-bgg-compact-representations) integrate.

:::{prf:definition} Haar measure, Section 12.2.3 of {cite}`AussenhoferDikranjanGiordanoBruno2022`
:label: def-bgg-haar-measure

Let $G$ be a locally compact group. A *left Haar measure* on $G$ is a Borel
measure $\mu$ on $G$ such that

- (a) $\mu(K)<\infty$ for every compact set $K\subseteq G$;

- (b) $\mu(U)>0$ for every non-empty open set $U\subseteq G$;

- (c) $\mu(gA)=\mu(A)$ for every $g\in G$ and every Borel set $A\subseteq G$.

A *right Haar measure* satisfies $\mu(Ag)=\mu(A)$ in place of (c). The
measure $\mu$ is *regular* if
$\mu(A)=\inf\{\mu(U):U\supseteq A\text{ open}\}$ for every Borel set $A$ and
$\mu(U)=\sup\{\mu(K):K\subseteq U\text{ compact}\}$ for every open set $U$.
Folland requires Haar measures to be regular in this sense (Section 2.2 of {cite}`Folland1995`);
on a second countable locally compact group every Borel measure satisfying (a) is
regular, so the two conventions agree there. For abelian groups written
additively, (c) reads $\mu(g+A)=\mu(A)$.

Defined in Mathlib as [`MeasureTheory.Measure.IsHaarMeasure`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Group/Measure.lean#L779-L781); Defined in Mathlib as [`MeasureTheory.Measure.IsAddHaarMeasure`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Group/Measure.lean#L766-L768).
:::

:::{prf:theorem} Existence of Haar measure, Section 12.2.3 and Definition 12.2.10 of {cite}`AussenhoferDikranjanGiordanoBruno2022`
:label: thm-bgg-haar-existence

Every locally compact group $G$ has a regular left Haar measure. If $K_0\subseteq G$
is a compact set with non-empty interior, there is a regular left Haar measure
$\mu$ with $\mu(K_0)=1$ (Section 2.2 of {cite}`Folland1995`).

Formalised in Mathlib as [`MeasureTheory.Measure.haarMeasure`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Haar/Basic.lean#L521-L524); Formalised in Mathlib as [`MeasureTheory.Measure.isHaarMeasure_haarMeasure`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Haar/Basic.lean#L574-L579); Formalised in Mathlib as [`MeasureTheory.Measure.regular_haarMeasure`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Haar/Basic.lean#L552-L559); Formalised in Mathlib as [`MeasureTheory.Measure.haar`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Haar/Basic.lean#L584-L585).
:::

:::{prf:theorem} Uniqueness of Haar measure, Section 12.2.3 and Definition 12.2.10 of {cite}`AussenhoferDikranjanGiordanoBruno2022`
:label: thm-bgg-haar-uniqueness

Let $G$ be a locally compact group and $\mu$ a regular left Haar measure on $G$.
If $\mu'$ is a regular left invariant Borel measure on $G$ that is finite on
compact sets, there is a constant $c\geq0$ with $\mu'=c\mu$; in particular two
regular left Haar measures differ by a positive factor
(Section 2.2 of {cite}`Folland1995`). If $G$ is second countable, regularity is
automatic: every left invariant Borel measure on $G$ that is finite on compact
sets is a constant multiple of $\mu$, and $\mu$ is $\sigma$-finite
(Section 17.B, Example 2 of {cite}`Kechris1995`).

Formalised in Mathlib as [`MeasureTheory.Measure.isMulLeftInvariant_eq_smul_of_regular`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Haar/Unique.lean#L905-L914); Formalised in Mathlib as [`MeasureTheory.Measure.isMulLeftInvariant_eq_smul`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Haar/Unique.lean#L921-L926); Formalised in Mathlib as [`MeasureTheory.Measure.haarMeasure_unique`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Haar/Basic.lean#L670-L676); Formalised in Mathlib as [`MeasureTheory.Measure.sigmaFinite_haarMeasure`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Haar/Basic.lean#L565-L567).
:::

:::{prf:proposition} Finite Haar measures, Section 12.2.3 and Definition 12.2.12 of {cite}`AussenhoferDikranjanGiordanoBruno2022`
:label: prop-bgg-haar-finite-compact

A left Haar measure on a locally compact group $G$ is finite if and only if $G$ is
compact.

Formalised in Mathlib as [`MeasureTheory.measure_univ_of_isMulLeftInvariant`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Group/Measure.lean#L662-L705); Formalised in Mathlib as [`MeasureTheory.Measure.IsHaarMeasure`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Group/Measure.lean#L779-L781).
:::

:::{prf:theorem} Normalised Haar measure, Definition 12.2.12 and Remark 12.2.13 of {cite}`AussenhoferDikranjanGiordanoBruno2022`
:label: thm-bgg-haar-probability

Let $G$ be a compact group. There is exactly one regular left Haar measure $m_G$ on
$G$ with $m_G(G)=1$, the *normalised Haar measure* of $G$. It is right
invariant and invariant under inversion: $m_G(Ag)=m_G(A)=m_G(A^{-1})$ for every
$g\in G$ and every Borel set $A$.

Formalised in Tau Ceti as [`TauCeti.haarProb`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Compact/Haar.lean#L39-L40); Formalised in Tau Ceti as [`TauCeti.isProbabilityMeasure_haarProb`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Compact/Haar.lean#L47-L49); Formalised in Tau Ceti as [`TauCeti.isHaarMeasure_haarProb`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Compact/Haar.lean#L51-L55); Formalised in Tau Ceti as [`TauCeti.isMulRightInvariant_haarProb`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Compact/Haar.lean#L58-L59); Formalised in Tau Ceti as [`TauCeti.isInvInvariant_haarProb`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Compact/Haar.lean#L62-L63); Formalised in Tau Ceti as [`MeasureTheory.Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/MeasureTheory/Measure/Haar/Unique.lean#L92-L97); Formalised in Tau Ceti as [`MeasureTheory.Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/MeasureTheory/Measure/Haar/Unique.lean#L102-L105); Formalised in Mathlib as [`MeasureTheory.Measure.isHaarMeasure_eq_of_isProbabilityMeasure`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Haar/Unique.lean#L699-L711); Formalised in Mathlib as [`MeasureTheory.Measure.isMulInvariant_eq_smul_of_compactSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Measure/Haar/Unique.lean#L675-L681).
:::

:::{prf:proof}

A regular left Haar measure $\mu$ exists by {prf:ref}`thm-bgg-haar-existence`,
and $0<\mu(G)<\infty$ by {prf:ref}`prop-bgg-haar-finite-compact`, so
$m_G=\mu(G)^{-1}\mu$ is a regular left Haar probability measure; by
{prf:ref}`thm-bgg-haar-uniqueness` it is the only one. For $g\in G$ the measure
$A\mapsto m_G(Ag)$ is the image of $m_G$ under the homeomorphism $x\mapsto xg^{-1}$,
so it is again a regular left invariant probability measure, hence equal to $m_G$.
The measure $A\mapsto m_G(A^{-1})$ is regular, has total mass $1$, and is left
invariant because $m_G((hA)^{-1})=m_G(A^{-1}h^{-1})=m_G(A^{-1})$ by the right
invariance just proved; so it equals $m_G$ as well.
:::

:::{prf:example}
:label: ex-bgg-haar-examples

Lebesgue measure is a Haar measure on $\mathbb{R}^n$, and normalised arc length
is the normalised Haar measure of $\mathbb{T}$. On a discrete group the counting
measure is a Haar measure; on a finite group $H$ the normalised Haar measure is
the normalised counting measure $A\mapsto|A|/|H|$. The second preprint uses this
measure on the finite subgroups whose union is dense in each of Niemiec's
universal groups, to show that these groups are Lévy groups
(Section 4 of {cite}`CodenottiLupiniNiemiec2026`).
:::

:::{prf:proposition} Haar measures and isomorphisms
:label: prop-bgg-haar-isomorphism

Let $\varphi\colon G\to H$ be an isomorphism of locally compact groups that is a
homeomorphism, and $\mu$ a left Haar measure on $G$. Then
$\varphi_*\mu\colon B\mapsto\mu(\varphi^{-1}(B))$ is a left Haar measure on $H$.
If $H$ is second countable, $\varphi$ maps the $\mu$-null sets onto the null sets
of any left Haar measure on $H$.

Formalised in Mathlib as [`ContinuousMulEquiv.isHaarMeasure_map`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Group/Measure.lean#L888-L891); Formalised in Mathlib as [`MeasureTheory.Measure.isHaarMeasure_map`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Group/Measure.lean#L817-L829); Formalised in Tau Ceti as [`ContinuousMulEquiv.quasiMeasurePreserving_haar`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/MeasureTheory/Measure/Haar/Unique.lean#L52-L60).
:::

:::{prf:proof}

Since $\varphi^{-1}(hB)=\varphi^{-1}(h)\varphi^{-1}(B)$, the measure $\varphi_*\mu$ is
left invariant; it is finite on compact sets and positive on non-empty open sets
because $\varphi^{-1}$ maps these to compact and to non-empty open subsets of $G$.
If $H$ is second countable and $\nu$ is a left Haar measure on $H$, then
$\varphi_*\mu=c\nu$ with $c>0$ by {prf:ref}`thm-bgg-haar-uniqueness`, as
$\varphi_*\mu\neq0$; so $\mu(A)=0$ if and only if $\nu(\varphi(A))=0$.
:::

:::{prf:definition} Modular function, Section 2.4 of {cite}`Folland1995`
:label: def-bgg-modular-function

Let $G$ be a locally compact group and $\mu$ a regular left Haar measure on $G$. For
$g\in G$ the measure $A\mapsto\mu(Ag)$ is again a regular left Haar measure, so by
{prf:ref}`thm-bgg-haar-uniqueness` there is a unique $\Delta(g)>0$ with

$$
\mu(Ag)=\Delta(g)\,\mu(A)\qquad\text{for every Borel set }A\subseteq G,
$$

and $\Delta(g)$ does not depend on the choice of $\mu$. The map
$\Delta\colon G\to(0,\infty)$ is a continuous homomorphism, the *modular
function* of $G$. The group $G$ is *unimodular* if $\Delta=1$, that is, if its
left Haar measures are right invariant.

Defined in Mathlib as [`MeasureTheory.Measure.modularCharacter`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Group/ModularCharacter.lean#L130-L133); Defined in Mathlib as [`MeasureTheory.Measure.modularCharacterFun`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Group/ModularCharacter.lean#L45-L48); Defined in Mathlib as [`MeasureTheory.Measure.map_right_mul_eq_modularCharacterFun_smul`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Group/ModularCharacter.lean#L93-L98).
:::

:::{prf:proposition} Unimodular groups, Section 2.4 of {cite}`Folland1995`
:label: prop-bgg-unimodular

Compact groups and abelian locally compact groups are unimodular.

Formalised in part in Tau Ceti as [`MeasureTheory.Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/MeasureTheory/Measure/Haar/Unique.lean#L92-L97).
:::

:::{prf:proof}

If $G$ is abelian, then $\mu(Ag)=\mu(gA)=\mu(A)$. If $G$ is compact, then
$0<\mu(G)<\infty$ by {prf:ref}`prop-bgg-haar-finite-compact`, and
$\mu(G)=\mu(Gg)=\Delta(g)\mu(G)$ gives $\Delta(g)=1$.
:::

(sec-bgg-dual-group)=
## Characters and the dual group

The characters of a locally compact abelian group form a locally compact abelian
group, and Pontryagin duality recovers the group from its characters. For
abelian groups the characters are exactly the irreducible unitary
representations ({prf:ref}`rem-bgg-abelian-group-algebra`), which is how the
first preprint describes the representations of the groups $B\rtimes F$ with $B$
abelian (Section 6.3 of {cite}`CodenottiLupiniMilizia2026`).

:::{prf:definition} Characters and the dual group, Section 13.1 of {cite}`AussenhoferDikranjanGiordanoBruno2022`
:label: def-bgg-dual-group

Let $G$ be a topological group. A *character* of $G$ is a continuous
homomorphism $\chi\colon G\to\mathbb{T}$. The *dual group* $\widehat G$ is the
set of characters of $G$ with pointwise multiplication,
$(\chi\psi)(x)=\chi(x)\psi(x)$, and the compact-open topology, in which the sets
$\{\chi\in\widehat G:|\chi(x)-1|<\varepsilon\text{ for all }x\in K\}$, for
$K\subseteq G$ compact and $\varepsilon>0$, form a basis of neighbourhoods of the
trivial character. Außenhofer, Dikranjan and Giordano Bruno write
$\mathbb{T}=\mathbb{R}/\mathbb{Z}$ additively; the map $t\mapsto e^{2\pi it}$
identifies the two descriptions. A continuous homomorphism $f\colon G\to H$
induces the continuous homomorphism $\widehat f\colon\widehat H\to\widehat G$,
$\chi\mapsto\chi\circ f$.

Defined in Mathlib as [`PontryaginDual`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/PontryaginDual.lean#L37-L56); Defined in Mathlib as [`ContinuousMonoidHom`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/ContinuousMonoidHom.lean#L57-L57); Defined in Mathlib as [`Circle`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Complex/Circle.lean#L52-L53); Defined in Mathlib as [`PontryaginDual.map`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/PontryaginDual.lean#L109-L113).
:::

:::{prf:proposition} Properties of the dual group, Theorem 13.1.2(c) of {cite}`AussenhoferDikranjanGiordanoBruno2022`
:label: prop-bgg-dual-group-properties

Let $G$ be an abelian topological group. Then $\widehat G$ is a Hausdorff abelian
topological group. If $G$ is compact, $\widehat G$ is discrete; if $G$ is discrete,
$\widehat G$ is compact
(Proposition 13.1.1 of {cite}`AussenhoferDikranjanGiordanoBruno2022`). If $G$ is
locally compact, so is $\widehat G$
(Corollary 13.1.3 of {cite}`AussenhoferDikranjanGiordanoBruno2022`).

Formalised in Mathlib, in a more general form, as [`PontryaginDual`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/PontryaginDual.lean#L37-L56); Formalised in Mathlib, in a more general form, as [`instLocallyCompactSpacePontryaginDual`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/PontryaginDual.lean#L41-L57).
:::

:::{prf:example} Dual groups, Example 13.2.4 of {cite}`AussenhoferDikranjanGiordanoBruno2022`
:label: ex-bgg-dual-groups

The map $\chi\mapsto\chi(1)$ is an isomorphism of topological groups from
$\widehat{\mathbb{Z}}$ onto $\mathbb{T}$, whose inverse sends $z$ to the character
$n\mapsto z^n$. The characters of $\mathbb{T}$ are the maps $z\mapsto z^n$ with
$n\in\mathbb{Z}$, so $\widehat{\mathbb{T}}\cong\mathbb{Z}$, and the characters of
$\mathbb{R}$ are the maps $t\mapsto e^{ist}$ with $s\in\mathbb{R}$, so
$\widehat{\mathbb{R}}\cong\mathbb{R}$. A finite cyclic group of order $n$ is
isomorphic to its dual, a generator being sent to $e^{2\pi i/n}$.

Formalised in part in Tau Ceti as [`TauCeti.circleEquivPontryaginDualInt`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/Topology/Algebra/PontryaginDual.lean#L64-L74).
:::

:::{prf:theorem} Pontryagin–van Kampen duality, Theorem 13.4.17 of {cite}`AussenhoferDikranjanGiordanoBruno2022`
:label: thm-bgg-pontryagin-duality

Let $G$ be a locally compact abelian group. The map
$\omega_G\colon G\to\widehat{\widehat G}$, $\omega_G(x)(\chi)=\chi(x)$, is an
isomorphism of topological groups. Consequently $G$ is compact if and only if
$\widehat G$ is discrete, and discrete if and only if $\widehat G$ is compact
(Corollary 13.4.18 of {cite}`AussenhoferDikranjanGiordanoBruno2022`).
:::

(sec-bgg-representations)=
## Representations and unitary representations

A representation is first an algebraic object, a homomorphism into the
invertible linear maps of a vector space; continuity and an invariant inner
product are then added. In finite dimension the algebraic and the topological
notions of irreducibility agree, and Schur's lemma reduces the irreducible
representations of an abelian group to characters.

:::{prf:definition} Representations, Section 3.1 of {cite}`Folland1995`
:label: def-bgg-representation

Let $G$ be a group and $V$ a vector space over a field $k$. A
*representation* of $G$ on $V$ is a homomorphism $\pi$ from $G$ to the group
of invertible linear maps of $V$. A linear subspace $W\subseteq V$ is
*invariant* if $\pi(g)W\subseteq W$ for every $g\in G$; the restrictions of
the $\pi(g)$ to $W$ form a *subrepresentation*. The representation $\pi$ is
*irreducible* if $V\neq0$ and its only invariant subspaces are $0$ and $V$. An
*intertwining map* from $\pi$ to a representation $\sigma$ of $G$ on $W$ is a
linear map $T\colon V\to W$ with $T\pi(g)=\sigma(g)T$ for every $g\in G$, and $\pi$
and $\sigma$ are *equivalent* if there is a bijective intertwining map.

Defined in Mathlib as [`Representation`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/RepresentationTheory/Basic.lean#L49-L52); Defined in Mathlib as [`Subrepresentation`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/RepresentationTheory/Subrepresentation.lean#L31-L34); Defined in Mathlib as [`Representation.IsIrreducible`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/RepresentationTheory/Irreducible.lean#L30-L31); Defined in Mathlib as [`Representation.IntertwiningMap`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/RepresentationTheory/Intertwining.lean#L36-L38); Defined in Mathlib as [`Representation.Equiv`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/RepresentationTheory/Intertwining.lean#L310-L313).
:::

:::{prf:definition} Continuous and unitary representations, 13.1.1–13.1.4 of {cite}`Dixmier1977`
:label: def-bgg-unitary-representation

Let $G$ be a topological group and $V$ a normed space over $\mathbb{R}$ or
$\mathbb{C}$. A *continuous representation* of $G$ on $V$ is a representation
$\pi$ by bounded operators such that $g\mapsto\pi(g)v$ is continuous for every
$v\in V$. If $V$ is a Hilbert space and every $\pi(g)$ is unitary, $\pi$ is a
*unitary representation*; it is *irreducible* if $V\neq0$ and its only
closed invariant subspaces are $0$ and $V$, and two unitary representations are
*equivalent* if a unitary intertwining map exists between them. If $V$ is
finite-dimensional, every subspace is closed and all the usual operator
topologies coincide, so $\pi$ is irreducible in this sense if and only if it is
irreducible in the sense of {prf:ref}`def-bgg-representation`, and $\pi$ is
continuous if and only if $g\mapsto\pi(g)$ is continuous for the operator norm.

Defined in Mathlib as [`ContRepresentation`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/RepresentationTheory/Continuous/Basic.lean#L53-L64); Defined in Mathlib as [`ContRepresentation.toRepresentation`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/RepresentationTheory/Continuous/Basic.lean#L70-L72); Defined in Mathlib as [`ContIntertwiningMap`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/RepresentationTheory/Continuous/Basic.lean#L78-L80); Defined in Tau Ceti as [`ContRepresentation.IsUnitary`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Continuous/Unitary/Basic.lean#L51-L52).
:::

:::{prf:proposition} Unitary operators
:label: prop-bgg-unitary-characterisations

Let $\pi$ be a representation of a group $G$ on a Hilbert space $H$ by bounded
operators. The following are equivalent:

- (a) $\langle\pi(g)v,\pi(g)w\rangle=\langle v,w\rangle$ for all $g\in G$ and
  $v,w\in H$;

- (b) $\|\pi(g)v\|=\|v\|$ for all $g\in G$ and $v\in H$;

- (c) $\pi(g)$ is unitary for every $g\in G$.

In this case $\pi(g)^*=\pi(g^{-1})$ for every $g\in G$.

Formalised in Tau Ceti as [`ContRepresentation.isUnitary_iff_norm_map`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Continuous/Unitary/Basic.lean#L55-L61); Formalised in Tau Ceti as [`ContRepresentation.isUnitary_iff_isometry`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Continuous/Unitary/Basic.lean#L64-L67); Formalised in Tau Ceti as [`ContRepresentation.isUnitary_iff_mem_unitary`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Continuous/Unitary/Basic.lean#L151-L159); Formalised in Tau Ceti as [`ContRepresentation.IsUnitary.adjoint_eq_inv`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Continuous/Unitary/Basic.lean#L215-L219).
:::

:::{prf:proof}

Condition (a) implies (b) by taking $v=w$, and (b) implies (a) by the
polarisation identity. Under (a), $\pi(g)^*\pi(g)=1$, and $\pi(g)$ is invertible
with inverse $\pi(g^{-1})$, so $\pi(g)^*=\pi(g^{-1})$ and $\pi(g)$ is unitary.
Conversely, a unitary operator preserves inner products.
:::

:::{prf:theorem} Schur's lemma, Section 3.1 of {cite}`Folland1995`
:label: thm-bgg-schur

Let $\pi$ and $\sigma$ be irreducible representations of a group $G$ over a field
$k$.

- (a) Every intertwining map from $\pi$ to $\sigma$ is either $0$ or
  bijective.

- (b) If $k$ is algebraically closed and $\pi$ acts on a finite-dimensional
  space $V$, every intertwining map from $\pi$ to itself is a scalar multiple of
  the identity.

Formalised in Mathlib as [`Representation.IsIrreducible.injective_or_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/RepresentationTheory/Irreducible.lean#L56-L58); Formalised in Mathlib as [`Representation.IsIrreducible.bijective_or_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/RepresentationTheory/Irreducible.lean#L64-L70); Formalised in Mathlib as [`Representation.IsIrreducible.finrank_intertwiningMap_self`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/RepresentationTheory/Irreducible.lean#L81-L84).
:::

:::{prf:proof}

(a) The kernel and the image of an intertwining map are invariant subspaces, so
each is $0$ or the whole space. (b) An intertwining map $T\colon V\to V$ has an
eigenvalue $\lambda\in k$, and $T-\lambda$ is an intertwining map that is not
injective; by (a) it is $0$.
:::

:::{prf:corollary} Irreducible representations of abelian groups
:label: cor-bgg-abelian-irreducible

Every finite-dimensional irreducible representation of an abelian group over an
algebraically closed field is one-dimensional. In particular the
finite-dimensional irreducible unitary representations of an abelian topological
group are, up to equivalence, its characters.

Formalised in Mathlib as [`Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/RepresentationTheory/Irreducible.lean#L89-L90).
:::

:::{prf:proof}

Since $G$ is abelian, each $\pi(g)$ is an intertwining map from $\pi$ to itself,
hence a scalar by {prf:ref}`thm-bgg-schur`(b). Then every subspace is
invariant, and irreducibility forces $\dim V=1$. A one-dimensional unitary
representation is multiplication by the values of a character.
:::

:::{prf:remark} Characters as representations
:label: rem-bgg-abelian-group-algebra

A character of a locally compact abelian group $G$ is a one-dimensional unitary
representation, and every irreducible unitary representation of $G$ is
equivalent to exactly one character (13.6.3 of {cite}`Dixmier1977`); for
finite-dimensional representations this is
{prf:ref}`cor-bgg-abelian-irreducible`. The Fell topology of the unitary dual
of $G$ is then the topology of $\widehat G$ (18.1.6 of {cite}`Dixmier1977`), and the
Fourier transform $\widehat f(\chi)=\int_Gf(x)\overline{\chi(x)}\,d\mu(x)$ on
$L^1(G)$ extends to an isomorphism of the group C*-algebra $C^*(G)$ onto
$C_0(\widehat G)$ (Sections 4.2 and 7.1 of {cite}`Folland1995`). The first preprint
reads the unitary dual of an abelian normal subgroup $B$ through these
identifications (Section 6.3 of {cite}`CodenottiLupiniMilizia2026`).
:::

:::{prf:lemma} Transport of representations
:label: lem-bgg-transport

Let $\pi$ be a representation of a topological group $G$ on a normed space $V$ by
bounded operators, and $e\colon V\to W$ a linear homeomorphism onto a normed
space $W$. Then $\pi^e(g)=e\,\pi(g)\,e^{-1}$ defines a representation $\pi^e$ of $G$ on
$W$ equivalent to $\pi$. If $g\mapsto\pi(g)$ is norm continuous, so is
$g\mapsto\pi^e(g)$; if $\pi$ is irreducible, so is $\pi^e$; and if $V$ and $W$ are
Hilbert spaces, $e$ is unitary and $\pi$ is unitary, then $\pi^e$ is unitary.

Formalised in Tau Ceti as [`ContinuousLinearEquiv.congr`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Continuous/Transport.lean#L63-L70); Formalised in Tau Ceti as [`ContinuousLinearEquiv.continuous_congr`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Continuous/Transport.lean#L88-L92); Formalised in Tau Ceti as [`ContinuousLinearEquiv.isIrreducible_congr`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Continuous/Transport.lean#L95-L100); Formalised in Tau Ceti as [`ContRepresentation.IsUnitary.congr`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Continuous/Transport.lean#L126-L133); Formalised in Tau Ceti as [`Representation.isIrreducible_of_linearEquiv`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Irreducible.lean#L137-L158).
:::

:::{prf:proof}

The map $e$ intertwines $\pi$ and $\pi^e$, and invariant subspaces of $\pi$
correspond under $e$ to invariant subspaces of $\pi^e$. Conjugation by $e$ is a
continuous map on bounded operators, which gives continuity, and a product of
unitary operators is unitary.
:::

(sec-bgg-compact-representations)=
## Representations of compact groups

On a compact group one can average continuous functions against the normalised
Haar measure. Averaging the inner product of a representation space gives an
invariant inner product with the same topology; in finite dimension this makes
every continuous representation equivalent to a unitary one, which is how the
formalisation of the first preprint obtains unitary representations of $SU(2)$
from its symmetric powers.

:::{prf:proposition} Haar averaging
:label: prop-bgg-haar-average

Let $G$ be a compact group with normalised Haar measure $m_G$ and $V$ a Banach space.
For a continuous function $f\colon G\to V$ let

$$
A(f)=\int_Gf(g)\,dm_G(g)\in V,
$$

the Bochner integral. Then $A$ is linear, $\|A(f)\|\leq\sup_{g\in G}\|f(g)\|$, and
$A(f)=v$ if $f$ is constant with value $v$. For every $h\in G$, the functions
$g\mapsto f(hg)$, $g\mapsto f(gh)$ and $g\mapsto f(g^{-1})$ have the same average as
$f$, and $A(T\circ f)=T(A(f))$ for every bounded linear map $T$ from $V$ to a Banach
space.

Formalised in Tau Ceti as [`TauCeti.haarAverage`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Compact/Averaging.lean#L59-L68); Formalised in Tau Ceti as [`TauCeti.haarAverage_apply`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Compact/Averaging.lean#L75-L77); Formalised in Tau Ceti as [`TauCeti.norm_haarAverage_apply_le`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Compact/Averaging.lean#L85-L87); Formalised in Tau Ceti as [`TauCeti.haarAverage_const`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Compact/Averaging.lean#L91-L93); Formalised in Tau Ceti as [`TauCeti.haarAverage_comp_mulLeft`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Compact/Averaging.lean#L109-L114); Formalised in Tau Ceti as [`TauCeti.haarAverage_comp_mulRight`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Compact/Averaging.lean#L118-L123); Formalised in Tau Ceti as [`TauCeti.haarAverage_comp_inv`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Compact/Averaging.lean#L127-L132); Formalised in Tau Ceti as [`ContinuousLinearMap.haarAverage_comp_comm`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Compact/Averaging.lean#L145-L151).
:::

:::{prf:proof}

Linearity, the bound and the value on constants hold because $m_G$ is a
probability measure, and bounded linear maps commute with Bochner integrals. The
invariance under translations and inversion is the invariance of $m_G$ in
{prf:ref}`thm-bgg-haar-probability`.
:::

:::{prf:theorem} Weyl's unitarian trick, Section 5.1 of {cite}`Folland1995`
:label: thm-bgg-unitarian-trick

Let $\pi$ be a continuous representation of a compact group $G$ on a Hilbert space
$H$. Then

$$
\langle v,w\rangle_G=\int_G\langle\pi(g)v,\pi(g)w\rangle\,dm_G(g)
$$

is an inner product on $H$ for which every $\pi(g)$ is unitary, and there are
constants $0<c\leq C$ with $c\|v\|^2\leq\langle v,v\rangle_G\leq C\|v\|^2$ for every
$v\in H$. Equivalently, there is a bounded positive invertible operator $S$ on $H$
with $\pi(g)^*S\pi(g)=S$ for every $g\in G$, namely the operator with
$\langle Sv,w\rangle=\langle v,w\rangle_G$.

Formalised in part in Tau Ceti as [`ContRepresentation.isUnitarizable`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Compact/Unitarizable.lean#L249-L253); Formalised in part in Tau Ceti as [`ContRepresentation.gramOperator`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Compact/Unitarizable.lean#L130-L133); Formalised in part in Tau Ceti as [`ContRepresentation.inner_gramOperator`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Compact/Unitarizable.lean#L136-L147); Formalised in part in Tau Ceti as [`ContRepresentation.inner_gramOperator_map_map`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Compact/Unitarizable.lean#L224-L228); Formalised in part in Tau Ceti as [`ContRepresentation.exists_pos_mul_norm_le_norm_map`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Compact/Unitarizable.lean#L84-L99).
:::

:::{prf:proof}

For each $v$ the orbit $\{\pi(g)v:g\in G\}$ is compact, so by the uniform
boundedness principle $M=\sup_g\|\pi(g)\|$ is finite. Writing
$v=\pi(g^{-1})\pi(g)v$ gives $M^{-1}\|v\|\leq\|\pi(g)v\|\leq M\|v\|$, and averaging the
squares gives the two bounds with $c=M^{-2}$ and $C=M^2$. The integrand is
continuous, so $\langle\cdot,\cdot\rangle_G$ is a well-defined positive definite
Hermitian form. By the right invariance of $m_G$ in
{prf:ref}`prop-bgg-haar-average`,

$$
\langle\pi(h)v,\pi(h)w\rangle_G=\int_G\langle\pi(gh)v,\pi(gh)w\rangle\,dm_G(g)
=\langle v,w\rangle_G .
$$

The bounded form $\langle\cdot,\cdot\rangle_G$ is represented by a bounded
self-adjoint $S$, which is bounded below by $c$ and hence invertible, and the
invariance of the form is the identity $\pi(g)^*S\pi(g)=S$.
:::

:::{prf:corollary} Unitary model, Section 5.1 of {cite}`Folland1995`
:label: cor-bgg-unitary-model

Let $\pi$ be a continuous representation of a compact group $G$ on a
finite-dimensional complex inner product space $V$. There is a linear
automorphism $e$ of $V$ such that $\pi^e(g)=e\,\pi(g)\,e^{-1}$ is a unitary
representation equivalent to $\pi$; if $\pi$ is irreducible, so is $\pi^e$.

Formalised in Tau Ceti as [`ContRepresentation.exists_isUnitary_congr`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Compact/UnitaryModel.lean#L86-L103).
:::

:::{prf:proof}

Let $S$ be the operator of {prf:ref}`thm-bgg-unitarian-trick` and $e=S^{1/2}$.
For $v,w\in V$ put $x=e^{-1}v$ and $y=e^{-1}w$; then

$$
\langle\pi^e(g)v,\pi^e(g)w\rangle=\langle S\pi(g)x,\pi(g)y\rangle
=\langle\pi(g)^*S\pi(g)x,y\rangle=\langle Sx,y\rangle=\langle v,w\rangle .
$$

Equivalence and irreducibility follow from {prf:ref}`lem-bgg-transport`.
:::

:::{prf:theorem} Representations of compact groups, Theorem 5.2 of {cite}`Folland1995`
:label: thm-bgg-compact-finite-dimensional

Every irreducible unitary representation of a compact group is
finite-dimensional, and every unitary representation of a compact group is the
Hilbert direct sum of irreducible subrepresentations.

Formalised in part in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.compactIrreducible_finiteDimensional`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/CitedCompactGroups.lean#L52-L54).
:::

:::{prf:proof}

The first statement is {prf:ref}`thm-cpd-finite-dimensional`. For the second, let
$\pi$ be a unitary representation of a compact group $G$ on a Hilbert space $H$. We show
first that every nonzero closed invariant subspace $K$ of $H$ contains an irreducible
one. Let $v\in K$ be a unit vector and let
$A\xi=\int_G\langle\xi,\pi(x)v\rangle\,\pi(x)v\,dx$ for $\xi\in K$, with respect to the
normalised Haar measure. By {prf:ref}`lem-cpd-average`, $A$ is a nonzero positive
operator on $K$ that commutes with $\pi$. The operator
$\xi\mapsto\langle\xi,\pi(x)v\rangle\,\pi(x)v$ has rank one and depends continuously on
$x\in G$ in the operator norm, so $A$ is a norm limit of finite sums of such operators
and is compact. Let $c=\|A\|>0$ and choose unit vectors $\xi_n\in K$ with
$\langle A\xi_n,\xi_n\rangle\to c$. Then
$\|A\xi_n-c\xi_n\|^2\leq2c^2-2c\langle A\xi_n,\xi_n\rangle\to0$. As $A$ is compact, a
subsequence of $(A\xi_n)$ converges, so the corresponding subsequence of $(\xi_n)$
converges to a unit vector $\xi$ with $A\xi=c\xi$. The eigenspace $\ker(A-c1)$ is
therefore nonzero, and it is finite dimensional by
{prf:ref}`thm-bgc-compact-identity`, because the compact operator $A$ acts on it as
$c1$. It is invariant under $\pi$, and an invariant subspace of it of the smallest
positive dimension is irreducible.

By Zorn's lemma there is a maximal family of pairwise orthogonal irreducible invariant
subspaces of $H$. The orthogonal complement of the closed linear span of the family is
invariant, because $\pi$ is unitary. If it were not zero, it would contain an irreducible
invariant subspace, against maximality. So $H$ is the Hilbert direct sum of the family.
:::

:::{prf:proposition} The dual of a compact group, Proposition 7.4 of {cite}`Folland1995`
:label: prop-bgg-compact-dual-discrete

The unitary dual of a compact group, the set of equivalence classes of its
irreducible unitary representations with the Fell topology, is discrete.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.compactFullDualDiscreteStatement_holds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/CitedCompactGroups.lean#L106-L107).
:::

:::{prf:proof}

This is {prf:ref}`thm-cpd-discrete`.
:::

:::{prf:remark} Use in the first preprint
:label: rem-bgg-compact-ranks

Because the unitary dual of a compact group $G$ is discrete, the Pedersen rank of
$G$ is at most $\omega$, with equality exactly when the dimensions of the
irreducible unitary representations of $G$ are unbounded, and the Fell rank of
$G$ is $1$ (Section 6.2 of {cite}`CodenottiLupiniMilizia2026`).
:::

(sec-bgg-su2)=
## The group SU(2)

The special unitary group $SU(2)$ is a non-abelian compact connected Lie group,
homeomorphic to the three-sphere. Its irreducible representations are the symmetric powers of its
defining representation on $\mathbb{C}^2$, one in each dimension, and they are
distinguished by the eigenvalues of the diagonal matrices.

:::{prf:definition} Unitary groups, Section 9.B of {cite}`Kechris1995`
:label: def-bgg-unitary-groups

For $n\geq1$ the *unitary group* $U(n)$ is the group of complex $n\times n$
matrices $u$ with $u^*u=1$, where $u^*$ is the conjugate transpose of $u$, and the
*special unitary group* is $SU(n)=\{u\in U(n):\det u=1\}$; both carry the
topology induced from $\mathbb{C}^{n\times n}$. Explicitly,

$$
SU(2)=\left\{\begin{pmatrix}a&-\overline{b}\\ b&\overline{a}\end{pmatrix}:a,b\in\mathbb{C},\ |a|^2+|b|^2=1\right\},
$$

which is homeomorphic to the three-sphere.

Defined in Mathlib as [`Matrix.unitaryGroup`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/LinearAlgebra/UnitaryGroup.lean#L60-L67); Defined in Mathlib as [`Matrix.specialUnitaryGroup`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/LinearAlgebra/UnitaryGroup.lean#L255-L255); Defined in Mathlib as [`Matrix.mem_unitaryGroup_iff`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/LinearAlgebra/UnitaryGroup.lean#L72-L74); Defined in Mathlib as [`Matrix.mem_specialUnitaryGroup_iff`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/LinearAlgebra/UnitaryGroup.lean#L262-L271); Defined in Tau Ceti as [`TauCeti.SU2`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/SU2/Basic.lean#L75-L75).
:::

:::{prf:proposition} Compactness of unitary groups, Section 9.B of {cite}`Kechris1995`
:label: prop-bgg-unitary-groups-compact

For every $n\geq1$, $U(n)$ and $SU(n)$ are compact topological groups.

Formalised in Tau Ceti as [`TauCeti.Matrix.isCompact_unitaryGroup`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/Topology/Algebra/UnitaryGroup.lean#L104-L111); Formalised in Tau Ceti as [`TauCeti.Matrix.isCompact_specialUnitaryGroup`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/Topology/Algebra/UnitaryGroup.lean#L115-L121); Formalised in Tau Ceti as [`TauCeti.Matrix.isClosed_specialUnitaryGroup`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/Topology/Algebra/UnitaryGroup.lean#L87-L95).
:::

:::{prf:proof}

Multiplication is continuous on matrices, and inversion on $U(n)$ is $u\mapsto u^*$,
which is continuous. The equations $u^*u=1$ and $\det u=1$ define closed subsets of
$\mathbb{C}^{n\times n}$, and $u^*u=1$ forces every entry of $u$ to have modulus at
most $1$; so both groups are closed and bounded, hence compact.
:::

:::{prf:definition} The maximal torus of SU(2)
:label: def-bgg-su2-torus

The *maximal torus* of $SU(2)$ is the subgroup of diagonal matrices

$$
t(z)=\begin{pmatrix}z&0\\0&z^{-1}\end{pmatrix},\qquad z\in\mathbb{T};
$$

the map $z\mapsto t(z)$ is an isomorphism of topological groups from $\mathbb{T}$
onto it.

Defined in Tau Ceti as [`TauCeti.SU2.torusHom`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/SU2/Basic.lean#L182-L189); Defined in Tau Ceti as [`TauCeti.SU2.torus`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/SU2/Basic.lean#L196-L196); Defined in Tau Ceti as [`TauCeti.SU2.torusContinuousMulEquiv`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/SU2/Basic.lean#L249-L255).
:::

:::{prf:definition} Symmetric powers, Section 5.4 of {cite}`Folland1995`
:label: def-bgg-su2-symmetric-power

Let $e_1,e_2$ be the standard basis of $\mathbb{C}^2$ and $d\geq0$. The $d$-th
symmetric power $V_d=\mathrm{Sym}^d(\mathbb{C}^2)$ is the quotient of the $d$-fold
tensor power of $\mathbb{C}^2$ by the relations that permute the factors; writing
$v_1\cdots v_d$ for the image of $v_1\otimes\cdots\otimes v_d$, the monomials
$e_1^ie_2^{d-i}$, $0\leq i\leq d$, form a basis, so $\dim V_d=d+1$, and $V_d$ can be identified
with the space of homogeneous polynomials of degree $d$ in two variables. The
representation $\pi_d$ of $SU(2)$ on $V_d$ is determined by

$$
\pi_d(g)(v_1\cdots v_d)=(gv_1)\cdots(gv_d).
$$

Defined in Tau Ceti as [`TauCeti.SU2.symPower`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/SU2/SymmetricPower.lean#L108-L111); Defined in Tau Ceti as [`TauCeti.SU2.symPower_apply_tprod`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/SU2/SymmetricPower.lean#L116-L119); Defined in Tau Ceti as [`TauCeti.SU2.finrank_symPower`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/SU2/SymmetricPower.lean#L125-L126); Defined in Tau Ceti as [`TauCeti.SU2.weightBasis`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/SU2/Weight.lean#L84-L85); Defined in Tau Ceti as [`TauCeti.symPowerRep`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/ClassicalGroups/SymmetricPower.lean#L57-L59); Defined in Tau Ceti as [`Representation.symmetricPower`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/SymmetricPower.lean#L47-L55).
:::

:::{prf:proposition} Weights, Section 5.4 of {cite}`Folland1995`
:label: prop-bgg-su2-weights

For $z\in\mathbb{T}$ and $0\leq i\leq d$,

$$
\pi_d(t(z))\,e_1^ie_2^{d-i}=z^{2i-d}\,e_1^ie_2^{d-i},
$$

and the *weights* $2i-d$, that is $-d,2-d,\dots,d-2,d$, are pairwise distinct.
Hence the character of $\pi_d$ on the maximal torus is
$\operatorname{tr}\pi_d(t(z))=\sum_{i=0}^dz^{2i-d}$.

Formalised in Tau Ceti as [`TauCeti.SU2.symPower_torusHom_weightBasis`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/SU2/Weight.lean#L134-L145); Formalised in Tau Ceti as [`TauCeti.SU2.weight`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/SU2/Weight.lean#L105-L105); Formalised in Tau Ceti as [`TauCeti.SU2.weight_injective`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/SU2/Weight.lean#L124-L127); Formalised in Tau Ceti as [`TauCeti.SU2.character_symPower_torusHom`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/SU2/SymmetricPower.lean#L130-L136).
:::

:::{prf:proof}

Since $t(z)e_1=ze_1$ and $t(z)e_2=z^{-1}e_2$, the defining formula gives the
factor $z^iz^{-(d-i)}$. The trace is the sum of the diagonal entries in this
basis.
:::

:::{prf:theorem} Irreducibility of the symmetric powers, Section 5.4 of {cite}`Folland1995`
:label: thm-bgg-su2-irreducible

For every $d\geq0$ the representation $\pi_d$ of $SU(2)$ is irreducible, and $\pi_d$
and $\pi_e$ are equivalent only if $d=e$.

Formalised in Tau Ceti as [`TauCeti.SU2.isIrreducible_symPower`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/SU2/Irreducible.lean#L164-L193); Formalised in Tau Ceti as [`TauCeti.SU2.nonempty_equiv_symPower_iff`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/SU2/Irreducible.lean#L200-L206).
:::

:::{prf:remark} A proof by weights
:label: rem-bgg-su2-weights-proof

The proof formalised in Tau Ceti runs as follows. An invariant subspace is
invariant under the maximal torus, and since the weights are distinct it is
spanned by the monomials it contains. A suitable real rotation in $SU(2)$ sends
any monomial to a vector with a non-zero coefficient on the highest weight
vector $e_1^d$, so a non-zero invariant subspace contains $e_1^d$; the image of
$e_1^d$ under the same rotation has non-zero coefficients on every monomial, so
the subspace is all of $V_d$. Inequivalence is a matter of dimension.
:::

:::{prf:theorem} Classification, Section 5.4 of {cite}`Folland1995`
:label: thm-bgg-su2-classification

Every finite-dimensional irreducible continuous representation of $SU(2)$ on a
complex normed space is equivalent to $\pi_d$ for exactly one $d\geq0$. Together
with {prf:ref}`thm-bgg-compact-finite-dimensional`, every irreducible unitary
representation of $SU(2)$ is equivalent, as a representation, to exactly one
$\pi_d$.

Formalised in part in Tau Ceti as [`TauCeti.SU2.exists_nonempty_equiv_symPower`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/SU2/Exhaustion.lean#L279-L291); Formalised in part in Tau Ceti as [`TauCeti.SU2.existsUnique_nonempty_equiv_symPower`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/SU2/Exhaustion.lean#L298-L304).
:::

:::{prf:corollary} Irreducible unitary representations of SU(2)
:label: cor-bgg-su2-unitary-irreducibles

For every $d\geq0$, $SU(2)$ has an irreducible unitary representation on
$\mathbb{C}^{d+1}$. In particular the dimensions of the irreducible unitary
representations of $SU(2)$ are unbounded.

Formalised in Tau Ceti as [`TauCeti.SU2.symPowerModel`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/SU2/Exhaustion.lean#L97-L101); Formalised in Tau Ceti as [`TauCeti.SU2.continuous_symPowerModel`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/SU2/Exhaustion.lean#L161-L163); Formalised in Tau Ceti as [`TauCeti.SU2.isIrreducible_symPowerModel`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/SU2/Exhaustion.lean#L194-L198); Formalised in Tau Ceti as [`ContRepresentation.exists_isUnitary_congr`](https://github.com/TauCetiProject/TauCeti/blob/a6027b1d24fcb935c53bd5b50d11b40991cda418/TauCeti/RepresentationTheory/Compact/UnitaryModel.lean#L86-L103).
:::

:::{prf:proof}

Identify $V_d$ with $\mathbb{C}^{d+1}$ through the monomial basis. The matrix
entries of $\pi_d(g)$ are polynomials in the entries of $g$, so $\pi_d$ is a
continuous representation of the compact group $SU(2)$
({prf:ref}`prop-bgg-unitary-groups-compact`), irreducible by
{prf:ref}`thm-bgg-su2-irreducible`. {prf:ref}`cor-bgg-unitary-model` gives
an equivalent irreducible unitary representation on $\mathbb{C}^{d+1}$.
:::

The standard inner product of $\mathbb{C}^{d+1}$ is not itself invariant under
$\pi_d$ for $d\geq2$. Indeed, an invariant inner product on $V_d$ is unique up to a
positive factor by {prf:ref}`thm-bgg-schur`, and the one induced from the
tensor power of $\mathbb{C}^2$ makes the monomials orthogonal with
$\|e_1^ie_2^{d-i}\|^2$ proportional to $i!\,(d-i)!$, which is not constant in $i$
when $d\geq2$. This is why the
formalisation passes through {prf:ref}`cor-bgg-unitary-model` rather than
using the monomial basis as an orthonormal basis.

(sec-bgg-semidirect-dihedral)=
## Semidirect products and dihedral groups

The groups $B\rtimes F$ of the first preprint, with $B$ abelian and $F$ finite, are
semidirect products, and so is the infinite dihedral group $\mathbb{Z}\rtimes\mathbb{Z}/2$.
A group with a normal subgroup and a complement is a semidirect product of the
two, and this is how the dihedral groups are recognised as such.

:::{prf:definition} Semidirect products, Section 6.3 of {cite}`CodenottiLupiniMilizia2026`
:label: def-bgg-semidirect-product

Let $N$ and $H$ be groups and $\varphi\colon H\to\mathrm{Aut}(N)$ a homomorphism. The
*semidirect product* $N\rtimes_\varphi H$ is the set $N\times H$ with the
multiplication

$$
(n,h)(n',h')=(n\,\varphi(h)(n'),\,hh'),
$$

a group with identity $(1,1)$ and $(n,h)^{-1}=(\varphi(h^{-1})(n^{-1}),h^{-1})$. If $N$
is a topological group, $H$ is finite and each $\varphi(h)$ is a homeomorphism, the
product topology, with $H$ discrete, makes $N\rtimes_\varphi H$ a topological group,
locally compact if $N$ is. The first preprint considers $B\rtimes F$ for a second
countable locally compact abelian group $B$, such as $\mathbb{C}^k$, and a finite
group $F$ acting on it by automorphisms.

Defined in Mathlib as [`SemidirectProduct`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/GroupTheory/SemidirectProduct.lean#L46-L56); Defined in Mathlib as [`SemidirectProduct.mul_def`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/GroupTheory/SemidirectProduct.lean#L66-L68).
:::

:::{prf:proposition} Internal semidirect products
:label: prop-bgg-internal-semidirect

Let $G$ be a group, $N$ a normal subgroup and $H$ a subgroup with $N\cap H=\{1\}$
and $NH=G$. Let $\varphi\colon H\to\mathrm{Aut}(N)$ be $\varphi(h)(n)=hnh^{-1}$. Then
$(n,h)\mapsto nh$ is an isomorphism from $N\rtimes_\varphi H$ onto $G$.

Formalised in Mathlib as [`SemidirectProduct.mulEquivSubgroup`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/GroupTheory/SemidirectProduct.lean#L238-L240).
:::

:::{prf:proof}

The map is surjective because $NH=G$, and injective because $nh=n'h'$ gives
$n'^{-1}n=h'h^{-1}\in N\cap H$. It is a homomorphism because
$nh\,n'h'=n\,(hn'h^{-1})\,hh'$.
:::

:::{prf:definition} Dihedral groups, Section 6.2 of {cite}`CodenottiLupiniMilizia2026`
:label: def-bgg-dihedral

For $n\geq1$ let $\mathbb{Z}/n$ be the cyclic group of order $n$, and let
$\mathbb{Z}/0=\mathbb{Z}$. The *dihedral group* $D_n$ consists of the elements
$r_i$ and $s_i$ for $i\in\mathbb{Z}/n$, with

$$
r_ir_j=r_{i+j},\qquad r_is_j=s_{j-i},\qquad s_ir_j=s_{i+j},\qquad s_is_j=r_{j-i}.
$$

For $n\geq3$ it is the symmetry group of a regular $n$-gon, of order $2n$; the
*infinite dihedral group* $D_\infty=D_0$ has the presentation
$\langle t,r\mid r^2,\ rtrt\rangle$, with $t=r_1$ and $r=s_0$, and it carries the
discrete topology.

Defined in Mathlib as [`DihedralGroup`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/GroupTheory/SpecificGroups/Dihedral.lean#L33-L36); Defined in Mathlib as [`DihedralGroup.r_mul_r`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/GroupTheory/SpecificGroups/Dihedral.lean#L92-L95); Defined in Mathlib as [`DihedralGroup.r_mul_sr`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/GroupTheory/SpecificGroups/Dihedral.lean#L96-L99); Defined in Mathlib as [`DihedralGroup.sr_mul_r`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/GroupTheory/SpecificGroups/Dihedral.lean#L100-L103); Defined in Mathlib as [`DihedralGroup.sr_mul_sr`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/GroupTheory/SpecificGroups/Dihedral.lean#L104-L107).
:::

:::{prf:proposition} Structure of dihedral groups
:label: prop-bgg-dihedral-structure

Let $n\geq0$ and let $R_n=\{r_i:i\in\mathbb{Z}/n\}\subseteq D_n$ be the subgroup of
rotations. Then $R_n$ is a normal subgroup of index $2$, and $i\mapsto r_i$ is an
isomorphism from $\mathbb{Z}/n$ onto $R_n$, so $R_n$ is cyclic. Every $s\notin R_n$
satisfies $sgs^{-1}=g^{-1}$ for $g\in R_n$. For every $i$, $\{1,s_i\}$ is a subgroup
of order $2$ complementary to $R_n$, so that
$D_n\cong\mathbb{Z}/n\rtimes\mathbb{Z}/2$, with the generator of $\mathbb{Z}/2$
acting by inversion; in particular $D_\infty\cong\mathbb{Z}\rtimes\mathbb{Z}/2$.

Formalised in Tau Ceti as [`TauCeti.dihedralRotations`](https://github.com/TauCetiProject/TauCeti/blob/7550358f47732d3a41117cdb6dc90d7aae03dcad/TauCeti/GroupTheory/SpecificGroups/Dihedral/Basic.lean#L404-L405); Formalised in Tau Ceti as [`TauCeti.dihedralRotations_normal`](https://github.com/TauCetiProject/TauCeti/blob/7550358f47732d3a41117cdb6dc90d7aae03dcad/TauCeti/GroupTheory/SpecificGroups/Dihedral/Basic.lean#L407-L408); Formalised in Tau Ceti as [`TauCeti.index_dihedralRotations`](https://github.com/TauCetiProject/TauCeti/blob/7550358f47732d3a41117cdb6dc90d7aae03dcad/TauCeti/GroupTheory/SpecificGroups/Dihedral/Basic.lean#L435-L438); Formalised in Tau Ceti as [`TauCeti.dihedralRotationsMulEquiv`](https://github.com/TauCetiProject/TauCeti/blob/7550358f47732d3a41117cdb6dc90d7aae03dcad/TauCeti/GroupTheory/SpecificGroups/Dihedral/Basic.lean#L503-L510); Formalised in Tau Ceti as [`TauCeti.isCyclic_dihedralRotations`](https://github.com/TauCetiProject/TauCeti/blob/7550358f47732d3a41117cdb6dc90d7aae03dcad/TauCeti/GroupTheory/SpecificGroups/Dihedral/Basic.lean#L524-L525); Formalised in Tau Ceti as [`TauCeti.conj_eq_inv_of_notMem_dihedralRotations`](https://github.com/TauCetiProject/TauCeti/blob/7550358f47732d3a41117cdb6dc90d7aae03dcad/TauCeti/GroupTheory/SpecificGroups/Dihedral/Basic.lean#L456-L464); Formalised in Tau Ceti as [`TauCeti.isComplement'_dihedralRotations_zpowers_sr`](https://github.com/TauCetiProject/TauCeti/blob/7550358f47732d3a41117cdb6dc90d7aae03dcad/TauCeti/GroupTheory/SpecificGroups/Dihedral/Basic.lean#L566-L575).
:::

:::{prf:proof}

The multiplication rules show that $r_i\mapsto0$, $s_i\mapsto1$ is a surjective
homomorphism onto $\mathbb{Z}/2$ with kernel $R_n$, and that $i\mapsto r_i$ is an
isomorphism onto $R_n$. Since $s_is_i=r_0=1$, the set $\{1,s_i\}$ is a subgroup
meeting $R_n$ trivially, and $R_n\{1,s_i\}=D_n$ because $R_n$ has index $2$. Finally
$s_ir_js_i^{-1}=s_{i+j}s_i=r_{-j}$. {prf:ref}`prop-bgg-internal-semidirect`
gives the semidirect product decomposition.
:::

:::{prf:example} Representations of the infinite dihedral group, Section 6.2 of {cite}`CodenottiLupiniMilizia2026`
:label: ex-bgg-infinite-dihedral-dual

For $u\in[0,\pi]$ the matrices

$$
t\mapsto\begin{pmatrix}e^{iu}&0\\0&e^{-iu}\end{pmatrix},\qquad
r\mapsto\begin{pmatrix}0&1\\1&0\end{pmatrix}
$$

define a unitary representation of $D_\infty$ on $\mathbb{C}^2$. It is irreducible
for $u\in(0,\pi)$, and these representations are pairwise inequivalent; for
$u\in\{0,\pi\}$ it splits into two distinct characters. These are all the
irreducible unitary representations of $D_\infty$, and its unitary dual is a
segment whose two endpoints are doubled, which gives $D_\infty$ Pedersen rank
$\omega+1$ and Fell rank $1$.
:::

(sec-bgg-group-norms)=
## Group norms and invariant metrics

An invariant metric on a group is the same thing as a group norm, the distance
from the identity. The second preprint works with abelian groups carrying a group
norm, which it calls a value, and with their completions.

:::{prf:definition} Group norms, Definition 5.2.1 of {cite}`AussenhoferDikranjanGiordanoBruno2022`
:label: def-bgg-group-norm

Let $G$ be a group with identity $e$. A *group seminorm*, or pseudonorm, on
$G$ is a function $p\colon G\to\mathbb{R}$ with $p(e)=0$, $p(x^{-1})=p(x)$ and
$p(xy)\leq p(x)+p(y)$ for all $x,y\in G$; it takes non-negative values
(Remark 5.2.2 of {cite}`AussenhoferDikranjanGiordanoBruno2022`). It is a *group
norm* if moreover $p(x)=0$ only for $x=e$. On an abelian group written additively,
a group norm is what the second preprint calls a *value*, and a group
seminorm a *semivalue* (Section 2 of {cite}`CodenottiLupiniNiemiec2026`).

Defined in Mathlib as [`GroupSeminorm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Group/Seminorm.lean#L76-L85); Defined in Mathlib as [`GroupNorm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Group/Seminorm.lean#L110-L112); Defined in Mathlib as [`AddGroupSeminorm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Group/Seminorm.lean#L61-L71); Defined in Mathlib as [`AddGroupNorm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Group/Seminorm.lean#L103-L105).
:::

:::{prf:proposition} Invariant metrics, Remark 5.2.5 of {cite}`AussenhoferDikranjanGiordanoBruno2022`
:label: prop-bgg-norm-metric

Let $p$ be a group norm on a group $G$. Then $d_p(x,y)=p(x^{-1}y)$ is a left
invariant metric on $G$. Conversely, if $d$ is a left invariant metric on $G$, then
$p(x)=d(e,x)$ is a group norm with $d_p=d$. If $G$ is abelian and written
additively, then $d_p(x,y)=p(x-y)$, the metric is invariant under all
translations, and $G$ with the topology of $d_p$ is a topological group.

Formalised in Mathlib as [`GroupNorm.toNormedGroup`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Group/Defs.lean#L441-L445); Formalised in Mathlib as [`GroupNorm.toNormedCommGroup`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Group/Defs.lean#L455-L457); Formalised in Mathlib as [`AddGroupNorm.toNormedAddCommGroup`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Group/Defs.lean#L450-L457); Formalised in Mathlib as [`dist_eq_norm_inv_mul`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Group/Basic.lean#L37-L40); Formalised in Mathlib as [`normGroupNorm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Group/Basic.lean#L1066-L1069); Formalised in Mathlib as [`SeminormedCommGroup.toIsTopologicalGroup`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Group/Uniform.lean#L388-L389).
:::

:::{prf:proof}

The metric axioms for $d_p$ are the axioms of a group norm applied to $x^{-1}y$,
$(x^{-1}y)^{-1}=y^{-1}x$ and $x^{-1}z=(x^{-1}y)(y^{-1}z)$, and left invariance is
$(gx)^{-1}gy=x^{-1}y$. Conversely, $d(e,xy)\leq d(e,x)+d(x,xy)=d(e,x)+d(e,y)$ and
$d(e,x^{-1})=d(x,e)$, while $d_p(x,y)=d(e,x^{-1}y)=d(x,y)$. In the abelian case
$p(-x+y)=p(x-y)$ by symmetry, and the inequalities
$d_p(x+y,x'+y')\leq d_p(x,x')+d_p(y,y')$ and $d_p(-x,-x')=d_p(x,x')$ show that
addition and negation are continuous.
:::

:::{prf:proposition} Completions, Chapter III, §3, no. 5, Theorem 2 and its proof of {cite}`Bourbaki1989`
:label: prop-bgg-completion

Let $G$ be an abelian group with a group norm $p$, and $\widehat G$ the completion
of the metric space $(G,d_p)$. Addition and negation extend uniquely to continuous
maps that make $\widehat G$ an abelian topological group containing $G$ as a dense
subgroup, and $p$ extends uniquely to a continuous group norm $\widehat p$ on
$\widehat G$ whose metric is the metric of the completion.

Formalised in Mathlib as [`UniformSpace.Completion.norm_coe`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Group/Completion.lean#L37-L48).
:::

:::{prf:proof}

By the inequalities in the proof of {prf:ref}`prop-bgg-norm-metric`,
addition and negation are uniformly continuous, so they extend uniquely to
$\widehat G$, and the group identities pass to the completion by density and
continuity. The metric $\widehat d$ of the completion is translation invariant,
as both sides of $\widehat d(x+z,y+z)=\widehat d(x,y)$ are continuous, so
$\widehat p(x)=\widehat d(0,x)$ is a group norm by
{prf:ref}`prop-bgg-norm-metric`, and it extends $p$.
:::

(sec-bgg-amenability)=
## Amenability

A topological group is amenable if its continuous actions on compact spaces have
invariant probability measures, and extremely amenable if they have fixed points.
Compact groups are amenable because their normalised Haar measure can be pushed
onto every orbit. For locally compact groups, a Følner sequence of almost
invariant sets of finite Haar measure yields invariant means; this is the form in
which Mathlib records amenability.

:::{prf:definition} Amenable and extremely amenable groups, {cite}`Pestov2006`
:label: def-bgg-amenable

A topological group $G$ is *amenable* if for every continuous action of $G$ on
a non-empty compact Hausdorff space $X$ there is a $G$-invariant regular Borel
probability measure on $X$, equivalently a positive linear functional
$\Lambda$ on $C(X)$ with $\Lambda(1)=1$ and $\Lambda(f\circ g)=\Lambda(f)$ for
$f\in C(X)$ and $g\in G$, where $(f\circ g)(x)=f(gx)$. It is *extremely
amenable* if every such action has a fixed point. An extremely amenable group is
amenable, since the Dirac measure at a fixed point is invariant. These are the
notions of the second preprint, which proves that Niemiec's universal groups are
extremely amenable (Sections 3 and 4 of {cite}`CodenottiLupiniNiemiec2026`).
:::

:::{prf:proposition} Compact subgroups and amenability
:label: prop-bgg-compact-amenable

Every compact group is amenable. More generally, a Hausdorff topological group
$G$ is amenable if it has a family of compact subgroups whose union is dense and in which
any two members are contained in a third; in particular an abelian topological
group whose elements of finite order are dense is amenable.
:::

:::{prf:proof}

Let $G$ act continuously on a non-empty compact Hausdorff space $X$ and fix
$x\in X$. For a compact subgroup $K$ put
$\Lambda_K(f)=\int_Kf(kx)\,dm_K(k)$; it is a state on $C(X)$, invariant under $K$ by
the left invariance of $m_K$ ({prf:ref}`thm-bgg-haar-probability`). If $G$ is
compact, take $K=G$. In general the family of compact subgroups is directed by
inclusion, and the states on $C(X)$ form a weak* compact set, so the net
$(\Lambda_K)$ has a cluster point $\Lambda$. For fixed $L$ in the family,
$\Lambda_K$ is $L$-invariant whenever $L\subseteq K$, and invariance under a given
element is a weak* closed condition, so $\Lambda$ is invariant under the union of
the family. Since $g\mapsto f\circ g$ is continuous from $G$ to $C(X)$ with the
uniform norm, $\Lambda$ is invariant under its closure $G$. In an abelian group the
subgroups generated by finitely many elements of finite order are finite, and they
form such a family when the elements of finite order are dense.
:::

:::{prf:definition} Følner sequences, Appendix G of {cite}`BekkaHarpeValette2008`
:label: def-bgg-foelner

Let a group $G$ act on a measure space $(X,\mu)$ by measurable maps preserving
$\mu$. A sequence, or more generally a net, $(F_i)$ of measurable subsets of $X$ is a
*Følner sequence* if $0<\mu(F_i)<\infty$ for all large $i$ and

$$
\lim_i\frac{\mu(gF_i\,\triangle\,F_i)}{\mu(F_i)}=0\qquad\text{for every }g\in G,
$$

where $\triangle$ denotes symmetric difference. For a locally compact group acting
on itself by left translation with a left Haar measure, this is the classical
Følner condition; for example, the intervals $[-n,n]$ form a Følner sequence in
$\mathbb{R}$, and the sets $\{-n,\dots,n\}$ form one in $\mathbb{Z}$ with counting
measure.

Defined in Mathlib as [`IsFoelner`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Group/FoelnerFilter.lean#L91-L98); Defined in Mathlib as [`IsAddFoelner`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Group/FoelnerFilter.lean#L78-L82).
:::

:::{prf:theorem} Følner sequences give invariant means, Appendix G of {cite}`BekkaHarpeValette2008`
:label: thm-bgg-foelner-amenable

If an action of $G$ on $(X,\mu)$ as in {prf:ref}`def-bgg-foelner` has a
Følner sequence, there is a $G$-invariant finitely additive probability measure on
the measurable subsets of $X$.

Formalised in Mathlib, in a more general form, as [`IsFoelner.amenable`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Group/FoelnerFilter.lean#L196-L204).
:::

:::{prf:proof}

Fix an ultrafilter $\mathcal{U}$ finer than the tail filter of the index set and
put $m(A)=\lim_{\mathcal{U}}\mu(A\cap F_i)/\mu(F_i)$. Then $m(X)=1$, and $m$ is
finitely additive because each $A\mapsto\mu(A\cap F_i)$ is. Since $\mu$ is
invariant, $\mu(gA\cap F_i)=\mu(A\cap g^{-1}F_i)$, and this differs from
$\mu(A\cap F_i)$ by at most
$\mu(g^{-1}F_i\triangle F_i)=\mu(F_i\triangle gF_i)$; dividing by $\mu(F_i)$ and
passing to the limit gives $m(gA)=m(A)$.
:::

% formalisation-note

The statements of this entry are linked to declarations of Mathlib at commit
`db584cd6d46c92f209a44c0f1c829460d327499d` and of Tau Ceti at commit
`a6027b1d24fcb935c53bd5b50d11b40991cda418`, except for the dihedral groups,
which are linked to Tau Ceti at commit
`7550358f47732d3a41117cdb6dc90d7aae03dcad`; both libraries are released
under the Apache 2.0 licence. Haar measures, their uniqueness and the modular
character are in the Mathlib files
`Mathlib/MeasureTheory/Measure/Haar/Basic.lean`,
`Mathlib/MeasureTheory/Measure/Haar/Unique.lean`,
`Mathlib/MeasureTheory/Group/Measure.lean` and
`Mathlib/MeasureTheory/Group/ModularCharacter.lean`; the dual group in
`Mathlib/Topology/Algebra/PontryaginDual.lean`; representations,
irreducibility and Schur's lemma in `Mathlib/RepresentationTheory`; unitary
groups in `Mathlib/LinearAlgebra/UnitaryGroup.lean`; semidirect products and
dihedral groups in `Mathlib/GroupTheory/SemidirectProduct.lean` and
`Mathlib/GroupTheory/SpecificGroups/Dihedral.lean`; group norms and normed
groups in `Mathlib/Analysis/Normed/Group`; and Følner sequences in
`Mathlib/MeasureTheory/Group/FoelnerFilter.lean`. The normalised Haar measure,
Haar averaging, Weyl's unitarian trick and the unitary model are in the Tau Ceti
directory `TauCeti/RepresentationTheory/Compact`; unitary representations
and transport in `TauCeti/RepresentationTheory/Continuous`; the compactness
of unitary groups in `TauCeti/Topology/Algebra/UnitaryGroup.lean`; the
symmetric powers of $SU(2)$, their weights, irreducibility and classification in
`TauCeti/RepresentationTheory/SU2`; the dual of $\mathbb{Z}$ in
`TauCeti/Topology/Algebra/PontryaginDual.lean`; and the structure of dihedral
groups in `TauCeti/GroupTheory/SpecificGroups/Dihedral/Basic.lean`. The
paper formaliser toolkit vendors a copy of the Tau Ceti files it needs in
`Papers/PedersenFellMooreRanks/Helpers/External/TauCeti`, with their
provenance recorded in `PORTING.md`; of the classification of the
representations of $SU(2)$ it vendors only the continuous model of the symmetric
powers. It also vendors, in `Papers/PedersenFellMooreRanks/Helpers/External/OAI`,
Lean code from the public repository `openai/math` at commit
`4eaee87548250b2682affda7d05d947c05554bae`, released under the Apache 2.0
licence: the files in `lean/OAI/Topology/Pontryagin` on the convolution algebra
$L^1(G)$, the Fourier transform and the characters of a locally compact abelian
group, and a lemma of `lean/OAI/Analysis/PlaneSpectrum/Basic.lean` on the
continuous homomorphisms from $\mathbb{R}$ to $\mathbb{T}$, with which the first
preprint's formalisation identifies $C^*(B)$ with $C_0(\widehat B)$ for abelian $B$.
The finite dimension of the irreducible representations of a compact group and the
discreteness of its dual are proved in the toolkit
([](#sec-cpd-compact-duals)); the decomposition into irreducible
subrepresentations in {prf:ref}`thm-bgg-compact-finite-dimensional` is not
formalised there. No declaration was located, in Mathlib or in Tau Ceti at these
commits, for that theorem in the generality stated, for the Pontryagin duality theorem,
or for a definition of amenable groups, which Mathlib explicitly postpones.
