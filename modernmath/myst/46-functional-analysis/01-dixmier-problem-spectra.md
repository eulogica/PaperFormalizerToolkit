---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-dsp-dixmier-problem-spectra)=
# Dixmier's problem on spectra of C*-algebras

Dixmier's problem asks whether the spectra of all simple separable C*-algebras that are not of type I, the sets of unitary equivalence classes of their irreducible representations with the Mackey Borel structure, are isomorphic.
For a separable C*-algebra of type I, such as the algebra of compact operators on $\ell^2(\mathbb{N})$ or the algebra $C(X)$ of a compact metrisable space $X$, the spectrum is a standard Borel space by Glimm's theorem (Theorem 2 of {cite}`Glimm1961`), so its Borel structure is determined by its cardinality (see the entry [Type I C*-algebras and Glimm's theorem](https://modernmath.com/functional-analysis/type-i-cstar-algebras/)). The CAR algebra $M_{2^\infty}$ is simple and not of type I: eventual equality $E_0$ on $2^{\mathbb{N}}$ Borel reduces to unitary equivalence of its irreducible representations, and the same holds for every separable C*-algebra that is not of type I (Proposition 3 of {cite}`Farah2011`), so none of these spectra is countably separated.

Elliott reports that Dixmier asked, in a lecture in Baton Rouge in 1967, whether the spectra of simple antiliminary separable C*-algebras are isomorphic; Elliott records Dixmier's suggestion to examine AF algebras and proves that the spectra of separable AF algebras that are not of type I are isomorphic (Section 1, p. 59 of {cite}`Elliott1977Mackey`). Farah restates the question as Problem 8 of {cite}`Farah2011`, and Thomas discusses the comparison of all separable unital C*-algebras that are not of type I (Remark 2.1 of {cite}`Thomas2015`). The question has two readings. In the *quotient-measurable* reading, an isomorphism of spectra is an isomorphism of the quotient $\sigma$-algebras; in the *Borel-definable* reading, it must also have Borel lifts, in both directions, between the spaces of irreducible representations. Lupini solves both {cite}`LupiniDixmierSpectra2026`: the quotient-measurable assertion is independent of ZFC, since the continuum hypothesis implies it and it fails in the iterated Sacks model, while the Borel-definable assertion is false in ZFC, the spectrum of a simple exact crossed product of $\mathrm{SL}_3(\mathbb{Z})$ admitting no Borel-definable injection into the spectrum of the CAR algebra; nevertheless, all separable nuclear C*-algebras that are not of type I have Borel-definably isomorphic spectra.

This entry contains:

- [](#sec-dsp-spectra): the spectrum of a separable C*-algebra with its two Borel structures, Borel reductions and Borel-definable maps, the Borel choice of unitary intertwiners, {prf:ref}`lem-dsp-intertwiner-selector`, and the presentation of the spectrum by pure states, {prf:ref}`prop-dsp-gns-presentation`;

- [](#sec-dsp-cantor-bernstein): the measurable Cantor–Bernstein theorem, {prf:ref}`lem-dsp-measurable-cantor-bernstein`, for quotient Borel spaces and for classwise Borel embeddings;

- [](#sec-dsp-trace-class): the continuity of the square root from the trace class to the Hilbert–Schmidt class, {prf:ref}`lem-dsp-square-root-continuity`, and the common-state lemma, {prf:ref}`lem-dsp-common-state`: two irreducible representations with a common normal state are unitarily equivalent;

- [](#sec-dsp-collapse): the collapse theorem, {prf:ref}`thm-dsp-collapse`: Borel assignments of irreducible representations that are constant up to equivalence along an ergodic action of a property (T) group are essentially constant, for algebras with natural trace-class averages, among them all AF algebras, {prf:ref}`prop-dsp-af-averaging`;

- [](#sec-dsp-crossed-product): the action of $\mathrm{SL}_3(\mathbb{Z})$ on its dyadic completion, {prf:ref}`lem-dsp-compact-action`, the point representations of the reduced crossed product $B$, {prf:ref}`prop-dsp-point-representations`, its structure, {prf:ref}`prop-dsp-simple-crossed-product`, and the negative answer to the Borel-definable problem, {prf:ref}`thm-dsp-borel-definable-separation`: the spectrum of the CAR algebra is strictly below that of $B$;

- [](#sec-dsp-ch): under the continuum hypothesis, the isomorphism of the quotient Borel spaces of nonsmooth $F_\sigma$ orbit relations, {prf:ref}`thm-dsp-ch-quotient-isomorphism`, its consequence for countable Borel equivalence relations, {prf:ref}`cor-dsp-ch-countable-quotients`, and for spectra, {prf:ref}`thm-dsp-ch-spectra`;

- [](#sec-dsp-solution): the independence of the quotient-measurable problem, {prf:ref}`thm-dsp-measurable-dixmier`, the common Borel-definable spectrum of nuclear C*-algebras, {prf:ref}`thm-dsp-nuclear-spectra`, and further results of the paper, {prf:ref}`rem-dsp-further-results`.

Most of these results are formalised in Lean in the PaperFormalizer toolkit. For the two halves of {prf:ref}`thm-dsp-measurable-dixmier` the models and the implications are formalised, but not the interpretation of the implications in the models. Each formalised statement, and each published result that the formalisation assumes, links to its Lean declaration.

(sec-dsp-spectra)=
## Spectra and their two Borel structures

Spectra are quotients of standard Borel spaces by Borel equivalence relations, and they are compared by Borel reductions and by measurable maps of the quotients. The entries [Borel reducibility](https://modernmath.com/mathematical-logic/borel-reducibility/) and [Countable Borel equivalence relations](https://modernmath.com/mathematical-logic/countable-borel/) treat the first, and the entries [Representations and irreducibility](https://modernmath.com/functional-analysis/representations/) and [States and the Gelfand–Naimark–Segal construction](https://modernmath.com/functional-analysis/states/) the representations.

:::{prf:definition} Section 1 of {cite}`LupiniDixmierSpectra2026`
:label: def-dsp-borel-reducibility

Let $E$ and $F$ be Borel equivalence relations on standard Borel spaces $X$ and $Y$.

1. The *quotient Borel space* $X/E$ is the set of $E$-classes with the quotient $\sigma$-algebra, whose members are the sets $S$ of classes such that $q^{-1}(S)$ is Borel in $X$, where $q\colon X\to X/E$ is the quotient map.
1. A *Borel reduction* of $E$ to $F$ is a Borel map $f\colon X\to Y$ such that $x\mathrel{E}x'$ if and only if $f(x)\mathrel{F}f(x')$. One writes $E\le_B F$ if there is one, and $E<_B F$ if $E\le_B F$ and not $F\le_B E$. The relation $E$ is *smooth* if it Borel reduces to equality on $2^{\mathbb{N}}$, that is, if there is a Borel map $c\colon X\to 2^{\mathbb{N}}$ with $x\mathrel{E}x'$ if and only if $c(x)=c(x')$.

1. The relation $E$ is *countable* if all its classes are countable.
1. *Eventual equality* $E_0$ is the relation on $2^{\mathbb{N}}$ given by $x\mathrel{E_0}y$ if $x(n)=y(n)$ for all sufficiently large $n$. The relation $E_\infty$ is the orbit relation of the shift action of the free group $F_2$ on two generators on $2^{F_2}$, given by $(g\cdot p)(h)=p(g^{-1}h)$.

Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.BorelReduces`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/StrictBorelComparison.lean#L24-L26); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.StrictBorelReduces`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/StrictBorelComparison.lean#L29-L31); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.QuotientHasBorelClassifier`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/OrbitRetractionCore.lean#L23-L24); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.beckerKechrisE0`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PublishedResults.lean#L215-L216); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.paperEInfinity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/StrictBorelComparison.lean#L64-L64); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.BorelQuotientPresentation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/PaperCantorBernsteinLifts.lean#L12-L14).
:::

:::{prf:definition} Definitions 2.1 and 2.2 of {cite}`LupiniDixmierSpectra2026`
:label: def-dsp-borel-definable

Let $E$ and $F$ be Borel equivalence relations on Polish spaces $X$ and $Y$.

1. The relation $E$ is *idealistic* if there are $\sigma$-filters $\mathcal{F}_C$ on its classes $C$ and a Borel map $\zeta\colon X\to X$ with $x\mathrel{E}\zeta(x)$ for all $x$, such that for every Borel set $D\subseteq X\times X$ the set of $x\in X$ with $\{y\in[x]_E:(\zeta(x),y)\in D\}\in\mathcal{F}_{[x]_E}$ is Borel. Here a $\sigma$-filter on a set $C$ is a nonempty family of nonempty subsets of $C$ closed under supersets in $C$ and countable intersections. The relation $E$ is *strongly idealistic* if the filters can be chosen so that for every standard Borel space $Z$ and every Borel set $R\subseteq X\times Z\times X$ the set of $(x,z)\in X\times Z$ with $\{y\in[x]_E:(x,z,y)\in R\}\in\mathcal{F}_{[x]_E}$ is Borel. Orbit relations of Borel actions of Polish groups, if they are Borel, are strongly idealistic.
1. A function $\Phi\colon X/E\to Y/F$ is *Borel-definable* if there is a Borel map $f\colon X\to Y$, a *Borel lift* of $\Phi$, with $\Phi([x]_E)=[f(x)]_F$ for all $x\in X$. A Borel-definable function is injective exactly when its Borel lifts are Borel reductions of $E$ to $F$.

1. For Borel-definable spectra, as in {prf:ref}`def-dsp-spectrum`, one writes $\widehat{D}\preccurlyeq\widehat{C}$ if there is a Borel-definable injection $\widehat{D}\to\widehat{C}$, and $\widehat{D}\prec\widehat{C}$ if moreover there is no Borel-definable injection $\widehat{C}\to\widehat{D}$; and $\widehat{D}\cong_{\mathrm{BD}}\widehat{C}$ if there is a bijection with Borel lifts in both directions.

Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.Idealistic`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/IdealisticQuotient.lean#L33-L37).
:::

:::{prf:definition} Section 2.2, Definition 2.7, and Section 2.5 of {cite}`LupiniDixmierSpectra2026`
:label: def-dsp-spectrum

Let $D$ be a separable C*-algebra, and put $H_d=\mathbb{C}^d$ for $1\le d<\infty$ and $H_\infty=\ell^2(\mathbb{N})$. If $D$ is unital, let $\operatorname{Irr}_d(D)$ be the space of irreducible unital representations of $D$ on $H_d$, with the topology of pointwise strong-operator convergence; it is a Polish space. Let $\operatorname{Irr}(D)$ be the disjoint union of the spaces $\operatorname{Irr}_d(D)$, for $d\in\{1,2,\dots\}\cup\{\infty\}$, and $E_D^{\mathrm{irr}}$ unitary equivalence on it, a Borel equivalence relation. If $D$ is not unital, its nondegenerate irreducible representations are extended to the unitisation of $D$, and the one-dimensional class that vanishes on $D$ is omitted.

1. The *Borel-definable spectrum* of $D$ is $\widehat{D}=\operatorname{Irr}(D)/E_D^{\mathrm{irr}}$, compared by Borel-definable maps.
1. The *quotient measurable spectrum* $Q_D$ is the same set with its quotient $\sigma$-algebra, the *Mackey Borel structure*, compared by measurable maps without any lift.

1. The *pure-state presentation* of the spectrum is the quotient of the space $P(D)$ of pure states of $D$, with the weak* topology, by the relation $F_D$, where $\varphi\mathrel{F_D}\psi$ if the GNS representations of $\varphi$ and $\psi$ are unitarily equivalent.

Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.GNSIrreducibleCodeSum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/BorelGNSCodeSum.lean#L61-L62); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.GNSCodeUnitaryEquivalent`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/BorelGNSCodeRightInverse.lean#L125-L129); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.pureStateGNSEquivalent`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PureStateGNSUnitization.lean#L56-L57); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.pureStateGNSSetoid`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PureStateGNSUnitization.lean#L66-L67); Defined in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.IrreducibleRepresentation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/Representation.lean#L68-L69).
:::

The proofs below use three classical facts about representations and two from descriptive set theory.

:::{prf:theorem} GNS uniqueness, Theorem 6.36 of {cite}`DerezinskiGerard2013`
:label: thm-dsp-gns-uniqueness

Let $\pi$ and $\rho$ be representations of a C*-algebra $A$ on Hilbert spaces $H$ and $K$, and let $\xi\in H$ and $\eta\in K$ be cyclic unit vectors with $\langle\xi,\pi(a)\xi\rangle=\langle\eta,\rho(a)\eta\rangle$ for all $a\in A$. Then there is a unitary $U\colon H\to K$ with $U\xi=\eta$ and $U\pi(a)=\rho(a)U$ for all $a\in A$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.derezinskiGerard_theorem_6_36_gns_uniqueness`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PublishedResults.lean#L41-L60).
:::

:::{prf:theorem} Schur's lemma, Theorem 6.29 of {cite}`DerezinskiGerard2013`
:label: thm-dsp-schur-intertwiners

Let $\pi$ and $\rho$ be irreducible representations of a C*-algebra $A$ on Hilbert spaces $H$ and $K$. The space of bounded operators $T\colon H\to K$ with $T\pi(a)=\rho(a)T$ for all $a\in A$ is either $\{0\}$ or the set of scalar multiples of one unitary operator with this property.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.derezinskiGerard_theorem_6_29_intertwiner_space`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PublishedResults.lean#L82-L101).
:::

:::{prf:theorem} Theorem 4.1.12 of {cite}`Murphy1990`
:label: thm-dsp-irreducible-strongly-dense

A unital representation $\pi$ of a unital C*-algebra $A$ on a nonzero Hilbert space $H$ is irreducible if and only if $\pi(A)$ is dense in $B(H)$ in the strong operator topology. In particular every nonzero vector of an irreducible representation is cyclic, and its vector state is pure.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredCountableDensityBridge.murphy_4_1_12_irreducible_iff_strongOperatorDense`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CollapseS2IrredCountableDensityBridge.lean#L62-L86); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.DixmierSpectra260926319v2.Certificate.glimmKadison_corollary_7_unitary_transitivity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CollapseAFUnitaryApproximation.lean#L32-L39); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.repOnVectorState_isPure_of_irreducible`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/BorelGNSPureVectorState.lean#L29-L49).
:::

:::{prf:theorem} Section 9.B, Examples 4 and 6 of {cite}`Kechris1995`
:label: thm-dsp-polish-unitary-groups

The unitary group of a separable complex Hilbert space, finite- or infinite-dimensional, is a Polish group in the strong operator topology.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.kechris1995_example_9B_4_strongUnitaryPolish`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CollapseStrongUnitaryStandardBorel.lean#L45-L47); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.kechris1995_example_9B_6_strongUnitaryPolish`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CollapseStrongUnitaryStandardBorel.lean#L52-L54).
:::

:::{prf:theorem} Lusin–Souslin, Corollary 15.2 of {cite}`Kechris1995`
:label: thm-dsp-lusin-souslin

Let $X$ and $Y$ be standard Borel spaces and $f\colon X\to Y$ an injective Borel map. Then $f(X)$ is Borel in $Y$ and $f$ is a Borel isomorphism of $X$ onto $f(X)$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.CollapseS2BorelGraphSelector.kechris1995_corollary_15_2_lusin_souslin`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CollapseS2BorelGraphSelector.lean#L28-L32).
:::

:::{prf:lemma} Borel intertwiners, Lemma 2.6 of {cite}`LupiniDixmierSpectra2026`
:label: lem-dsp-intertwiner-selector

The relation $E_D^{\mathrm{irr}}$ is Borel. On the set of equivalent pairs in $\operatorname{Irr}_d(D)$ there is a Borel choice $U(\pi,\rho)$ of unitary operators with $U(\pi,\rho)\pi(a)=\rho(a)U(\pi,\rho)$ for all $a\in D$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.measurableSet_gnsCodeUnitaryEquivalent`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/BorelGNSQuotient.lean#L52-L67); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.exists_measurable_codeIntertwiner`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/BorelCodeIntertwiners.lean#L41-L73); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.DixmierSpectra260926319v2.Certificate.exists_fixedCarrierBorelIntertwinerSelector`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CollapseFixedCarrierIntertwinerSelector.lean#L50-L144).
:::

:::{prf:proof}

The unitary group $U(H_d)$ with the strong topology is Polish, by {prf:ref}`thm-dsp-polish-unitary-groups`. The set of triples $(\pi,\rho,U)$ with $U\pi(a)=\rho(a)U$ for all $a\in D$ is Borel, since it suffices to test the equations on a countable dense subset of $D$ and on the fixed orthonormal basis. By {prf:ref}`thm-dsp-schur-intertwiners`, the fibre over an equivalent pair is exactly one circle of scalar multiples of a unitary intertwiner. Enumerate the matrix entries of $U$ and require its first nonzero entry to be a positive real number. This Borel condition leaves exactly one point in each nonempty fibre, so the projection of the normalised graph onto the space of pairs is injective. By {prf:ref}`thm-dsp-lusin-souslin` its image, which is the equivalence relation on $\operatorname{Irr}_d(D)$, is Borel, and the inverse of the projection is a Borel selector. Taking the countable disjoint union over $d$ proves the assertion for $\operatorname{Irr}(D)$.
:::

:::{prf:proposition} GNS presentation, Proposition 2.8 of {cite}`LupiniDixmierSpectra2026`
:label: prop-dsp-gns-presentation

Let $D$ be a separable C*-algebra, with the convention of {prf:ref}`def-dsp-spectrum` if $D$ is not unital. The quotient $P(D)/F_D$ admits a canonical classwise Borel isomorphism with $\widehat{D}$. More precisely, there are Borel maps $g\colon P(D)\to\operatorname{Irr}(D)$ and $v\colon\operatorname{Irr}(D)\to P(D)$ with $v(g(\varphi))=\varphi$ and $g(v(\pi))$ unitarily equivalent to $\pi$, such that $g(\varphi)$ is a GNS representation of $\varphi$. In particular $\varphi\mathrel{F_D}\psi$ if and only if $g(\varphi)\mathrel{E_D^{\mathrm{irr}}}g(\psi)$, the relation $F_D$ is Borel, and $g$ and $v$ induce mutually inverse Borel-definable bijections between $P(D)/F_D$ and $\widehat{D}$.

Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.pureStateGNSCodeMap`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/BorelGNSCodeSum.lean#L124-L129); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.gnsCodeFirstVectorPureState`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/BorelGNSPureVectorState.lean#L52-L56); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.measurable_pureStateGNSCodeMap`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/BorelGNSCodeSum.lean#L138-L147); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.measurable_gnsCodeFirstVectorPureState`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/BorelGNSPureVectorState.lean#L59-L63); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.gnsCodeFirstVectorPureState_leftInverse`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/BorelGNSPureVectorState.lean#L66-L70); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.pureStateGNSCodeMap_rightInverse_mod_unitary`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/BorelGNSCodeRightInverse.lean#L132-L146); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.pureStateGNSEquivalent_iff_codeUnitaryEquivalent`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/BorelGNSCodeEquivalence.lean#L77-L107); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nonunitalPureStateGNSCode`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/BorelGNSNonunitalLifts.lean#L36-L41); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nonunitalCodeFirstVectorPureState`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/BorelGNSNonunitalLifts.lean#L49-L52); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nonunitalGNS_firstVector_leftInverse`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/BorelGNSNonunitalLifts.lean#L80-L90); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nonunitalGNS_firstVector_rightInverse_mod_unitary`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/BorelGNSNonunitalLifts.lean#L93-L100); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.pureStateGNSEquivalent_iff_nonunitalCode`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/BorelGNSNonunitalLifts.lean#L59-L66); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nonunitalGNSClasswiseBorelEquivalence`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/BorelGNSNonunitalClasswise.lean#L84-L99).
:::

:::{prf:proof}

Choose a countable norm-dense rational $*$-subalgebra of $D$, enumerated as $(a_j)$ with $a_0=1$. For each pure state $\varphi$, apply the Gram–Schmidt process to the GNS vectors $[a_j]_\varphi$, always choosing the least index with nonzero residual. Their inner products are $\varphi(a_i^*a_j)$, so all tests and coefficients are Borel functions of $\varphi$, and so is the dimension $d$ at which the procedure stops. Identifying the resulting orthonormal basis with the fixed basis of $H_d$ gives a GNS representation $g(\varphi)$ of $\varphi$ with cyclic vector $e_0$, whose matrix coefficients are Borel on the dense subalgebra and hence, by norm approximation, on $D$; so $g$ is Borel for the strong-operator Borel structure. In the other direction put $v(\pi)(a)=\langle e_0,\pi(a)e_0\rangle$. This is a pure state, because every nonzero vector of an irreducible representation is cyclic and its vector state is pure ({prf:ref}`thm-dsp-irreducible-strongly-dense`), and it depends continuously on $\pi$. By construction $v(g(\varphi))=\varphi$, and $g(v(\pi))$ is unitarily equivalent to $\pi$ by {prf:ref}`thm-dsp-gns-uniqueness`, both being cyclic representations with cyclic vectors inducing the same state. Hence $g$ reduces $F_D$ to $E_D^{\mathrm{irr}}$, which is Borel by {prf:ref}`lem-dsp-intertwiner-selector`, and $v$ reduces $E_D^{\mathrm{irr}}$ to $F_D$. Lupini also shows that $F_D$ is idealistic, using the transport result (Proposition A.2 of {cite}`LupiniDixmierSpectra2026`), so that both quotients are Borel-definable spectra in the sense of {prf:ref}`def-dsp-borel-definable`.
:::

:::{prf:definition} Section 2.5 of {cite}`LupiniDixmierSpectra2026`
:label: def-dsp-measurable-embedding

Let $Q$ and $R$ be measurable spaces. A *measurable embedding* of $Q$ into $R$ is an injection $e\colon Q\to R$ such that $e(Q)$ is measurable in $R$ and $e$ is a measurable isomorphism of $Q$ onto $e(Q)$. One writes $Q\cong_{\mathrm{q}}R$ if $Q$ and $R$ are isomorphic measurable spaces. If $Q=X/E$ and $R=Y/F$ are quotient Borel spaces, a *classwise Borel embedding* is a measurable embedding $e$ such that $e$ and its inverse $e(Q)\to Q$ both have Borel lifts, and a *classwise Borel isomorphism* is a measurable isomorphism with Borel lifts in both directions.

Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.ClasswiseBorelEmbedding`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/PaperCantorBernsteinLifts.lean#L39-L53); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.MeasurableCantorBernstein.ClasswiseBorelEquivalence`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/PaperCantorBernsteinLifts.lean#L375-L387).
:::

:::{prf:remark}
:label: rem-dsp-pure-state-presentation

The relations $E_D^{\mathrm{irr}}$ and $F_D$ are Borel, the GNS construction of {prf:ref}`prop-dsp-gns-presentation` induces a classwise Borel isomorphism between $P(D)/F_D$ and $\widehat{D}$, and $F_D$ is an $F_\sigma$ relation on $P(D)$: it is the orbit relation of the continuous action of the unitary group of $D$, or of its unitisation, with the norm topology, by conjugation (Lemma 2.9 of {cite}`LupiniDixmierSpectra2026`). In particular $Q_D$ and $P(D)/F_D$ are isomorphic measurable spaces. Every Borel-definable bijection between spectra is a classwise Borel isomorphism (Lemma 2.4 of {cite}`LupiniDixmierSpectra2026`), so $\widehat{D}\cong_{\mathrm{BD}}\widehat{C}$ implies $Q_D\cong_{\mathrm{q}}Q_C$.
:::

(sec-dsp-cantor-bernstein)=
## Measurable Cantor–Bernstein

The Cantor–Bernstein argument passes to measurable spaces, because a measurable embedding maps measurable sets to measurable sets, and to classwise Borel embeddings, because the branch sets of the construction are measurable.

:::{prf:lemma} Measurable Cantor–Bernstein, Lemma 2.11 of {cite}`LupiniDixmierSpectra2026`
:label: lem-dsp-measurable-cantor-bernstein

If $f\colon Q\to R$ and $g\colon R\to Q$ are measurable embeddings of measurable spaces, then $Q\cong_{\mathrm{q}}R$. If $Q$ and $R$ are quotient Borel spaces and $f$ and $g$ are classwise Borel embeddings, then $Q$ and $R$ are classwise Borel isomorphic.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.paper_lem_cb_measurable_clause`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/PaperCantorBernstein.lean#L12-L16); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.MeasurableCantorBernstein.classwiseBorelEquivalence`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/PaperCantorBernsteinLifts.lean#L389-L396).
:::

:::{prf:proof}

A measurable embedding sends every measurable set to a measurable set, since its inverse on its measurable image is measurable. Put

$$
Q_0=Q\setminus g(R),\qquad Q_{n+1}=g(f(Q_n)),\qquad Q_*=\bigcup_{n\ge 0}Q_n;
$$

these sets are measurable. The usual Cantor–Bernstein bijection $h$ is $f$ on $Q_*$ and $g^{-1}$ on $Q\setminus Q_*$, which is contained in $g(R)$. Injectivity of $g$ gives $g(y)\in Q_*$ if and only if $y\in f(Q_*)$, so $h$ is a bijection whose inverse is $f^{-1}$ on $f(Q_*)$ and $g$ on $R\setminus f(Q_*)$. Both maps are measurable, being pasted from measurable maps on measurable pieces. Under the additional hypothesis, the preimages of these branch sets in the presenting spaces are invariant Borel sets; pasting the given Borel lifts of $f$ and $g^{-1}$ on the source branches, and of $f^{-1}$ and $g$ on the target branches, gives Borel lifts of $h$ and $h^{-1}$.
:::

(sec-dsp-trace-class)=
## Trace-class lemmas

Normal states enter the proof of the negative answer to the Borel-definable problem through two lemmas on trace-class operators: the square root is continuous from the trace class to the Hilbert–Schmidt class, and an irreducible representation is determined by any normal state it has. Throughout, $H$ is a separable complex Hilbert space, inner products are linear in the second variable, and $P_\xi$ is the orthogonal projection onto the span of a unit vector $\xi$. The entries [Compact operators and finite-dimensional C*-algebras](https://modernmath.com/functional-analysis/compact-operators/) and [Symmetric operator ideals](https://modernmath.com/functional-analysis/symmetric-operator-ideals/) treat these operator ideals in general.

:::{prf:theorem} Palmer, Theorems 9.1.32, 9.1.35 and 9.1.39 of {cite}`Palmer2001`
:label: thm-dsp-schatten-ideals

Let $H$ be a separable complex Hilbert space.

1. The *Hilbert–Schmidt operators*, the bounded operators $T$ on $H$ with $\sum_i\|Te_i\|^2<\infty$ for an orthonormal basis $(e_i)$, form a Hilbert space $\mathcal{S}_2(H)$ whose norm $\|T\|_2=(\sum_i\|Te_i\|^2)^{1/2}$ does not depend on the basis. It is a self-adjoint two-sided ideal of $B(H)$, with $\|AT\|_2\le\|A\|\,\|T\|_2$ and $\|TA\|_2\le\|T\|_2\|A\|$ for bounded $A$, in which the finite-rank operators are dense.
1. The *trace-class operators*, the finite sums of products of two Hilbert–Schmidt operators, form a Banach space $\mathcal{S}_1(H)$ with the norm $\|T\|_1=\operatorname{Tr}|T|$, where $|T|=(T^*T)^{1/2}$. It is a self-adjoint two-sided ideal of $B(H)$ with $\|AT\|_1\le\|A\|\,\|T\|_1$ and $\|TA\|_1\le\|T\|_1\|A\|$, in which the finite-rank operators are dense. The trace is a bounded linear functional with $|\operatorname{Tr}T|\le\|T\|_1$; it satisfies $\langle S,T\rangle_2=\operatorname{Tr}(S^*T)$ and $\operatorname{Tr}(ST)=\operatorname{Tr}(TS)$ for $S,T\in\mathcal{S}_2(H)$, and $\operatorname{Tr}(AT)=\operatorname{Tr}(TA)$ for bounded $A$ and $T\in\mathcal{S}_1(H)$. The positive square root of a positive trace-class operator is a Hilbert–Schmidt operator.

1. The map sending a bounded operator $A$ to the functional $T\mapsto\operatorname{Tr}(TA)$ is an isometric isomorphism of $B(H)$ onto the dual of $\mathcal{S}_1(H)$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.palmer_theorem_9_1_32`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/Schatten.lean#L35-L37); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.palmer_theorem_9_1_35`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/Schatten.lean#L45-L47); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.palmer_theorem_9_1_39`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/Schatten.lean#L107-L126).
:::

:::{prf:theorem} Powers–St{\o}rmer inequality, Lemma 4.1 of {cite}`PowersStormer1970`
:label: thm-dsp-powers-stormer

For positive trace-class operators $S$ and $T$ on a separable Hilbert space,

$$
\|S^{1/2}-T^{1/2}\|_2^2\le\|S-T\|_1.
$$

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.powers_stormer_lemma_4_1`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/Schatten.lean#L134-L146).
:::

:::{prf:lemma} Powers–St{\o}rmer, Lemma 3.1 of {cite}`LupiniDixmierSpectra2026`
:label: lem-dsp-square-root-continuity

For positive $S,T\in\mathcal{S}_1(H)$,

$$
\|S^{1/2}-T^{1/2}\|_2^2\le\|S-T\|_1.
$$

In particular the positive square-root map is continuous from the positive cone of $\mathcal{S}_1(H)$, with the trace norm, to $\mathcal{S}_2(H)$, with the Hilbert–Schmidt norm.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.paper_lem_sqrt`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/PaperSqrt.lean#L18-L28).
:::

:::{prf:proof}

The inequality is the trace-class case of {prf:ref}`thm-dsp-powers-stormer`, whose proof Lupini includes. Put $a=S^{1/2}$, $b=T^{1/2}$, $c=a-b$ and $j=\operatorname{sgn}(c)$. The identity $a^2-b^2=ac+cb$ holds without any commutativity assumption, and trace duality and cyclicity for products of Hilbert–Schmidt operators ({prf:ref}`thm-dsp-schatten-ideals`) give

$$
\|S-T\|_1\ge\bigl|\operatorname{Tr}\bigl(j(a^2-b^2)\bigr)\bigr|=\operatorname{Tr}\bigl(|c|(a+b)\bigr).
$$

Writing $c=c_+-c_-$,

$$
\operatorname{Tr}\bigl(|c|(a+b)\bigr)-\operatorname{Tr}(c^2)=\operatorname{Tr}\bigl(c_+(a+b-c)\bigr)+\operatorname{Tr}\bigl(c_-(a+b+c)\bigr)=2\operatorname{Tr}(c_+b)+2\operatorname{Tr}(c_-a)\ge 0,
$$

and $\operatorname{Tr}(c^2)=\|c\|_2^2$. The inequality shows that the square-root map is uniformly continuous, with modulus $\varepsilon\mapsto\varepsilon^{1/2}$.
:::

:::{prf:lemma} Common-state lemma, Lemma 3.2 of {cite}`LupiniDixmierSpectra2026`
:label: lem-dsp-common-state

Let $\pi\colon D\to B(H_\pi)$ and $\rho\colon D\to B(H_\rho)$ be irreducible representations of a C*-algebra $D$ on separable Hilbert spaces. Suppose that a state $\theta$ of $D$ has the form

$$
\theta(a)=\operatorname{Tr}(S\pi(a))=\operatorname{Tr}(T\rho(a))\qquad(a\in D)
$$

for positive trace-class operators $S$ on $H_\pi$ and $T$ on $H_\rho$ of trace one. Then $\pi$ and $\rho$ are unitarily equivalent.

Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.DixmierSpectra260926319v2.Certificate.CommonState.paper_lem_common_state`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CommonState.lean#L31-L57).
:::

:::{prf:proof}

Diagonalise $S$, keeping only its positive eigenvalues: $S=\sum_j\lambda_jP_{\xi_j}$, and put $\zeta_\pi=\sum_j\sqrt{\lambda_j}\,\xi_j\otimes e_j$ in $H_\pi\otimes\ell^2$, where $(e_j)$ is the standard basis of $\ell^2$. Then $\zeta_\pi$ is a unit vector and

$$
\langle\zeta_\pi,(\pi(a)\otimes I)\zeta_\pi\rangle=\sum_j\lambda_j\langle\xi_j,\pi(a)\xi_j\rangle=\theta(a).
$$

By {prf:ref}`thm-dsp-gns-uniqueness`, applied to the GNS representation $(\pi_\theta,H_\theta,\xi_\theta)$ of $\theta$ and to the restriction of $\pi\otimes I$ to the cyclic subspace of $\zeta_\pi$, the map $W_\pi\colon\pi_\theta(a)\xi_\theta\mapsto(\pi(a)\otimes I)\zeta_\pi$ extends to an isometric intertwiner from $\pi_\theta$ into $\pi\otimes I$, whose range is invariant under the representation and its adjoint. The same construction with $T$ gives an isometric intertwiner $W_\rho\colon H_\theta\to H_\rho\otimes\ell^2$ from $\pi_\theta$ into $\rho\otimes I$. The nonzero partial isometry $V=W_\rho W_\pi^*$ intertwines the two amplifications, so its matrix slices

$$
V_{kl}=(I\otimes\langle e_k,\cdot\rangle)\,V\,(I\otimes e_l)\colon H_\pi\to H_\rho
$$

satisfy $V_{kl}\pi(a)=\rho(a)V_{kl}$ for every $a\in D$. Some slice is nonzero, since otherwise all matrix coefficients of $V$ would vanish. By {prf:ref}`thm-dsp-schur-intertwiners` this slice is a nonzero scalar multiple of a unitary intertwiner, so $\pi$ and $\rho$ are unitarily equivalent.
:::

No measurable choice of spectral decompositions is involved, and $\theta$ need not be pure: what matters is that $\theta$ is normal in both representations.

(sec-dsp-collapse)=
## Essential constancy under actions of property (T) groups

The negative answer to the Borel-definable problem rests on a rigidity phenomenon: a Borel assignment of irreducible representations of a well-behaved algebra, constant on the orbits of an ergodic measure-preserving action of a group with property (T), is constant on a conull set up to unitary equivalence. The averaging maps in the hypothesis are what “well-behaved” means; Lupini verifies them for AF algebras, for all separable nuclear C*-algebras and for full group C*-algebras of countable amenable groups (Section 5 of {cite}`LupiniDixmierSpectra2026`); [](#sec-air-averaging) treats such averages in general. Throughout, $R_\Lambda^X$ denotes the orbit equivalence relation of an action of a group $\Lambda$ on a set $X$, and a *Borel homomorphism* from $R_\Lambda^X$ to an equivalence relation $E$ is a Borel map $f$ with $f(x)\mathrel{E}f(y)$ whenever $x\mathrel{R_\Lambda^X}y$.

:::{prf:definition} Property (T), Definition 1.1.3 of {cite}`BekkaHarpeValette2008`
:label: def-dsp-property-t

A countable group $\Lambda$ has *property (T)* if there are a finite set $Q\subseteq\Lambda$ and $\varepsilon>0$ such that every unitary representation $V$ of $\Lambda$ on a Hilbert space that has a unit vector $\xi$ with $\|V_g\xi-\xi\|<\varepsilon$ for all $g\in Q$ has a nonzero invariant vector.

Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.DiscretePropertyT`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PublishedPropertyT.lean#L20-L25).
:::

:::{prf:theorem} Collapse theorem, Theorem 4.1 of {cite}`LupiniDixmierSpectra2026`
:label: thm-dsp-collapse

Let $D$ be a separable unital C*-algebra. Suppose that for each $d$ and each $\pi\in\operatorname{Irr}_d(D)$ there are positive, trace-preserving, trace-norm contractive linear maps $\mathcal{A}_n^\pi\colon\mathcal{S}_1(H_d)\to\mathcal{S}_1(H_d)$, for $n\in\mathbb{N}$, with the following properties.

- (i) For each $d$ and $n$ the map $(\pi,T)\mapsto\mathcal{A}_n^\pi(T)$ is Borel for the trace norm.

- (ii) If $U\pi(a)U^*=\rho(a)$ for all $a\in D$, then $\mathcal{A}_n^\rho(UTU^*)=U\mathcal{A}_n^\pi(T)U^*$.

- (iii) For every $\pi$ and all unit vectors $\xi$ and $\eta$, $\|\mathcal{A}_n^\pi(P_\xi-P_\eta)\|_1\to 0$ as $n\to\infty$.

Let a countable group $\Lambda$ with property (T) act by Borel automorphisms on a standard Borel probability space $(X,\mu)$, preserving $\mu$ and acting ergodically. If $x\mapsto\pi_x\in\operatorname{Irr}(D)$ is a Borel map with $\pi_{gx}$ unitarily equivalent to $\pi_x$ for all $g\in\Lambda$ and $x\in X$, then $\pi_x$ belongs to one unitary equivalence class for $\mu$-almost every $x\in X$.

Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.DixmierSpectra260926319v2.Certificate.ae_equivalent_of_natural_averaging`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CollapseVariableDimension.lean#L49-L113); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.DixmierSpectra260926319v2.Certificate.NaturalTraceAveraging.ae_equivalent`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CollapseNaturalCodes.lean#L88-L164).
:::

:::{prf:proof}

The dimension of $\pi_x$ is an invariant Borel function with countable range, so by ergodicity it equals one fixed $d$ on an invariant conull Borel set. Work on this set and put $H=H_d$. For each $g\in\Lambda$, evaluate the selector of {prf:ref}`lem-dsp-intertwiner-selector` at $(\pi_x,\pi_{gx})$. Since $\Lambda$ is countable, this gives a jointly Borel field of unitaries with

$$
U(g,x)\pi_x(a)U(g,x)^*=\pi_{gx}(a)\qquad(a\in D).
$$

By {prf:ref}`thm-dsp-schur-intertwiners`, the composition defects are scalars: $U(g,hx)U(h,x)=c(g,h,x)U(gh,x)$ with $|c(g,h,x)|=1$. Conjugation removes the scalars: the operators $\beta(g,x)T=U(g,x)TU(g,x)^*$ on $\mathcal{S}_2(H)$ form a Borel unitary cocycle, $\beta(g,hx)\beta(h,x)=\beta(gh,x)$, and conjugation is jointly continuous from $U(H)\times\mathcal{S}_2(H)$ to $\mathcal{S}_2(H)$, as one checks on rank-one operators and extends by finite-rank approximation. Hence

$$
(V_gF)(x)=\beta(g,g^{-1}x)F(g^{-1}x)
$$

defines a unitary representation $V$ of $\Lambda$ on the Hilbert space $\mathcal{H}=L^2(X,\mu;\mathcal{S}_2(H))$; the cocycle identity gives multiplicativity and the invariance of $\mu$ gives unitarity.

Fix the first basis vector $e_0$ of $H$ and put $\varrho_n(x)=\mathcal{A}_n^{\pi_x}(P_{e_0})$. These are Borel fields of positive trace-one operators, and naturality gives $U(g,x)\varrho_n(x)U(g,x)^*=\mathcal{A}_n^{\pi_{gx}}(P_{U(g,x)e_0})$. Property (iii), applied in the single representation $\pi_{gx}$, therefore gives

$$
\|\varrho_n(gx)-U(g,x)\varrho_n(x)U(g,x)^*\|_1\to 0
$$

for all $g$ and $x$, and the norm is at most $2$. Put $F_n(x)=\varrho_n(x)^{1/2}$. By {prf:ref}`lem-dsp-square-root-continuity` these are Borel fields of Hilbert–Schmidt operators, with $\|F_n\|_{\mathcal{H}}^2=\int_X\operatorname{Tr}(\varrho_n(x))\,d\mu(x)=1$. Changing variables, using the inequality of {prf:ref}`lem-dsp-square-root-continuity` and dominated convergence,

$$
\|V_gF_n-F_n\|_{\mathcal{H}}^2\le\int_X\|\varrho_n(gx)-U(g,x)\varrho_n(x)U(g,x)^*\|_1\,d\mu(x)\to 0,
$$

uniformly on each finite subset of $\Lambda$. Only the vectors $F_n$ vary with $n$, so property (T) gives a nonzero invariant vector $F\in\mathcal{H}$.

Choose a Borel representative of $F$. Since $\Lambda$ is countable and $\mu$ is invariant, after removing an invariant null set we have $F(gx)=U(g,x)F(x)U(g,x)^*$ for all $g$ and $x$. The invariant function $x\mapsto\|F(x)\|_2^2$ is almost everywhere equal to a constant $c$, and $c>0$ because $\int_X\|F(x)\|_2^2\,d\mu(x)=\|F\|_{\mathcal{H}}^2>0$. On an invariant conull Borel set define $\varrho(x)=c^{-1}F(x)^*F(x)$; this is a Borel field of positive trace-one operators with $\varrho(gx)=U(g,x)\varrho(x)U(g,x)^*$, where measurability follows from $\|S^*S-T^*T\|_1\le(\|S\|_2+\|T\|_2)\|S-T\|_2$. The states

$$
\theta_x(a)=\operatorname{Tr}(\varrho(x)\pi_x(a))
$$

depend in a Borel way on $x$ and satisfy $\theta_{gx}=\theta_x$. Ergodicity, applied to a countable norm-dense subset of $D$, yields a single state $\theta$ with $\theta_x=\theta$ almost everywhere. This state is normal in every $\pi_x$ on that conull set, so {prf:ref}`lem-dsp-common-state` shows that all these irreducible representations are unitarily equivalent.
:::

:::{prf:corollary} Corollary 4.2 of {cite}`LupiniDixmierSpectra2026`
:label: cor-dsp-positive-restrictions

Under the hypotheses of {prf:ref}`thm-dsp-collapse`, let $S\subseteq X$ be a Borel set with $\mu(S)>0$. Every Borel homomorphism from the restriction of $R_\Lambda^X$ to $S$ to $E_D^{\mathrm{irr}}$ is constant modulo $E_D^{\mathrm{irr}}$ on a conull subset of $S$. If $\mu$ is nonatomic, then the restriction of $R_\Lambda^X$ to $S$ does not Borel reduce to $E_D^{\mathrm{irr}}$.

Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.DixmierSpectra260926319v2.Certificate.NaturalTraceAveraging.ae_equivalent_restrict`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CollapseNaturalCodes.lean#L190-L202); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.DixmierSpectra260926319v2.Certificate.NaturalTraceAveraging.not_borelReduces_restrict`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CollapseNaturalCodes.lean#L207-L216).
:::

:::{prf:proof}

The saturation $Y=\Lambda S$ is an invariant conull Borel set. Enumerate $\Lambda=\{g_n:n\ge 0\}$ with $g_0=e$, and let $n(x)$ be the least index with $g_{n(x)}x\in S$, a Borel function on $Y$. If $f$ is the given homomorphism, then $\tilde f(x)=f(g_{n(x)}x)$ is a Borel homomorphism from $R_\Lambda^Y$ to $E_D^{\mathrm{irr}}$ that agrees with $f$ on $S$, since $n(x)=0$ there; if $x$ and $y$ lie in one orbit, so do the selected points $g_{n(x)}x$ and $g_{n(y)}y$ of $S$. {prf:ref}`thm-dsp-collapse` shows that $\tilde f$ is essentially constant modulo $E_D^{\mathrm{irr}}$. If $f$ were a reduction, this would place a conull subset of $S$ in a single $\Lambda$-orbit, which is countable, contradicting nonatomicity.
:::

:::{prf:theorem} Glimm–Kadison transitivity, Corollary 7 of {cite}`GlimmKadison1960`
:label: thm-dsp-glimm-kadison-transitivity

Let $\pi$ be an irreducible representation of a unital C*-algebra $D$ on a Hilbert space $H$, and let $\xi,\eta\in H$ be unit vectors. Then there is a unitary $u\in D$ with $\pi(u)\xi=\eta$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.glimmKadison_corollary_7_unitary_transitivity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CollapseAFUnitaryApproximation.lean#L32-L39).
:::

:::{prf:proof}

This is part (a) of {prf:ref}`thm-kte-unitary-transitivity`.
:::

:::{prf:proposition} Finite-dimensional averaging, Proposition 5.4 of {cite}`LupiniDixmierSpectra2026`
:label: prop-dsp-af-averaging

Every separable unital AF algebra satisfies the hypotheses of {prf:ref}`thm-dsp-collapse`.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.hasTraceAveraging_of_iUnion_finiteDimensional`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CollapseAFTraceAveraging.lean#L177-L196); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.HasTraceAveraging.exists_averages`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CollapseAverageMeasurability.lean#L174-L212).
:::

:::{prf:proof}

Write $D$ as the closure of an increasing union of unital finite-dimensional subalgebras $D_n$. For $\pi\in\operatorname{Irr}_d(D)$ define

$$
\mathcal{A}_n^\pi(T)=\int_{U(D_n)}\pi(u)T\pi(u)^*\,dm_n(u),
$$

where $m_n$ is the normalised Haar measure of the compact group $U(D_n)$. These maps are positive, trace-preserving, trace-norm contractive and natural under intertwiners. If $D_n=\bigoplus_rM_{k_r}$ with matrix units $e^{(r)}_{ij}$, then

$$
\mathcal{A}_n^\pi(T)=\sum_r\frac{1}{k_r}\sum_{i,j=1}^{k_r}\pi(e^{(r)}_{ij})\,T\,\pi(e^{(r)}_{ji}),
$$

since the central phases kill the off-block terms and the unitary average on each matrix block gives the displayed expression. This proves Borel dependence, because multiplication of a trace-class operator by uniformly bounded strongly-* convergent operators is trace-norm continuous.

Fix an irreducible $\pi$ and unit vectors $\xi$ and $\eta$. The vectors $\pi(v)\xi$, for $v\in\bigcup_nU(D_n)$, are dense in the unit sphere. Indeed, choose a unitary $W$ on $H_\pi$ with $W\xi=\eta$ and a bounded selfadjoint $h$ with $W=e^{ih}$. Irreducibility and the bicommutant theorem give $\pi(D)''=B(H_\pi)$, and the selfadjoint form of the Kaplansky density theorem (Theorem 4.3.3 of {cite}`Murphy1990`) gives a uniformly bounded net of selfadjoint $h_\lambda\in\pi(D)$ converging strongly to $h$, so that $e^{ih_\lambda}\xi\to W\xi$. For a selfadjoint lift $a_\lambda\in D$ of $h_\lambda$ and a selfadjoint $a\in D_m$ approximating $a_\lambda$ in norm, the bound $\|e^{ia}-e^{ia_\lambda}\|\le\|a-a_\lambda\|$ shows that $\pi(e^{ia})\xi$ is as close to $\eta$ as desired, with $e^{ia}\in U(D_m)$. (Alternatively, {prf:ref}`thm-dsp-glimm-kadison-transitivity` gives a unitary $u\in D$ with $\pi(u)\xi=\eta$, and $u$ is a norm limit of unitaries in $\bigcup_nU(D_n)$, obtained as the unitary parts in the polar decompositions of approximants from $\bigcup_nD_n$.) Given $\varepsilon>0$, choose $v\in U(D_m)$ with $\|\pi(v)\xi-\eta\|<\varepsilon$. For $n\ge m$, invariance of Haar measure gives $\mathcal{A}_n^\pi(P_{\pi(v)\xi})=\mathcal{A}_n^\pi(P_\xi)$, and hence

$$
\|\mathcal{A}_n^\pi(P_\eta-P_\xi)\|_1\le\|P_\eta-P_{\pi(v)\xi}\|_1\le 2\|\eta-\pi(v)\xi\|<2\varepsilon.
$$

This proves property (iii).
:::

For the CAR algebra $M_{2^\infty}$, the closure of the increasing union of the matrix algebras $D_n=M_{2^n}$, the density in the proof of {prf:ref}`thm-dsp-collapse` has the explicit form $\varrho_n(x)=2^{-n}\sum_{i,j=1}^{2^n}\pi_x(e_{ij})P_{e_0}\pi_x(e_{ji})$.

(sec-dsp-crossed-product)=
## A simple crossed product of SL(3,Z) and the Borel-definable problem

The counterexample to the Borel-definable assertion is the reduced crossed product of the translation action of $\mathrm{SL}_3(\mathbb{Z})$ on its dyadic completion. Its point representations carry the ergodic action into the spectrum, where the collapse theorem applies. The entries [Crossed products](https://modernmath.com/functional-analysis/crossed-products/) and [AF algebras](https://modernmath.com/functional-analysis/af-algebras/) treat crossed products and the CAR algebra.

:::{prf:definition} Sections 1.3, 6.1 and 6.2 of {cite}`LupiniDixmierSpectra2026`
:label: def-dsp-dyadic-crossed-product

Let $\Gamma=\mathrm{SL}_3(\mathbb{Z})$, let $\Gamma_n$ be the kernel of the reduction map $\Gamma\to\mathrm{SL}_3(\mathbb{Z}/2^n\mathbb{Z})$, and let $K=\varprojlim_n\Gamma/\Gamma_n$ be the *dyadic completion* of $\Gamma$. The subgroups $\Gamma_n$ are normal of finite index with $\bigcap_n\Gamma_n=\{e\}$, so $K$ is an infinite compact metrisable group containing $\Gamma$ as a dense subgroup; $\Gamma$ acts on $K$ by left translation, and $m$ is the normalised Haar measure of $K$. Let $B=C(K)\rtimes_r\Gamma$ be the reduced crossed product for the action $\alpha_s(f)(z)=f(s^{-1}z)$, with canonical unitaries $u_s$, and let $\mathbb{E}\colon B\to C(K)$, $\mathbb{E}(\sum_sf_su_s)=f_e$, be the canonical conditional expectation. For $x\in K$, the *point representation* $\pi_x$ of $B$ on $\ell^2(\Gamma)$ is given by

$$
\pi_x(f)\delta_t=f(tx)\delta_t,\qquad\pi_x(u_s)\delta_t=\delta_{st},
$$

and $\varphi_x=\mathrm{ev}_x\circ\mathbb{E}$. The norm of $B$ on finite sums $\sum_sf_su_s$ is the supremum of the norms of their images under the representations $\pi_x$. Finally, $A=M_{2^\infty}$ is the CAR algebra.

Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.SL3Integer`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SL3DyadicCongruence.lean#L20-L20); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.sl3DyadicCongruenceKernel`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SL3DyadicCongruence.lean#L30-L30); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicCompletion`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SL3DyadicProductClosure.lean#L34-L34); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.sl3DyadicCompletionMap`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SL3DyadicProductClosure.lean#L54-L56); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedProduct`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/ReducedPointCrossedProduct.lean#L93-L94); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.reducedPointCrossedRepresentation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/ReducedPointCrossedProduct.lean#L134-L142); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.reducedPointCrossedExpectation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/ReducedPointCrossedExpectation.lean#L56-L59); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.reducedPointCrossedPureState`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/ReducedPointCrossedPureState.lean#L43-L50); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.CARAlgebra`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CollapseCARCompletion.lean#L24-L24).
:::

:::{prf:theorem} Kazhdan, Theorem 1.4.15, Theorem 1.7.1 and Example 1.7.4 of {cite}`BekkaHarpeValette2008`
:label: thm-dsp-kazhdan-sl3

The group $\mathrm{SL}_3(\mathbb{Z})$ has property (T).

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.bhv2008_example_1_7_4_i_SL3Z`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PublishedSL3PropertyT.lean#L21-L25).
:::

:::{prf:lemma} Lemma 6.1 of {cite}`LupiniDixmierSpectra2026`
:label: lem-dsp-compact-action

The left translation action of $\Gamma$ on $K$ is free, minimal, and ergodic with respect to the invariant nonatomic probability $m$. Moreover, $\Gamma$ has property (T).

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.sl3DyadicCompactAction`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SL3DyadicCompactAction.lean#L57-L70).
:::

:::{prf:proof}

Freeness follows by cancellation in $K$, and minimality from the density of $\Gamma$. Haar measure is invariant. If a function in $L^2(K,m)$ is fixed by $\Gamma$, strong continuity of the translation representation makes it fixed by $K$, and averaging over $K$ shows that it is constant; this proves ergodicity. Translation invariance gives all points the same mass, and a positive common mass would give the infinite set $K$ infinite total mass, so every point is null and $m$ is nonatomic. Property (T) of $\Gamma$ is {prf:ref}`thm-dsp-kazhdan-sl3`.
:::

:::{prf:proposition} Point representations, Proposition 6.2 of {cite}`LupiniDixmierSpectra2026`
:label: prop-dsp-point-representations

Each $\pi_x$ is irreducible, and

$$
\pi_x\simeq\pi_y\quad\Longleftrightarrow\quad y\in\Gamma x.
$$

The map $i\colon K\to P(B)$, $i(x)=\varphi_x$, is continuous and injective and reduces $R_\Gamma^K$ to $F_B$.

Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.DixmierSpectra260926319v2.Certificate.isIrreducibleRep_reducedPointCrossedRepresentation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CrossedRegularIrreducibility.lean#L116-L120); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.DixmierSpectra260926319v2.Certificate.reducedPointCrossed_unitaryEquivalent_iff_orbit`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/ReducedPointCrossedPureState.lean#L146-L165); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.DixmierSpectra260926319v2.Certificate.reducedPointCrossedPureState_apply`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/ReducedPointCrossedPureState.lean#L52-L58); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.DixmierSpectra260926319v2.Certificate.continuous_reducedPointCrossedPureState`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/ReducedPointCrossedPureState.lean#L61-L72); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.DixmierSpectra260926319v2.Certificate.injective_reducedPointCrossedPureState`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/ReducedPointCrossedPureState.lean#L75-L83); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.DixmierSpectra260926319v2.Certificate.reducedPointCrossedPureState_gnsEquivalent_iff_orbit`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/ReducedPointCrossedPureState.lean#L168-L183).
:::

:::{prf:proof}

If an operator $T$ commutes with $\pi_x(C(K))$, its $(r,t)$ matrix entry satisfies $(f(rx)-f(tx))T_{r,t}=0$ for all $f\in C(K)$. Freeness ({prf:ref}`lem-dsp-compact-action`) gives $rx\ne tx$ for $r\ne t$, so continuous functions force all off-diagonal entries to vanish. A diagonal operator that also commutes with the left translations $\pi_x(u_s)$ is scalar. Thus $\pi_x$ is irreducible.

If $y=sx$, the unitary $W_s\delta_t=\delta_{ts^{-1}}$ intertwines $\pi_x$ with $\pi_y$. Conversely, if $W$ is a unitary intertwiner from $\pi_x$ to $\pi_y$, then $W\delta_e$ is a nonzero common eigenvector of $\pi_y(C(K))$ with eigencharacter $f\mapsto f(x)$; a nonzero coordinate at $\delta_t$ gives $f(ty)=f(x)$ for every $f\in C(K)$, whence $ty=x$ and $y\in\Gamma x$.

The vector $\delta_e$ is cyclic for $\pi_x$, since its translates form the orthonormal basis, and its vector state is $\varphi_x$. By {prf:ref}`thm-dsp-irreducible-strongly-dense` this state is pure, and its GNS representation is $\pi_x$; so $\varphi_x\mathrel{F_B}\varphi_y$ if and only if $y\in\Gamma x$. The evaluations of $i$ at $b\in B$ are the continuous functions $x\mapsto\mathbb{E}(b)(x)$, and restriction to $C(K)$ recovers $x$. This proves continuity, injectivity and the reduction assertion.
:::

The structure of $B$ rests on the following published results. In the formalisation, exactness of $B$ is derived from the theorem of Ara, Exel and Katsura in item (c) of {prf:ref}`thm-dsp-exactness-inputs`, where Lupini verifies it directly from item (b), and the conditional expectation onto $C^*_r(\Gamma)$ is taken from item (d) of {prf:ref}`thm-dsp-nonnuclearity-inputs`, where Lupini constructs it.

:::{prf:theorem} Archbold–Spielberg, Theorem 1 and the following Corollary of {cite}`ArchboldSpielberg1994`
:label: thm-dsp-archbold-spielberg

If a countable discrete group acts freely and minimally by homeomorphisms on a compact Hausdorff space $X$, then the reduced crossed product $C(X)\rtimes_r\Gamma$ is simple.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.archboldSpielberg1994_corollary_theorem_1_simple_reducedPointCrossedProduct`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/ReducedPointCrossedSimplicity.lean#L289-L304).
:::

:::{prf:theorem} Exactness of reduced crossed products
:label: thm-dsp-exactness-inputs

- (a) (Theorem 6 and the following remark of {cite}`GuentnerHigsonWeinberger2005`) If $\Gamma$ is a countable group with an injective homomorphism into $\mathrm{GL}_n(F)$ for some field $F$, then the reduced group C*-algebra $C^*_r(\Gamma)$ is exact.

- (b) (definition on p. 170 and Theorem 5.2 of {cite}`KirchbergWassermann1999MathAnn`) If $\Gamma$ is a discrete group with $C^*_r(\Gamma)$ exact, then $\Gamma$ is exact: the reduced crossed-product functor for $\Gamma$ preserves short exact sequences of $\Gamma$-C*-algebras.

- (c) (Corollary 5.3 of {cite}`AraExelKatsura2013`) If $\Gamma$ is an exact discrete group acting on an exact C*-algebra $C$, then $C\rtimes_r\Gamma$ is exact.

- (d) (Theorems 6.4.15, 6.4.18, 6.5.1 and 6.5.2 of {cite}`Murphy1990`) Commutative C*-algebras are nuclear; the spatial norm is the least C*-norm on an algebraic tensor product of C*-algebras; the spatial tensor product of two $*$-homomorphisms is contractive; and nuclear C*-algebras are exact.

Formalised in part in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.guentnerHigsonWeinberger2005_theorem_6_specialLinearGroup_int`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/LinearGroupExactness.lean#L101-L104); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.kirchbergWassermann1999_theorem_5_2_exact_regular_action_sequences`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/RegularDiscreteGroupExactness.lean#L93-L128); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.araExelKatsura2013_corollary_5_3_exact_regular_crossedProduct`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SL3DyadicPublishedExactness.lean#L30-L34); Formalised in part in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.murphy1990_theorem_6_4_15_commutative_nuclear`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PublishedExactnessInputs.lean#L67-L69); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.murphy1990_theorem_6_4_18_exists_least_cstar_tensor_norm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PublishedSpatialTensorNorm.lean#L17-L20); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.murphy1990_theorem_6_5_1_minimal_tensor_map_contractive`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SpatialTensorExactness.lean#L28-L33); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.murphy1990_theorem_6_5_2_exact_of_nuclear`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PublishedExactnessInputs.lean#L30-L62).
:::

:::{prf:theorem} Nonnuclearity of reduced crossed products
:label: thm-dsp-nonnuclearity-inputs

- (a) (Theorem 3.8.7 of {cite}`BrownOzawa2008`) (Choi–Effros–Kirchberg) A C*-algebra has the completely positive approximation property if and only if it is nuclear.

- (b) (Theorem 4.2 of {cite}`Lance1973`) For a discrete group $\Gamma$, $C^*_r(\Gamma)$ is nuclear if and only if $\Gamma$ is amenable.

- (c) (Theorem 1.1.6 of {cite}`BekkaHarpeValette2008`) A discrete group that is amenable and has property (T) is finite.

- (d) (Exercise 4.1.4 of {cite}`BrownOzawa2008`) If $\Gamma$ acts on a compact Hausdorff space $X$ preserving a Borel probability measure $\mu$, then $\sum_sf_su_s\mapsto\sum_s\bigl(\int f_s\,d\mu\bigr)\lambda_s$ extends to a contractive completely positive map $C(X)\rtimes_r\Gamma\to C^*_r(\Gamma)$ that is the identity on $C^*_r(\Gamma)$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.hasUniqueCStarTensorNorm_iff_completelyPositiveApproximation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/NuclearCompressions/UniquenessApproximation.lean#L179-L184); Formalised in part in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.lance1973_theorem_4_2_amenable_of_reduced_nuclear`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PublishedReducedGroupNuclearity.lean#L170-L179); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.bhv2008_theorem_1_1_6_amenable_propertyT_finite`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PublishedDiscreteAmenability.lean#L32-L39); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.brownOzawa2008_exercise_4_1_4_invariantProbabilityExpectation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PublishedHaarRetraction.lean#L37-L48).
:::

:::{prf:theorem} Matrix limits, Theorems 6.1.3 and 6.3.11 of {cite}`Murphy1990`
:label: thm-dsp-matrix-limits

A unital C*-algebra that is the closure of an increasing union of unital subalgebras isomorphic to full matrix algebras is simple and nuclear.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.murphy1990_theorem_6_1_3_simple_of_dense_full_matrix_stages`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CARStructuralProperties.lean#L39-L45); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.murphy1990_theorem_6_3_11_nuclear_of_dense_full_matrix_stages`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CARStructuralProperties.lean#L50-L65).
:::

:::{prf:proposition} Proposition 6.3 of {cite}`LupiniDixmierSpectra2026`
:label: prop-dsp-simple-crossed-product

The algebra $B$ is simple, separable, unital, exact, nonnuclear and antiliminary.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.sl3Dyadic_structural_properties`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SL3DyadicStructuralProperties.lean#L30-L39).
:::

:::{prf:proof}

Simplicity follows from {prf:ref}`thm-dsp-archbold-spielberg` and {prf:ref}`lem-dsp-compact-action`. Lupini includes the argument: if $J$ is an ideal with $J\cap C(K)=0$ and $q\colon B\to B/J$ is the quotient map, freeness gives $\|\mathbb{E}(b)\|\le\|q(b)\|$ for all $b\in B$, by compressing with functions supported near a point where $|\mathbb{E}(b)|$ is maximal, so faithfulness of $\mathbb{E}$ forces $J=0$; and for a nonzero ideal $J$, the ideal $J\cap C(K)$ corresponds to a nonempty invariant open subset of $K$, which is $K$ by minimality, so $J=B$. The algebra is separable and unital because $K$ is compact metrisable and $\Gamma$ is countable.

For exactness, $\Gamma\subseteq\mathrm{GL}_3(\mathbb{Q})$, so $C^*_r(\Gamma)$ is exact and $\Gamma$ is exact by items (a) and (b) of {prf:ref}`thm-dsp-exactness-inputs`. Given an exact sequence $0\to I\to C\to C/I\to 0$, tensor it with the exact algebra $C(K)$, give the first factor the translation action and the second the trivial action, and take reduced crossed products; the canonical identification $(C(K)\otimes_{\min}C)\rtimes_r\Gamma\cong B\otimes_{\min}C$ then shows that $B\otimes_{\min}(\cdot)$ preserves the sequence. (Item (c) gives the same conclusion directly.)

For nonnuclearity, integration against Haar measure gives a unital completely positive projection $\Phi\colon B\to C^*_r(\Gamma)$ with $\Phi(\sum_sf_su_s)=\sum_s m(f_s)\lambda_s$, as in item (d) of {prf:ref}`thm-dsp-nonnuclearity-inputs`. If $B$ were nuclear, composing completely positive factorisations through matrix algebras for the inclusion $C^*_r(\Gamma)\subseteq B$ with $\Phi$ would show that $C^*_r(\Gamma)$ has the completely positive approximation property, hence is nuclear by item (a), so $\Gamma$ would be amenable by item (b). By item (c) the infinite property (T) group $\Gamma$ is not amenable: amenability gives almost invariant unit vectors in $\ell^2(\Gamma)$, property (T) then gives a nonzero invariant vector, and an invariant vector of $\ell^2(\Gamma)$ is constant and hence zero.

Finally, $B$ is infinite-dimensional, since it contains $C(K)$. In a simple infinite-dimensional unital C*-algebra every irreducible representation is faithful and infinite-dimensional. The intersection of its image with the compact operators is an ideal of the image; if it were nonzero, simplicity would make the identity compact, which is impossible in infinite dimension. So no irreducible image contains a nonzero compact operator, and in particular $B$ is antiliminary and not of type I.
:::

:::{prf:theorem} Farah, Proposition 3 of {cite}`Farah2011`
:label: thm-dsp-farah-car-lower-bound

Let $D$ be a separable C*-algebra whose pure-state relation $F_D$ is not smooth. Then the pure-state relation $F_A$ of the CAR algebra $A$ Borel reduces to $F_D$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.borelReduces_car_of_not_isTypeI`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CARSubquotientReduction.lean#L230-L236); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.borelReduces_eq_iff_isTypeI`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/GlimmMackeySmoothness.lean#L166-L173); Related declaration in the PaperFormalizer toolkit: [`Papers.DixmierSpectra260926319v2.Certificate.farah2011_proposition_3_car_reduction_of_nonsmooth`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/FarahCARLowerBound.lean#L28-L36).
:::

By Glimm's theorem, recalled as {prf:ref}`thm-dsp-glimm-type-i` below, $F_D$ is smooth exactly when $D$ is of type I, so {prf:ref}`thm-dsp-farah-car-lower-bound` is the Glimm–Elliott lower bound in its pure-state form.

:::{prf:theorem} Borel-definable separation, Theorem C, Proposition 6.3 and Theorem 6.4 of {cite}`LupiniDixmierSpectra2026`
:label: thm-dsp-borel-definable-separation

Let $A$ be the CAR algebra and $B=C(K)\rtimes_r\Gamma$.

- (a) The algebras $A$ and $B$ are simple, separable, unital, exact and antiliminary; $A$ is nuclear and $B$ is not.

- (b) $\widehat{A}\prec\widehat{B}$. In particular, the spectra of $A$ and $B$ admit no Borel-definable bijection.

- (c) The probability $\nu=i_*m$ on $P(B)$ has the following properties.

- (i) $\nu([\varphi]_{F_B})=0$ for every $\varphi\in P(B)$.

- (ii) For every Borel homomorphism $f$ from $F_B$ to $F_A$ there is $\psi\in P(A)$ with $\nu\{\varphi:f(\varphi)\mathrel{F_A}\psi\}=1$.

- (iii) For every Borel set $D\subseteq P(B)$ with $\nu(D)>0$, the assertion of (ii) holds for Borel homomorphisms from the restriction of $F_B$ to $D$ to $F_A$, with respect to the restriction of $\nu$ to $D$.



Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.sl3Dyadic_canonical_simple_separation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SL3DyadicCanonicalSeparation.lean#L80-L105); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.sl3Dyadic_strict_spectrum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SL3DyadicStrictSpectrumComparison.lean#L84-L96); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.sl3Dyadic_simple_separation_measure`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SL3DyadicSimpleSeparationMeasure.lean#L40-L82); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.sl3Dyadic_structural_properties`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SL3DyadicStructuralProperties.lean#L30-L39); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.carAlgebra_simple`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CARStructuralProperties.lean#L80-L81); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.carAlgebra_nuclear`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CARStructuralProperties.lean#L83-L84); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.carAlgebra_exact`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PublishedExactnessInputs.lean#L76-L77); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.carAlgebra_antiliminary`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CARStructuralProperties.lean#L99-L102); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.carCompletionSeparableSpace`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CollapseCARCompletion.lean#L137-L142).
:::

:::{prf:proof}

(a) For $B$ this is {prf:ref}`prop-dsp-simple-crossed-product`. The CAR algebra is separable and unital, simple and nuclear by {prf:ref}`thm-dsp-matrix-limits`, exact by item (d) of {prf:ref}`thm-dsp-exactness-inputs`, and infinite-dimensional, hence antiliminary by the last paragraph of the proof of {prf:ref}`prop-dsp-simple-crossed-product`.

(c) By {prf:ref}`prop-dsp-point-representations`, the preimage under $i$ of an $F_B$-class is empty or a single $\Gamma$-orbit. It is therefore countable, hence $m$-null because $m$ is nonatomic ({prf:ref}`lem-dsp-compact-action`); this proves (i). For (ii), $f\circ i$ is a Borel homomorphism from $R_\Gamma^K$ to $F_A$, and composing with the Borel GNS map of {prf:ref}`prop-dsp-gns-presentation` gives a Borel map $x\mapsto\pi_x\in\operatorname{Irr}(A)$ with $\pi_{gx}\simeq\pi_x$. {prf:ref}`thm-dsp-collapse` applies by {prf:ref}`prop-dsp-af-averaging` and {prf:ref}`lem-dsp-compact-action`, so $\pi_x$, and hence $f(i(x))$, is constant up to equivalence for $m$-almost every $x$; the set whose measure occurs in (ii) is Borel because $f$ and $F_A$ are Borel. For (iii), apply {prf:ref}`cor-dsp-positive-restrictions` on $i^{-1}(D)$ in the same way.

(b) The relation $F_B$ is not smooth. Lupini deduces this from {prf:ref}`prop-dsp-simple-crossed-product` and Glimm's theorem, {prf:ref}`thm-dsp-glimm-type-i`; the formalisation uses the following direct argument. If $c\colon P(B)\to 2^{\mathbb{N}}$ were a Borel map with $\varphi\mathrel{F_B}\psi$ if and only if $c(\varphi)=c(\psi)$, then each coordinate of $c\circ i$ would be an invariant Borel function on $K$, hence almost everywhere constant by ergodicity, and a conull set of points $x$ would have $i(x)$ in one $F_B$-class, contradicting (i). {prf:ref}`thm-dsp-farah-car-lower-bound` now gives a Borel reduction of $F_A$ to $F_B$, and {prf:ref}`prop-dsp-gns-presentation` turns it into a Borel-definable injection $\widehat{A}\to\widehat{B}$. If there were a Borel-definable injection $\widehat{B}\to\widehat{A}$, {prf:ref}`prop-dsp-gns-presentation` would give a Borel reduction $f$ of $F_B$ to $F_A$; by (ii) a conull set would be contained in one class of $F_B$, contradicting (i).
:::

The essential constancy concerns representation classes, not the output pure states, and it holds on every Borel set of positive $\nu$-measure, so it excludes even partially defined Borel lifts of an injective map $\widehat{B}\to\widehat{A}$ (Section 1.3 of {cite}`LupiniDixmierSpectra2026`).

(sec-dsp-ch)=
## Quotient Borel spaces under the continuum hypothesis

The positive half of the solution is a theorem about orbit quotients: under the continuum hypothesis, all quotient Borel spaces of nonsmooth $F_\sigma$ orbit relations of Polish group actions are isomorphic. The construction runs a transfinite recursion of length $\omega_1$, in which countable pieces of the two quotient $\sigma$-algebras are matched at each stage; the continuum hypothesis guarantees that each $\sigma$-algebra has at most $\aleph_1$ members, so that every measurable set is eventually scheduled. The entries [Polish group actions](https://modernmath.com/mathematical-logic/polish-group-actions/), [Finer Polish topologies](https://modernmath.com/mathematical-logic/finer-topologies/) and [Standard Borel spaces](https://modernmath.com/mathematical-logic/standard-borel-spaces/) contain the background. The construction uses the following published results.

:::{prf:theorem} Classical descriptive set theory
:label: thm-dsp-classical-dst

- (a) (Kuratowski–Ulam (Theorem 8.41(ii) of {cite}`Kechris1995`)) Let $X$ and $Y$ be second countable spaces and let $A\subseteq X\times Y$ have the Baire property. If every vertical section $\{y:(x,y)\in A\}$ is meagre, then $A$ is meagre.

- (b) (Montgomery–Novikov (Theorem 16.1 of {cite}`Kechris1995`)) Let $P$ be a measurable space, $G$ a Polish space and $A\subseteq P\times G$ measurable. Then the set of $p\in P$ for which $\{g:(p,g)\in A\}$ is comeagre in $G$ is measurable.

- (c) (Lusin–Novikov (Theorem 18.10 of {cite}`Kechris1995`)) Let $X$ and $Y$ be standard Borel spaces and $A\subseteq X\times Y$ a Borel set with countable vertical sections. Then the projection of $A$ to $X$ is Borel, $A$ has a Borel uniformisation on it, and $A$ is a countable union of Borel graphs.

Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.DixmierSpectra260926319v2.Certificate.kechris1995_theorem_8_41_kuratowski_ulam`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PublishedBorelResults.lean#L26-L32); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.kechris1995_theorem_16_1_comeager_sections`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/OrbitIdealisticWitness.lean#L45-L50); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.kechris1995_theorem_18_10_lusin_novikov`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PublishedBorelResults.lean#L39-L50).
:::

:::{prf:theorem} Becker–Kechris, Theorems 5.1.3(b) and 5.2.1, Corollary 5.1.6 of {cite}`BeckerKechris1996`
:label: thm-dsp-finer-polish-topologies

Let $G$ be a Polish group.

- (a) If $(\tau_n)$ is a sequence of Polish topologies on a set $X$, all finer than $\tau_0$, then the topology generated by $\bigcup_n\tau_n$ is Polish.

- (b) If $G$ acts continuously on a Polish space $X$ and $(A_n)$ is a sequence of invariant Borel subsets of $X$, then there is a finer Polish topology on $X$ in which every $A_n$ is clopen and the action is still continuous.

- (c) Every Borel action of $G$ on a standard Borel space $X$ is continuous for some Polish topology on $X$ that generates its Borel structure.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.beckerKechris1996_theorem_5_1_3_b`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PublishedResults.lean#L206-L211); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.beckerKechris1996_corollary_5_1_6`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PublishedResults.lean#L176-L191); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.beckerKechris1996_theorem_5_2_1`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PublishedResults.lean#L264-L275).
:::

:::{prf:theorem} Kechris–Macdonald, Lemma 3.8 of {cite}`KechrisMacdonald2016`
:label: thm-dsp-kechris-macdonald

Let $E$ and $F$ be Borel equivalence relations on standard Borel spaces $X\neq\varnothing$ and $Y$, with $E$ strongly idealistic, let $f$ be a Borel reduction of $E$ to $F$, and let $A\subseteq X$ be an $E$-invariant Borel set. Then the $F$-saturation of $f(A)$ is Borel, and there is a Borel map $g$ from it to $A$ with $f(g(y))\mathrel{F}y$ for all $y$.

Formalised in part in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.kechrisMacdonald2016_lemma_3_8`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/IdealisticQuotient.lean#L182-L218).
:::

:::{prf:theorem} Feldman–Moore, Theorem 2.3 of {cite}`Kechris2024`
:label: thm-dsp-feldman-moore

Every countable Borel equivalence relation on a standard Borel space is the orbit relation of a Borel action of a countable group.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.kechrisCBER_theorem_2_3_feldmanMoore`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CountableBorelRealization.lean#L51-L70).
:::

The theorem is due to Feldman and Moore {cite}`FeldmanMoore1977`; see the entry [Countable Borel equivalence relations](https://modernmath.com/mathematical-logic/countable-borel/).

:::{prf:theorem} Dougherty–Jackson–Kechris, Proposition 1.8 of {cite}`DJK1994`
:label: thm-dsp-djk-universal

Every countable Borel equivalence relation on a standard Borel space admits an injective Borel reduction to $E_\infty$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.doughertyJacksonKechris1994_proposition_1_8`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/StrictBorelComparison.lean#L87-L94).
:::

:::{prf:theorem} Theorem 5.10 of {cite}`Kechris2024`
:label: thm-dsp-e0-strict

Let $F(F_2,2)$ be the orbit relation of the shift action of $F_2$ on the free part of $2^{F_2}$, and $E(F_\omega,\mathbb{R})$ that of the shift action of the free group $F_\omega$ of countably infinite rank on $\mathbb{R}^{F_\omega}$. Then $E_0<_BF(F_2,2)<_BE(F_\omega,\mathbb{R})$.

Stated, without a proof, in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.KechrisCBERTheorem510`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/StrictBorelComparison.lean#L76-L78); Related declaration in the PaperFormalizer toolkit: [`Papers.DixmierSpectra260926319v2.Certificate.e0_strictBorelReduces_paperEInfinity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/StrictBorelComparison.lean#L130-L134).
:::

:::{prf:theorem} Quotient-Borel isomorphism under CH, Theorem 14.2 of {cite}`LupiniDixmierSpectra2026`
:label: thm-dsp-ch-quotient-isomorphism

Assume the continuum hypothesis. For $i=0,1$, let a Polish group $G^i$ act continuously on a Polish space $X^i$, and suppose that the orbit relation $E^i$ is nonsmooth and $F_\sigma$ in $X^i\times X^i$. Then $X^0/E^0$ and $X^1/E^1$ are isomorphic as measurable spaces. In particular each such quotient is isomorphic to $2^{\mathbb{N}}/E_0$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nonempty_measurableQuotientEquiv_of_CH`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CHGeometricOrdinaryQuotientEquivalence.lean#L48-L127); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nonempty_measurableQuotientEquiv_eventualEquality_of_CH_fsigma`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CHEventualEqualityApplication.lean#L24-L46).
:::

:::{prf:proof}

We outline Lupini's proof (Sections 13 and 14 of {cite}`LupiniDixmierSpectra2026`); no Borel lift of the final bijection is asserted. Write $Q^i=X^i/E^i$ and fix countable closed covers of the relations $E^i$.

*Local retractions.* For a nonsmooth $F_\sigma$ orbit quotient $Q=X/E$ and a countable family $\mathcal{A}$ of measurable subsets of $Q$, there are a measurable piece $H\subseteq Q$ that is classwise Borel isomorphic to $2^{\mathbb{N}}/E_0$ and unital Boolean $\sigma$-homomorphisms $r$ from the measurable subsets of $Q$ to those of $H$ and $j$ in the opposite direction with $r(A)=A\cap H$, $rj=\mathrm{id}$, and $jr$ fixing every member of the $\sigma$-algebra generated by $\mathcal{A}$ (Theorem 13.4 of {cite}`LupiniDixmierSpectra2026`). To prove this, one refines the topology so that the members of $\mathcal{A}$ become clopen ({prf:ref}`thm-dsp-finer-polish-topologies`(b)); the locus of locally closed orbits is then an invariant Borel set on which the orbit closures classify the orbits, and outside it the orbit closures carry, uniformly, Borel reductions of $E_0$ produced by fusion along the closed cover, using {prf:ref}`thm-dsp-classical-dst` (Lemmas 13.1–13.3 of {cite}`LupiniDixmierSpectra2026`). The map $j$ extends a set $B\subseteq H$ by the points outside $H$ at which a Borel family of zero–one probabilities, the Bernoulli pushforwards along these reductions of $E_0$, gives $B$ measure one. Classwise Borel maps between the pieces are obtained from Borel reductions by {prf:ref}`thm-dsp-kechris-macdonald`, {prf:ref}`thm-dsp-lusin-souslin` and {prf:ref}`thm-dsp-classical-dst`(c), and pasted by {prf:ref}`lem-dsp-measurable-cantor-bernstein`.

*The recursion.* For $\alpha<\omega_1$ one constructs increasing measurable cores $H^i_\alpha\subseteq Q^i$, each a countable union of essentially hyperfinite pieces, with isomorphisms $h_\alpha\colon H^0_\alpha\to H^1_\alpha$ having Borel lifts that extend one another; a common standard Borel label space $T_\alpha$ with quotient-Borel surjections $c^i_\alpha\colon Q^i\setminus H^i_\alpha\to T_\alpha$, compatible under Borel surjections $T_\beta\to T_\alpha$, and a reservoir of copies of $2^{\mathbb{N}}/E_0$ over $T_\alpha$ in each residual (Lemma 14.1 of {cite}`LupiniDixmierSpectra2026`); matching Borel families of zero–one probabilities $\lambda^i_{\alpha,t}$ on the cores, which define sections $j^i_\alpha(B)=B\cup\{q\notin H^i_\alpha:\lambda^i_{\alpha,c^i_\alpha(q)}(B)=1\}$ whose ranges correspond under $h_\alpha$; coherence identities making each stage absorb all earlier ones; and increasing compatible Polish topologies on both presentations, whose countable joins are Polish by {prf:ref}`thm-dsp-finer-polish-topologies`(a). At a successor stage, a prescribed measurable set $A$ on the active side is absorbed: the history extends so that $A=j^i_{\alpha+1}(A\cap H^i_{\alpha+1})$ (Lemma 14.3 of {cite}`LupiniDixmierSpectra2026`). At a countable limit, the data extend with label space the inverse limit of the earlier ones (Lemma 14.4 of {cite}`LupiniDixmierSpectra2026`). Both extension lemmas are proved in ZFC.

*Scheduling.* Start with two disjoint classwise Borel copies of $2^{\mathbb{N}}/E_0$ on each side, one as the core and one as the reservoir, matched via $E_0$, with a singleton label space. Under the continuum hypothesis each quotient $\sigma$-algebra has at most $\aleph_1$ members, so every measurable set of either side can be scheduled as the prescribed set at an active stage of that side, with both sides active cofinally below every countable limit. After the construction through all $\alpha<\omega_1$, every singleton is eventually fixed by a retraction and hence lies in a core, so $h=\bigcup_{\alpha<\omega_1}h_\alpha$ is a bijection $Q^0\to Q^1$. If a measurable $A\subseteq Q^0$ enters a section range, matched with $B\subseteq Q^1$, every later core map preserves membership in these two sets, and every point eventually belongs to a core, so $h(A)=B$. Scheduling the target sets in the same way shows that $h^{-1}$ is measurable.

Finally, $E_0$ is itself a nonsmooth $F_\sigma$ orbit relation: it is the orbit relation of the continuous action of the countable group of finitely supported elements of $(\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}}$ on $2^{\mathbb{N}}$, whose orbit relation is the countable union of the closed graphs of its elements.
:::

:::{prf:corollary} Countable Borel quotients under CH, Corollary 14.5 of {cite}`LupiniDixmierSpectra2026`
:label: cor-dsp-ch-countable-quotients

Assume the continuum hypothesis. Then all nonsmooth countable Borel equivalence relations have isomorphic quotient Borel spaces. In particular the quotient spaces of $E_0$ and $E_\infty$ are isomorphic measurable spaces, although $E_0<_BE_\infty$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nonempty_measurableQuotientEquiv_of_CH_countable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CHCountableOrdinaryQuotientEquivalence.lean#L78-L89); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.paper_eventualEquality_paperEInfinity_of_CH`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CHCountableStrictComparison.lean#L26-L36).
:::

:::{prf:proof}

Let $E$ be a nonsmooth countable Borel equivalence relation on a standard Borel space $X$. By {prf:ref}`thm-dsp-feldman-moore`, $E$ is the orbit relation of a Borel action of a countable discrete group $G$. Give $X$ a compatible Polish topology for which this action is continuous ({prf:ref}`thm-dsp-finer-polish-topologies`(c)). For each $g\in G$ the graph of the homeomorphism $x\mapsto g\cdot x$ is closed in $X^2$, so $E=\bigcup_{g\in G}\operatorname{graph}(g)$ is $F_\sigma$, and {prf:ref}`thm-dsp-ch-quotient-isomorphism` applies. The change of topology preserves the Borel sets, and hence the quotient $\sigma$-algebra. The strict comparison $E_0<_BE_\infty$ is classical. By {prf:ref}`thm-dsp-e0-strict`, $E_0<_BF(F_2,2)$, and $F(F_2,2)$ Borel reduces to $E_\infty$, being its restriction to an invariant Borel set (alternatively, by {prf:ref}`thm-dsp-djk-universal`). Hence $E_0\le_BE_\infty$, while $E_\infty\le_BE_0$ would give $F(F_2,2)\le_BE_0$.
:::

Kechris asks whether two countable Borel equivalence relations with isomorphic quotient Borel spaces must be Borel bireducible (Problem 2.34 of {cite}`Kechris2024`); {prf:ref}`cor-dsp-ch-countable-quotients` gives a negative answer under the continuum hypothesis.

The application to spectra rests on the following results of Glimm, of Glimm and Kadison, and of Farah.

:::{prf:theorem} Glimm, Theorem 1, (a2)$\Leftrightarrow$(a5), and Theorem 2, (a1)$\Leftrightarrow$(a3) of {cite}`Glimm1961`
:label: thm-dsp-glimm-type-i

For a separable C*-algebra $D$ the following are equivalent:

- (a) every representation of $D$ generates a von Neumann algebra of type I;

- (b) the image of every irreducible representation of $D$ contains all compact operators on its space;

- (c) the Mackey Borel structure of $\widehat{D}$ is countably separated.

A separable C*-algebra is *of type I* if it satisfies these conditions; equivalently, by {prf:ref}`prop-dsp-gns-presentation`, its pure-state relation $F_D$ is smooth.

Formalised in part in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.glimm1961_theorem_2_a3_a5`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/GlimmMackeySmoothness.lean#L187-L214); Formalised in part in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.borelReduces_eq_iff_isTypeI`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/GlimmMackeySmoothness.lean#L166-L173).
:::

:::{prf:theorem} Glimm–Kadison, Corollary 8 of {cite}`GlimmKadison1960`
:label: thm-dsp-glimm-kadison-conjugacy

Two pure states $\varphi$ and $\psi$ of a unital C*-algebra $D$ have unitarily equivalent GNS representations if and only if there is a unitary $u\in D$ with $\varphi(b)=\psi(u^*bu)$ for all $b\in D$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.glimmKadison_corollary_8_pure_state_conjugacy`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PureStateOrbitPublishedResults.lean#L76-L113).
:::

:::{prf:theorem} Farah, Proposition 7 of {cite}`Farah2011`
:label: thm-dsp-farah-fsigma

For a separable C*-algebra $D$, the relation $F_D$ is a countable union of closed subsets of $P(D)\times P(D)$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.farah_proposition_7_pure_state_equivalence_closed_cover`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PureStateOrbitPublishedResults.lean#L210-L234).
:::

:::{prf:lemma} Pure-state orbit presentations, Lemma 2.9 of {cite}`LupiniDixmierSpectra2026`
:label: lem-dsp-pure-state-fsigma

For every separable C*-algebra $D$, the relation $F_D$ is an $F_\sigma$ relation on the Polish space $P(D)$, and it is the orbit relation of the continuous action by conjugation of the unitary group of $D$, or of its unitisation if $D$ is not unital, with the norm topology.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.farah_proposition_7_pure_state_equivalence_closed_cover`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PureStateOrbitPublishedResults.lean#L210-L234); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.pureStateGNSEquivalent_iff_unitary_orbit`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PureStateOrbitPublishedResults.lean#L238-L255); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.continuousSMul_unitaryPureStateAction`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PureStateInnerAction.lean#L95-L109); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.pureStateGNSEquivalent_iff_nonaugmentation_orbit`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PureStateOrbitPublishedResults.lean#L259-L272); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.continuousSMul_unitizationNonAugmentation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/UnitizationPureStateRestriction.lean#L141-L145); Related declaration in the PaperFormalizer toolkit: [`Papers.DixmierSpectra260926319v2.Certificate.nonempty_CHPolishOrbitRealization_pureState`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CHPureStateSpectra.lean#L34-L79).
:::

:::{prf:proof}

Let $D^+$ be $D$ if $D$ is unital and its unitisation otherwise. The pure-state space of $D^+$ is a $G_\delta$ subset of its compact metrisable state space; in the nonunital case $P(D)$ is identified with the invariant open subset of $P(D^+)$ obtained by removing the character that vanishes on $D$. The unitary group of $D^+$ is Polish in the norm topology, and its action $\varphi\mapsto\varphi(u^*\cdot u)$ on pure states is jointly continuous for the norm and weak* topologies. By {prf:ref}`thm-dsp-glimm-kadison-conjugacy`, its orbits are the classes of $F_D$. {prf:ref}`thm-dsp-farah-fsigma` shows that $F_D$ is $F_\sigma$. Lupini also gives the explicit closed sets: for countable norm-dense sets $U$ of unitaries and $S$ of contractions, $\varphi\mathrel{F_D}\psi$ if and only if there is $u\in U$ with $|\varphi(a)-\psi(uau^*)|\le 1$ for all $a\in S$, because inequivalent pure states are at distance $2$ (Corollary 9 of {cite}`GlimmKadison1960`).
:::

:::{prf:theorem} CH spectra, Theorem B and Corollary 14.6 of {cite}`LupiniDixmierSpectra2026`
:label: thm-dsp-ch-spectra

Assume the continuum hypothesis.

- (a) If a Polish group acts continuously on a Polish space $X$ and its orbit relation $E$ is nonsmooth and $F_\sigma$, then $X/E\cong_{\mathrm{q}}2^{\mathbb{N}}/E_0$.

- (b) The quotient measurable spectra $Q_C$ and $Q_D$ of any two separable C*-algebras $C$ and $D$ that are not of type I are isomorphic measurable spaces, without simplicity or unitality assumptions.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nonempty_measurableQuotientEquiv_eventualEquality_of_CH_fsigma`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CHEventualEqualityApplication.lean#L24-L46); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nonempty_pureStateQuotientEquiv_of_CH`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CHPureStateSpectra.lean#L93-L106).
:::

:::{prf:proof}

Part (a) is {prf:ref}`thm-dsp-ch-quotient-isomorphism` applied to the given action and to the action of the finitely supported elements of $(\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}}$ on $2^{\mathbb{N}}$. For (b), the relation $F_D$ is the $F_\sigma$ orbit relation of a continuous action of a Polish group on $P(D)$, by {prf:ref}`lem-dsp-pure-state-fsigma`, and it is nonsmooth because $D$ is not of type I, by {prf:ref}`thm-dsp-glimm-type-i` and {prf:ref}`prop-dsp-gns-presentation`. The same holds for $C$, so {prf:ref}`thm-dsp-ch-quotient-isomorphism` gives $P(C)/F_C\cong_{\mathrm{q}}P(D)/F_D$, and {prf:ref}`prop-dsp-gns-presentation` identifies these quotients with $Q_C$ and $Q_D$.
:::

In particular, under the continuum hypothesis $Q_A\cong_{\mathrm{q}}Q_B$ for the algebras of {prf:ref}`thm-dsp-borel-definable-separation`, although $\widehat{A}\prec\widehat{B}$. Composed with the point-state map $i$, such an isomorphism cannot even have a Haar-measurable lift, by {prf:ref}`cor-dsp-positive-restrictions` and {prf:ref}`prop-dsp-af-averaging` (after Corollary 14.6 of {cite}`LupiniDixmierSpectra2026`).

(sec-dsp-solution)=
## The solution of Dixmier's problem

Let $\Phi$ be the assertion that the quotient measurable spectra of any two simple separable C*-algebras that are not of type I are isomorphic measurable spaces. The positive half of its independence is {prf:ref}`thm-dsp-ch-spectra`. The negative half is proved in [](#sec-msr-spectra-reading), by means of the model that is constructed in [](#sec-srm-model).

:::{prf:theorem} The measurable Dixmier problem, Theorem A of {cite}`LupiniDixmierSpectra2026`
:label: thm-dsp-measurable-dixmier

The assertion $\Phi$ is independent of ZFC, relative to the consistency of ZFC. More precisely, the continuum hypothesis implies $\Phi$, whereas in the model obtained from a model of ZFC and the generalised continuum hypothesis by the countable-support iteration of Sacks forcing of length $\omega_2$, the quotient measurable spectrum of the simple separable unital C*-algebra $\mathcal{U}$ of [](#sec-usp-universal) is not isomorphic to that of the CAR algebra. Thus $\mathrm{Con}(\mathrm{ZFC})$, $\mathrm{Con}(\mathrm{ZFC}+\Phi)$ and $\mathrm{Con}(\mathrm{ZFC}+\neg\Phi)$ are equivalent.

Formalised in part in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nonempty_pureStateQuotientEquiv_of_CH`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CHPureStateSpectra.lean#L93-L106); Formalised in part in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.exists_countable_zfcModel_internalCH`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/GodelConsistencyCH.lean#L30-L43); Formalised in part in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.exists_simple_not_spectrumMeasurableEquiv_of_codedReading`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SacksConsistency.lean#L40-L45); Formalised in part in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.exists_countable_zfcModel_reading`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SacksConsistency.lean#L33-L36).
:::

:::{prf:proof}

That the continuum hypothesis implies $\Phi$ is part (b) of {prf:ref}`thm-dsp-ch-spectra`, and Gödel's theorem that the consistency of ZFC implies that of ZFC with the continuum hypothesis, as cited in (Corollary 14.6 of {cite}`LupiniDixmierSpectra2026`), gives $\mathrm{Con}(\mathrm{ZFC})\Rightarrow\mathrm{Con}(\mathrm{ZFC}+\Phi)$. For the negative half, $\mathcal{U}$ is separable, unital, simple and not of type I, and its spectrum is Borel-definably isomorphic to that of the full group C*-algebra $C^*(F_\infty)$ of the free group of countably infinite rank, by {prf:ref}`thm-usp-universal`. Lupini proves that $Q_{C^*(F_\infty)}$ and the spectrum of the CAR algebra are not isomorphic measurable spaces in the iterated Sacks model (Theorem 15.15 and Corollary 15.16 of {cite}`LupiniDixmierSpectra2026`). The proof analyses, by fusion arguments for Sacks trees, a measurable isomorphism of the two pure-state presentations in the extension. Since $\mathcal{U}$ and the CAR algebra are simple and not of type I, $\neg\Phi$ holds in that model.

A second proof of $\mathrm{Con}(\mathrm{ZFC})\Rightarrow\mathrm{Con}(\mathrm{ZFC}+\neg\Phi)$ is given in full in these pages. By {prf:ref}`thm-msr-model` there is a model of ZFC that satisfies a reading principle, and this principle implies $\neg\Phi$. The model is a version of the iterated Sacks model, and {prf:ref}`rem-msr-status` explains how the consistency statement follows.
:::

The assertion $\Phi$ is equivalent to a statement on two algebras: by {prf:ref}`thm-usp-equivalent`, $\Phi$ holds if and only if $Q_{C^*(F_\infty)}$ is isomorphic to the spectrum of the CAR algebra, or if and only if $Q_{\mathcal{U}}$ is. Lupini asks whether $\mathrm{ZFC}+\Phi+\neg\mathrm{CH}$ is consistent, or whether $\Phi$ implies the continuum hypothesis over ZFC (Question 20.1 of {cite}`LupiniDixmierSpectra2026`).

In the Borel-definable category, {prf:ref}`thm-dsp-borel-definable-separation` refutes the analogue of $\Phi$ in ZFC; the nuclear algebras nevertheless have one common spectrum.

:::{prf:theorem} Nuclear spectra, Theorem E of {cite}`LupiniDixmierSpectra2026`
:label: thm-dsp-nuclear-spectra

Every spectrum of a separable nuclear C*-algebra admits a Borel-definable injection into the spectrum of the CAR algebra. If $D_0$ and $D_1$ are separable nuclear C*-algebras that are not of type I, then

$$
\widehat{D_0}\cong_{\mathrm{BD}}\widehat{D_1}\cong_{\mathrm{BD}}\widehat{M_{2^\infty}}\cong_{\mathrm{BD}}\widehat{\mathcal{O}_2},
$$

where $\mathcal{O}_2$ is the Cuntz algebra. No simplicity, unitality or UCT assumption is required.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nuclear_spectrumBorelEmbeds_car`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/NuclearTheorems.lean#L42-L45); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nuclear_spectrumBorelEquiv`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/NuclearTheorems.lean#L57-L63).
:::

:::{prf:proof}

This is {prf:ref}`thm-cpa-spectra`(a) and (b).
:::

By {prf:ref}`thm-cpa-equivalence` a nuclear C*-algebra has the completely positive approximation property. The proof in [](#sec-ncc-nuclear-car) uses it to present every separable unital nuclear C*-algebra as a compression of the CAR algebra. The proof of the paper is different (Theorems 10.1 and 10.2 of {cite}`LupiniDixmierSpectra2026`). Lupini transports representations of the aperiodic Cuntz groupoid through a Borel isomorphism with the stabilised CAR groupoid, inserts the periodic part separately, embeds every nuclear spectrum into the Cuntz spectrum by Fock induction and $\mathcal{O}_2$-absorption, and concludes with the Glimm–Elliott lower bound of {prf:ref}`thm-dsp-farah-car-lower-bound` and a Borel-definable Cantor–Bernstein theorem. This extends Elliott's comparison of AF algebras {cite}`Elliott1977Mackey` and Thomas's comparison of duals of amenable groups (Theorem 6.1 of {cite}`Thomas2015`).

:::{prf:remark} Further results
:label: rem-dsp-further-results

The paper contains several further results. The first one is not formalised, and the other ones are formalised. For nuclear C*-algebras see also {prf:ref}`thm-cpa-spectra`.

- *Choiceless models* (Theorem D, Theorems 17.1 and 18.2 of {cite}`LupiniDixmierSpectra2026`). In $\mathrm{ZF}+\mathrm{DC}+\mathrm{AD}$, and in the symmetric Solovay model obtained from a model of ZFC with an inaccessible cardinal, there is no injection at all from $Q_B$ to $Q_A$; the finite-permutation Feferman–Lévy model over $L$ satisfies $\Phi$.

- *Rigidity for nuclear algebras* (Theorem F of {cite}`LupiniDixmierSpectra2026`). For a countable group with property (T) acting ergodically by measure-preserving Borel automorphisms of a standard Borel probability space, every Borel homomorphism from its orbit relation to $E_D^{\mathrm{irr}}$, for a separable nuclear C*-algebra $D$, is essentially constant, also on every Borel set of positive measure. The paper applies {prf:ref}`thm-dsp-collapse` with averaging maps built from Haagerup's positive approximate diagonals (Proposition 5.2 of {cite}`LupiniDixmierSpectra2026`), compare {prf:ref}`thm-air-diagonal`. In {prf:ref}`thm-ncc-collapse` the result is deduced from the case of the CAR algebra, without Haagerup's theorem.

- *Group duals* (Theorem G of {cite}`LupiniDixmierSpectra2026`). For every countable amenable group $H$ there is no Borel-definable injection from the unitary dual of $F_\infty$ to that of $H$; in particular the dual of $\bigoplus_{n\in\mathbb{N}}\mathrm{Sym}(3)$ is strictly below that of $F_\infty$, answering a question of Thomas (p. 1762 of {cite}`Thomas2015`). This is proved in {prf:ref}`thm-udf-separation` and {prf:ref}`cor-udf-sym`. The same holds with a free group of finite rank at least two in place of $F_\infty$, see {prf:ref}`cor-udf-finite-rank`.

- *Unitary cocycles* (Section 11 of {cite}`LupiniDixmierSpectra2026`). The equivalence of the irreducible unitary cocycles of $E_0$, for the product measure, is strictly below that of $E_\infty$, and it is Borel bireducible with $E_D^{\mathrm{irr}}$ for every separable nuclear C*-algebra $D$ that is not of type I. This is proved in {prf:ref}`thm-uce-zero` and {prf:ref}`thm-uce-separation`.

- *Square summable sequences and incomparable spectra* (Corollaries 11.2 and 11.3 of {cite}`LupiniDixmierSpectra2026`). Let $R$ be the orbit relation of an ergodic action of a countable group with property (T) by measure-preserving Borel automorphisms of a standard Borel probability space without atoms. Every Borel homomorphism from $R$ to the relation of having a square summable difference on $[0,1]^{\mathbb{N}}$ is essentially constant. If $D$ is a separable nuclear C*-algebra that is not of type I, then none of $R$ and $E_\infty$ is Borel reducible to $E_D^{\mathrm{irr}}$, and $E_D^{\mathrm{irr}}$ is not Borel reducible to any of them. This is proved in {prf:ref}`thm-sqs-rigidity` and in {prf:ref}`thm-ncc-collapse`.

- *Purely infinite algebras* (Section 11 of {cite}`LupiniDixmierSpectra2026`). There is a separable unital C*-algebra that is simple, purely infinite, exact and isomorphic to its tensor product with $\mathcal{O}_2$, and whose spectrum is strictly above that of $\mathcal{O}_2$. This is proved in {prf:ref}`thm-tns-example`, see {prf:ref}`rem-tns-elliott` for the relation to the algebra of the paper.

- *Consequences for nuclear algebras* (Corollaries 10.3–10.5 and 11.1 of {cite}`LupiniDixmierSpectra2026`). The spectra of two separable nuclear C*-algebras are always comparable, and for simple ones there are only two possibilities. The spectrum of such an algebra embeds in that of every separable C*-algebra that is not of type I, and it is strictly below the unitary dual of $F_\infty$. If $H$ is a countable amenable group and $C^*(H)$ is not of type I, then $C^*(H)$ has the spectrum of the CAR algebra. This is proved in {prf:ref}`thm-ncc-spectra`, {prf:ref}`thm-ncc-comparability`, {prf:ref}`thm-ncc-amenable-duals` and {prf:ref}`thm-ncc-strict` and in {prf:ref}`cor-ncc-direct-sum`.
:::

% formalisation-note
The formalisation is in Lean 4 with Mathlib in the PaperFormalizer toolkit (<https://github.com/eulogica/PaperFormalizerToolkit>), in the folder `Papers/DixmierSpectra260926319v2/` at commit `9b008cc3dce4a77856ce35b39046bc227a2848d9`, following version 2 of arXiv:2609.26319 (13 October 2026) by Lupini; it carries no paper markers. It formalises {prf:ref}`lem-dsp-measurable-cantor-bernstein`, in two declarations for its two clauses; {prf:ref}`lem-dsp-square-root-continuity`; {prf:ref}`lem-dsp-common-state`, for separable Hilbert spaces and an arbitrary functional $\theta$; {prf:ref}`lem-dsp-intertwiner-selector`, for Borel families of pairs on one dimension stratum; {prf:ref}`prop-dsp-gns-presentation`, as Borel maps between pure states and codes of irreducible representations on fixed Hilbert spaces; {prf:ref}`thm-dsp-collapse`, also for nonunital separable algebras, and {prf:ref}`cor-dsp-positive-restrictions`, both with the averaging hypotheses required only on rank-one projections; {prf:ref}`prop-dsp-af-averaging`; {prf:ref}`lem-dsp-compact-action`; {prf:ref}`prop-dsp-point-representations`, for free actions of countable groups on compact Hausdorff spaces; {prf:ref}`prop-dsp-simple-crossed-product` and {prf:ref}`thm-dsp-borel-definable-separation`, with $B$ realised as the closure of the algebra generated by the point representations, which is the reduced crossed product by the norm formula in {prf:ref}`def-dsp-dyadic-crossed-product`, and with spectra coded by irreducible representations on fixed Hilbert spaces; {prf:ref}`lem-dsp-pure-state-fsigma`, {prf:ref}`thm-dsp-ch-quotient-isomorphism`, {prf:ref}`cor-dsp-ch-countable-quotients` and {prf:ref}`thm-dsp-ch-spectra`, the last with spectra presented by pure states. The intermediate results of Lupini's Sections 13 and 14, outlined in the proof of {prf:ref}`thm-dsp-ch-quotient-isomorphism`, are formalised but not stated separately here. The properties of the algebra $\mathcal{U}$ and the equivalent forms of $\Phi$ are formalised as described in [](#sec-usp-universal-simple-spectrum). {prf:ref}`thm-dsp-nuclear-spectra` and the results of {prf:ref}`rem-dsp-further-results` on nuclear algebras are formalised with proofs that differ from those of the paper, see [](#sec-ncc-nuclear-car). They are proved for the completely positive approximation property and, by {prf:ref}`thm-dsp-nonnuclearity-inputs`(a), hold for nuclearity in the sense of tensor norms, see [](#sec-cpa-approximation-nuclearity). For the negative half of {prf:ref}`thm-dsp-measurable-dixmier` the formalisation contains {prf:ref}`thm-msr-model`: a countable model of ZFC that satisfies the coded reading principle, and the proof that this principle implies $\neg\Phi$. Not formalised are the interpretation of this implication in the model, the consistency statements of {prf:ref}`thm-dsp-measurable-dixmier`, the identification of the model with an iterated Sacks model, and the first result of {prf:ref}`rem-dsp-further-results`.

The formalisation assumes no published result: it declares no axioms, and all linked declarations are proved from Lean's standard axioms (`propext`, `Classical.choice` and `Quot.sound`) alone. In earlier versions seventy published results entered as axioms. They are now proved in the form in which the formalisation uses them, or are no longer needed, so the statements quoted on this page from other sources are theorems of the formalisation too, sometimes for a special case. Of {prf:ref}`thm-dsp-exactness-inputs`(a) only the groups $\mathrm{SL}(n,\mathbb{Z})$ are treated, and of (d) the commutative case only for unital algebras; of {prf:ref}`thm-dsp-nonnuclearity-inputs`(b) only the implication that is needed; {prf:ref}`thm-dsp-kechris-macdonald` is proved for strongly idealistic relations, as in the published corrections to {cite}`KechrisMacdonald2016`; {prf:ref}`thm-dsp-e0-strict` is only stated, while the comparison of $E_0$ with the shift of $F_2$ on $2^{F_2}$, which is what the paper uses, is proved; and condition (a) of {prf:ref}`thm-dsp-glimm-type-i` is not formalised. The Hilbert–Schmidt class, the trace class with its trace, and trace duality are constructed in the toolkit. {prf:ref}`thm-dsp-nonnuclearity-inputs`(a) is proved in [](#sec-cpa-approximation-nuclearity), but the formal proof of {prf:ref}`prop-dsp-simple-crossed-product` does not need it: nonnuclearity of the crossed product is proved by applying Lance's argument for item (b) to $B$ itself, by means of the map of item (d). These facts were checked with Lean's command `#print axioms`; its output is kept in the folder `modernmath/formal/axioms` of the toolkit.
