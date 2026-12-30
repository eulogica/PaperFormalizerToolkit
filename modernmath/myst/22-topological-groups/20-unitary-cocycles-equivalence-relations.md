---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-uce-unitary-cocycles)=
# Unitary cocycles of countable equivalence relations

Let $E$ be the orbit relation of a measure-preserving action of a countable group on a probability space. A unitary cocycle of $E$ assigns to each pair of equivalent points a unitary operator, and it is multiplicative. It is the analogue for $E$ of a unitary representation of a group. As for groups, there are irreducible cocycles, there is a notion of equivalence, and one can ask how difficult the classification of the irreducible cocycles is. Thomas compared these classification problems with those for the unitary representations of groups (Sections 5 and 6 of {cite}`Thomas2015`). For the orbit relation $E_\infty$ of the shift action of the free group on two generators, the cocycles are as complicated as the representations of free groups. For the relation $E_0$ of eventual equality they are as complicated as the representations of the direct sum of infinitely many copies of $\mathrm{Sym}(3)$. Lupini proved that the second problem is strictly simpler than the first one (Section 11 of {cite}`LupiniDixmierSpectra2026`). This separation motivated a question of Thomas (Question 6.10 of {cite}`Thomas2015`).

This entry contains the proof. The passage from cocycles to representations uses a countable group of functions with values $\pm1$ on the space. The passage from representations to cocycles is elementary for the free groups. For $E_0$ it uses a sequence of elements of a locally finite group along which all averages converge. This gives a direct proof, without Dye's theorem on hyperfinite relations.

This entry contains:

- [](#sec-uce-fields): measurable fields of operators ({prf:ref}`thm-uce-decomposable`);

- [](#sec-uce-cocycles): unitary cocycles and their Borel structure ({prf:ref}`def-uce-cocycle` and {prf:ref}`def-uce-space`);

- [](#sec-uce-upper): from cocycles to representations ({prf:ref}`prop-uce-representation`, {prf:ref}`thm-uce-characterisation`, {prf:ref}`thm-uce-standard` and {prf:ref}`thm-uce-upper`);

- [](#sec-uce-lower): from representations to cocycles, for free actions ({prf:ref}`thm-uce-free`);

- [](#sec-uce-mixing): from representations to cocycles, for eventual equality ({prf:ref}`lem-uce-mixing`, {prf:ref}`thm-uce-product` and {prf:ref}`thm-uce-locally-finite`);

- [](#sec-uce-comparison): the comparison ({prf:ref}`thm-uce-infinity`, {prf:ref}`thm-uce-zero`, {prf:ref}`thm-uce-separation` and {prf:ref}`thm-uce-rigidity`).

Throughout, $(X,\mu)$ is a standard Borel probability space, and $H$ and $K$ are separable Hilbert spaces. A countable group $G$ acts on $X$ by Borel automorphisms that preserve $\mu$, and $E$ is its orbit relation. By a theorem of Feldman and Moore {cite}`FeldmanMoore1977` every Borel equivalence relation with countable classes is the orbit relation of a Borel action of a countable group. The free group with free generators $g_0,g_1,\ldots$ is $F$, and $F_2$ is the free group on $a$ and $b$. The relations $\approx_G$ and $\approx_G^\infty$ on the irreducible unitary representations of $G$ are as in {prf:ref}`def-udf-dual`, and $F_D$ is the equivalence of the pure states of a C*-algebra $D$ with unitarily equivalent GNS representations.

(sec-uce-fields)=
## Measurable fields of operators

:::{prf:definition} Bounded measurable field
:label: def-uce-field

A *bounded measurable field* is a map $T$ from $X$ to the bounded operators from $H$ to $K$ such that $x\mapsto T(x)v$ is Borel for every $v\in H$, and $\|T(x)\|\leq C$ for almost every $x$, for some number $C$. It defines a bounded operator $M_T\colon L^2(X,H)\to L^2(X,K)$ by $(M_Tf)(x)=T(x)f(x)$. For a Borel set $A$ let $1_A$ be the operator of multiplication with the indicator function of $A$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.MeasurableFields.IsBoundedField`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/MeasurableFields/FieldOperator.lean#L32-L34); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.MeasurableFields.fieldOperator`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/MeasurableFields/FieldOperator.lean#L76-L94).
:::

:::{prf:theorem} Decomposable operators
:label: thm-uce-decomposable

Let $\mathcal{C}$ be a family of Borel sets that is closed under intersections of two sets and generates the Borel $\sigma$-algebra of $X$. Let $S\colon L^2(X,H)\to L^2(X,K)$ be a bounded operator with $S1_A=1_AS$ for all $A\in\mathcal{C}$. There is a bounded measurable field $T$ with $S=M_T$. If $T'$ is another such field, then $T(x)=T'(x)$ for almost every $x$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.MeasurableFields.commute_restriction_of_generateFrom`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/MeasurableFields/Generators.lean#L67-L80); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.MeasurableFields.exists_field_of_commute_restriction`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/MeasurableFields/Decomposition.lean#L59-L168); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.MeasurableFields.ae_eq_of_fieldOperator_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/MeasurableFields/FieldOperator.lean#L217-L229).
:::

:::{prf:proof}

Let $f\in L^2(X,H)$ and $g\in L^2(X,K)$. The complex measures $A\mapsto\langle S1_Af,g\rangle$ and $A\mapsto\langle1_ASf,g\rangle$ agree on $\mathcal{C}$ and on $X$, so they agree on all Borel sets. Hence $S$ commutes with $1_A$ for every Borel set $A$.

For $v\in H$ let $Sv$ be the image of the constant function $v$. For every Borel set $A$,

$$
\int_A\|(Sv)(x)\|^2\,d\mu(x)=\|1_ASv\|^2=\|S1_Av\|^2\leq\|S\|^2\|v\|^2\mu(A) .
$$

So $\|(Sv)(x)\|\leq\|S\|\|v\|$ for almost every $x$. Let $H_0$ be the set of the finite linear combinations of the vectors of an orthonormal basis of $H$ with coefficients in $\mathbb{Q}(i)$. It is countable and dense. For almost every $x$ the map $v\mapsto(Sv)(x)$ on $H_0$ is linear over $\mathbb{Q}(i)$ and bounded by $\|S\|$, and it extends to an operator $T(x)$ on $H$. Put $T(x)=0$ for the other $x$. Then $T$ is a bounded measurable field, and $S$ and $M_T$ agree on the functions $1_Av$ with $A$ Borel and $v\in H_0$. These functions span a dense subspace.

If $M_T=M_{T'}$, then $T(x)v=T'(x)v$ for almost every $x$, for each $v$ in the countable dense set $H_0$.
:::

This is the theorem of von Neumann on decomposable operators, for a constant field of Hilbert spaces.

(sec-uce-cocycles)=
## Unitary cocycles

:::{prf:definition} Unitary cocycle
:label: def-uce-cocycle

A *unitary cocycle* of $E$ on $H$ is a map $\sigma$ from $E$ to the unitary group of $H$ such that $(x,y)\mapsto\sigma(x,y)v$ is Borel for every $v\in H$, and

$$
\sigma(x,z)=\sigma(y,z)\sigma(x,y)
$$

for all $x$ in an $E$-invariant Borel set of measure one and all $y$ and $z$ in the class of $x$. Two cocycles are identified if, for almost every $x$, they agree at $(x,y)$ for all $y$ in the class of $x$. Let $\sigma$ and $\tau$ be cocycles on $H$.

- $\sigma$ is *irreducible* if every bounded measurable field $T$ of operators on $H$ with $\sigma(x,y)T(x)=T(y)\sigma(x,y)$, for almost every $x$ and all $y$ in the class of $x$, is almost everywhere equal to a constant scalar.

- $\sigma$ and $\tau$ are *equivalent* if there is a map $v$ from $X$ to the unitary group of $H$ such that $x\mapsto v(x)w$ is Borel for all $w\in H$ and $\tau(x,y)v(x)=v(y)\sigma(x,y)$ for almost every $x$ and all $y$ in the class of $x$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.UnitaryCocycle`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/Basic.lean#L33-L39); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.UnitaryCocycle.AEEqual`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/Basic.lean#L62-L63); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.UnitaryCocycle.IsIrreducible`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/Basic.lean#L68-L71); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.UnitaryCocycle.Equivalent`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/Basic.lean#L75-L77).
:::

Both notions depend only on the classes of the cocycles, and equivalence is an equivalence relation.

:::{prf:definition} The space of cocycles
:label: def-uce-space

Let $\mathcal{C}(E,\mu)$ be the set of the classes of the irreducible unitary cocycles of $E$ on $\ell^2(\mathbb{N})$. Its $\sigma$-algebra is generated by the functions

$$
\sigma\longmapsto\int_A\langle\sigma(x,\varphi(x))v,w\rangle\,d\mu(x),
$$

where $A\subseteq X$ is a Borel set, $v,w\in\ell^2(\mathbb{N})$, and $\varphi\colon X\to X$ is a Borel map with $\varphi(x)\mathrel{E}x$ for all $x$. We write $\sim_{E,\mu}$ for the equivalence of cocycles on $\mathcal{C}(E,\mu)$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.IrreducibleCocycle`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/Basic.lean#L125-L125); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.IrreducibleCocycle.coefficient`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/Basic.lean#L148-L150); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.IrreducibleCocycle.Equivalent`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/Basic.lean#L193-L193).
:::

(sec-uce-upper)=
## From cocycles to representations

:::{prf:definition} Sign system
:label: def-uce-sign

A *sign system* is a group $N$ of functions from $X$ to $\{1,-1\}$ with pointwise multiplication such that the function $(g\cdot n)(x)=n(g^{-1}x)$ belongs to $N$ for all $n\in N$ and $g\in G$, and the sets $\{n=1\}$ with $n\in N$ generate the Borel $\sigma$-algebra and are closed under intersections of two sets.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.SignSystem`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/Representation.lean#L34-L42).
:::

:::{prf:lemma} Existence of sign systems
:label: lem-uce-sign

There is a countable sign system. Every finite subset of a sign system is contained in a finite subgroup.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.exists_signSystem`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/SignSystems.lean#L149-L185); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.SignSystem.exists_finite_subgroup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/SignSystems.lean#L189-L200).
:::

:::{prf:proof}

The Borel $\sigma$-algebra is generated by a countable family of sets. The translates of these sets by the elements of $G$ generate a countable algebra $\mathcal{A}$ of Borel sets that is invariant under $G$. For $A\in\mathcal{A}$ let $n_A$ be $1$ on $A$ and $-1$ on the complement. Then $n_An_B=n_C$, where $C$ is the complement of the symmetric difference of $A$ and $B$. So these functions form a sign system.

A sign system is an Abelian group in which every element has square $1$. A finite subset with $k$ elements generates a subgroup with at most $2^k$ elements.
:::

Let $N$ be a countable sign system. The semidirect product $N\rtimes G$ is the group of the products $ng$ with $gng^{-1}=g\cdot n$. For $n\in N$ let $M_n$ be the multiplication with $n$ on $L^2(X,H)$.

:::{prf:proposition} The representation of a cocycle
:label: prop-uce-representation

Let $\sigma$ and $\tau$ be unitary cocycles of $E$ on $H$. The formula

$$
(\pi_\sigma(ng)f)(x)=n(x)\,\sigma(g^{-1}x,x)f(g^{-1}x)\qquad(n\in N,\ g\in G)
$$

defines a unitary representation $\pi_\sigma$ of $N\rtimes G$ on $L^2(X,H)$.

- (a) The bounded operators $S$ with $S\pi_\sigma(k)=\pi_\tau(k)S$ for all $k$ are the operators $M_T$, where $T$ is a bounded measurable field with $\tau(x,y)T(x)=T(y)\sigma(x,y)$ for almost every $x$ and all $y$ in the class of $x$.

- (b) The cocycle $\sigma$ is irreducible if and only if the representation $\pi_\sigma$ is.

- (c) The cocycles $\sigma$ and $\tau$ are equivalent if and only if $\pi_\sigma$ and $\pi_\tau$ are unitarily equivalent.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.cocycleRep`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/Representation.lean#L231-L247); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.exists_field_of_intertwines`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/Intertwiners.lean#L63-L75); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.fieldOperator_intertwines`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/Intertwiners.lean#L78-L89); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.cocycleRep_irreducible`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/Intertwiners.lean#L92-L117); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.isIrreducible_of_cocycleRep`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/Characterization.lean#L72-L106); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.equivalent_iff_cocycleRep`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/Intertwiners.lean#L213-L246).
:::

:::{prf:proof}

The operators are unitary because $\mu$ is invariant. For $g,h\in G$ the cocycle identity gives

$$
(\pi_\sigma(g)\pi_\sigma(h)f)(x)=\sigma(g^{-1}x,x)\sigma(h^{-1}g^{-1}x,g^{-1}x)f(h^{-1}g^{-1}x)=(\pi_\sigma(gh)f)(x)
$$

for almost every $x$, and $\pi_\sigma(g)M_n=M_{g\cdot n}\pi_\sigma(g)$. So $\pi_\sigma$ is a representation.

(a) Let $S$ be such an operator. It commutes with $M_n$ and hence with $1_{\{n=1\}}=\frac12(1+M_n)$ for all $n\in N$. By {prf:ref}`thm-uce-decomposable` we have $S=M_T$ for a bounded measurable field $T$. The relation for $g\in G$ says that $T(x)\sigma(g^{-1}x,x)=\tau(g^{-1}x,x)T(g^{-1}x)$ for almost every $x$. If we replace $x$ by $gx$ and use that $G$ is countable, we obtain the stated relation. The converse is the same computation.

(b) Let $\pi_\sigma$ be irreducible, and let $T$ be a bounded measurable field as in the definition of irreducibility. Then $M_T$ commutes with $\pi_\sigma$, so it is a scalar by Schur's lemma, and $T$ is almost everywhere equal to this scalar. Conversely, let $\sigma$ be irreducible. The orthogonal projection onto a closed invariant subspace has the form $M_T$, and $T$ is a constant scalar. So the projection is $0$ or $1$.

(c) A Borel map $v$ as in the definition of equivalence defines a unitary operator $M_v$, which intertwines the representations by (a). Conversely, let $S=M_T$ be a unitary intertwiner. The fields $T(x)^*T(x)$ and $T(x)T(x)^*$ define the operator $1$, so $T(x)$ is unitary for almost every $x$. We change $T$ to $1$ at the other $x$ and obtain an equivalence.
:::

:::{prf:theorem} The representations that come from cocycles
:label: thm-uce-characterisation

A unitary representation $\pi$ of $N\rtimes G$ on $L^2(X,H)$ is of the form $\pi_\sigma$ for a unitary cocycle $\sigma$ of $E$ if and only if

- (i) $\pi(n)=M_n$ for all $n\in N$, and

- (ii) for all $g,h\in G$ and all constant functions $v\in H$ the functions $\pi(g)v$ and $\pi(h)v$ agree almost everywhere on $\{x: g^{-1}x=h^{-1}x\}$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.isCocycleRep_cocycleRep`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/Characterization.lean#L50-L69); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.exists_cocycle_of_isCocycleRep`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/Characterization.lean#L111-L273).
:::

:::{prf:proof}

The representation $\pi_\sigma$ satisfies both conditions, since $(\pi_\sigma(g)v)(x)=\sigma(g^{-1}x,x)v$. Let $\pi$ satisfy them. Let $(V_gf)(x)=f(g^{-1}x)$. Then $V_gM_n=M_{g\cdot n}V_g$, and $\pi(g)M_n=M_{g\cdot n}\pi(g)$ by (i). So $\pi(g)V_g^{-1}$ commutes with $M_n$ for all $n\in N$. By {prf:ref}`thm-uce-decomposable` there is a bounded measurable field $A_g$ with $\pi(g)=M_{A_g}V_g$. As in the proof of {prf:ref}`prop-uce-representation`(c) we may assume that all $A_g(x)$ are unitary. Condition (ii) says that $A_g(x)=A_h(x)$ for almost every $x$ with $g^{-1}x=h^{-1}x$. Since $\pi$ is multiplicative, $A_{gh}(x)=A_g(x)A_h(g^{-1}x)$ for almost every $x$.

There is an invariant Borel set $X_0$ of measure one on which these relations hold for all $g$ and $h$. Fix an enumeration of $G$, and for $(x,y)\in E$ put $\sigma(x,y)=A_g(y)$, where $g$ is the first element with $g^{-1}y=x$. For $y\in X_0$ this holds for every $g$ with $g^{-1}y=x$. If $x\in X_0$, $x=h^{-1}y$ and $y=g^{-1}z$, then $\sigma(x,z)=A_{gh}(z)=A_g(z)A_h(y)=\sigma(y,z)\sigma(x,y)$. So $\sigma$ is a unitary cocycle, and $\pi_\sigma=\pi$.
:::

:::{prf:theorem} The space of cocycles is standard
:label: thm-uce-standard

The space $\mathcal{C}(E,\mu)$ is a standard Borel space. If $N$ is a countable sign system and $L^2(X,\ell^2(\mathbb{N}))$ is identified with $\ell^2(\mathbb{N})$ by a unitary operator, then $\sigma\mapsto\pi_\sigma$ is a Borel isomorphism from $\mathcal{C}(E,\mu)$ onto a Borel subset of $\operatorname{Irr}_\infty(N\rtimes G)$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.standardBorelSpace_irreducibleCocycle`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CocycleReductions.lean#L312-L319); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.injective_cocycleCode`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CocycleReductions.lean#L119-L137); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.comap_cocycleCode`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CocycleReductions.lean#L271-L301); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.measurableSet_range_cocycleCode`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CocycleReductions.lean#L221-L267).
:::

:::{prf:proof}

The space $\operatorname{Irr}_\infty(N\rtimes G)$ is standard by {prf:ref}`prop-udf-group-algebra`. The map is well defined by {prf:ref}`prop-uce-representation`(b). It is injective because $(\pi_\sigma(g)v)(x)=\sigma(g^{-1}x,x)v$ for constant functions $v$ and $G$ is countable.

*The map is Borel.* The functions $1_Av$, with $A$ Borel and $v\in\ell^2(\mathbb{N})$, span a dense subspace, so it suffices to consider

$$
\langle\pi_\sigma(ng)1_Av,1_Bw\rangle=\int_{A\cap g^{-1}B}n(gx)\langle\sigma(x,gx)v,w\rangle\,d\mu(x).
$$

This is the difference of two of the functions that generate the $\sigma$-algebra of $\mathcal{C}(E,\mu)$, with $\varphi(x)=gx$.

*The inverse map is Borel on the image.* Let $\varphi$ be a Borel map with $\varphi(x)\mathrel{E}x$ for all $x$. There is a partition of $X$ into countably many Borel sets $A_g$, $g\in G$, with $\varphi(x)=gx$ for $x\in A_g$. Hence

$$
\int_A\langle\sigma(x,\varphi(x))v,w\rangle\,d\mu(x)=\sum_{g\in G}\langle\pi_\sigma(g)1_{A\cap A_g}v,w\rangle,
$$

where $w$ also denotes the constant function.

*The image is Borel.* By {prf:ref}`thm-uce-characterisation` and {prf:ref}`prop-uce-representation`(b) it is the set of the irreducible representations that satisfy (i) and (ii). These are countably many Borel conditions, because it suffices to test (i) on a countable dense set of vectors, and (ii) on a countable dense set of vectors $v$.
:::

:::{prf:lemma} Amenable groups
:label: lem-uce-amenable

Let $N$ and $G$ be amenable groups, and let $G$ act on $N$ by automorphisms. Then $N\rtimes G$ is amenable.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.DiscreteGroupAmenable.semidirectProduct`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/AmenableSemidirectProduct.lean#L54-L88).
:::

:::{prf:proof}

Let $m_N$ and $m_G$ be left invariant means. For a bounded function $f$ on $N\rtimes G$ let $\varphi_f(k)=m_N(n\mapsto f(kn))$. Since $m_N$ is left invariant, $\varphi_f(kn)=\varphi_f(k)$ for $n\in N$. So $\varphi_f$ is a function on the quotient $G$, and $m(f)=m_G(\varphi_f)$ defines a mean. If $f'(k)=f(l^{-1}k)$, then $\varphi_{f'}(k)=\varphi_f(l^{-1}k)$. Hence $m$ is left invariant.
:::

:::{prf:theorem} The upper bound
:label: thm-uce-upper

There is a countable group $K$ with ${\sim_{E,\mu}}\leq_B{\approx_K^\infty}$, and $K$ is amenable if $G$ is amenable. Consequently

- (a) ${\sim_{E,\mu}}\leq_B{\approx_F}$, and

- (b) if $G$ is amenable, then ${\sim_{E,\mu}}\leq_BF_{M_{2^\infty}}$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.unitaryCocycle_exists_reduction`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CocycleReductions.lean#L325-L333); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.unitaryCocycle_borelReduces_unitaryDual_free`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CocycleSeparation.lean#L165-L170); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.unitaryCocycle_borelReduces_car`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CocycleSeparation.lean#L61-L68).
:::

:::{prf:proof}

Let $N$ be a countable sign system, and let $K=N\rtimes G$. By {prf:ref}`thm-uce-standard` and {prf:ref}`prop-uce-representation`(c) the map $\sigma\mapsto\pi_\sigma$ is a Borel reduction. The group $N$ is amenable by {prf:ref}`lem-uce-sign` and {prf:ref}`lem-udf-locally-finite`. So $K$ is amenable if $G$ is, by {prf:ref}`lem-uce-amenable`. Part (a) follows from {prf:ref}`prop-udf-pullback`. For (b), the algebra $C^*(K)$ is nuclear by {prf:ref}`cor-cpa-examples`, so $F_{C^*(K)}\leq_BF_{M_{2^\infty}}$ by {prf:ref}`thm-cpa-spectra`(a), and ${\approx_K}\leq_BF_{C^*(K)}$ by {prf:ref}`prop-udf-group-algebra` and {prf:ref}`prop-dsp-gns-presentation`.
:::

(sec-uce-lower)=
## Free actions

We suppose in this subsection that $\{g\in G: gx=x\}=\{1\}$ for almost every $x$.

:::{prf:definition} Cocycles and rigid pairs
:label: def-uce-free-cocycle

Let $\pi$ and $\pi'$ be unitary representations of $G$ on $H$ and $K$. The cocycle $\sigma_\pi$ is given by $\sigma_\pi(x,gx)=\pi(g)$ for almost every $x$ and all $g\in G$. The pair $(\pi,\pi')$ is *rigid* if every bounded measurable field $T$ of operators from $H$ to $K$ with

$$
\pi'(g)T(x)=T(gx)\pi(g)\qquad\text{for all }g\in G\text{ and almost every }x
$$

is almost everywhere equal to a constant operator.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.repCocycle`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/FromRepresentation.lean#L102-L126); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.IsRigidPair`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/FromRepresentation.lean#L135-L139).
:::

:::{prf:lemma} Rigid pairs
:label: lem-uce-rigid

Let $\pi$ and $\pi'$ be unitary representations of $G$ on $H$.

- (a) If $\pi$ is irreducible and $(\pi,\pi)$ is rigid, then $\sigma_\pi$ is irreducible.

- (b) If $(\pi,\pi')$ is rigid, then $\sigma_\pi$ and $\sigma_{\pi'}$ are equivalent if and only if $\pi$ and $\pi'$ are unitarily equivalent.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.repCocycle_isIrreducible`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/FromRepresentation.lean#L177-L201); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.repCocycle_equivalent_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/FromRepresentation.lean#L205-L228).
:::

:::{prf:proof}

A field $T$ that intertwines the cocycles satisfies the equation in {prf:ref}`def-uce-free-cocycle`. By rigidity it is a constant operator, and this operator intertwines $\pi$ and $\pi'$. For (a) it is a scalar by Schur's lemma. For (b) it is unitary if the operators $T(x)$ are. Conversely, a unitary operator that intertwines $\pi$ and $\pi'$ gives an equivalence that is constant on $X$.
:::

:::{prf:theorem} Free actions, after Thomas, Theorem 5.8 of {cite}`Thomas2015`
:label: thm-uce-free

Let $q\colon G\to F_2$ be a surjective homomorphism, and suppose that there is an element $\beta\in G$ with $q(\beta)=b$ that acts ergodically on $X$. Then ${\approx_F}\leq_B{\sim_{E,\mu}}$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.unitaryDual_free_borelReduces_unitaryCocycle`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CocycleReductions.lean#L364-L426); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.isRigidPair_inducedRep`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/FromRepresentation.lean#L295-L309).
:::

:::{prf:proof}

For a representation $\rho$ of $F$ on $H_d$ let $\Phi(\rho)$ be the representation of $F_2$ on $\ell^2(\mathbb{Z},H_d)$ of {prf:ref}`def-udf-induced`. The generator $a$ acts by the shift $S$, and $b$ acts by the diagonal operator $D_\rho$, whose entries at negative places are $1$. We claim that $(\Phi(\rho)\circ q,\Phi(\rho')\circ q)$ is rigid for all $\rho$ and $\rho'$.

Let $T$ be a field as in {prf:ref}`def-uce-free-cocycle`, with matrix entries $T_{m,n}(x)$, and let $q(\alpha)=a$. The equation for $\alpha$ gives $T_{m+1,n+1}(\alpha x)=T_{m,n}(x)$. The equation for $\beta$ gives $T_{m,n}(\beta x)=T_{m,n}(x)$ for $m,n<0$. Since $\beta$ acts ergodically, the entries $T_{m,n}$ with $m,n<0$ are constant almost everywhere. If $T_{m-1,n-1}$ is constant almost everywhere, then so is $x\mapsto T_{m,n}(\alpha x)$, and hence $T_{m,n}$, because $\alpha$ preserves $\mu$. By induction all entries are constant almost everywhere. This proves the claim.

Let $\rho$ be irreducible. By {prf:ref}`prop-udf-induction` the representation $\Phi(\rho)$ is irreducible, and $\Phi(\rho)$ and $\Phi(\rho')$ are equivalent if and only if $\rho$ and $\rho'$ are. We identify $\ell^2(\mathbb{Z},H_d)$ with $\ell^2(\mathbb{N})$. By {prf:ref}`lem-uce-rigid` the map $\rho\mapsto\sigma_{\Phi(\rho)\circ q}$ is a reduction of $\approx_F$ to $\sim_{E,\mu}$. It is Borel: if $\varphi$ is a Borel map with $\varphi(x)\mathrel{E}x$, and $A_g$ is the set of all $x$ with $\varphi(x)=gx$, then

$$
\int_A\langle\sigma_\pi(x,\varphi(x))v,w\rangle\,d\mu(x)=\sum_{g\in G}\mu(A\cap A_g)\langle\pi(g)v,w\rangle,
$$

and for $\pi=\Phi(\rho)\circ q$ the right-hand side is a Borel function of $\rho$.
:::

:::{prf:lemma} The shift
:label: lem-uce-shift

Let $\Gamma$ be a countable group without elements of finite order other than $1$. Let $\Gamma$ act on $\{0,1\}^\Gamma$ by $(g\cdot p)(h)=p(g^{-1}h)$, and let $\nu$ be the product of the measures that give both points mass $\frac12$. The action preserves $\nu$, almost every point has trivial stabiliser, and every $g\neq1$ acts ergodically.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.smulInvariantMeasure_shift`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/Shift.lean#L39-L44); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.ae_shift_free_fairCoin`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/Shift.lean#L100-L109); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.ergodic_shift`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/Shift.lean#L56-L60).
:::

:::{prf:proof}

The action permutes the coordinates, so it preserves $\nu$. Let $g\neq1$. If $g\cdot p=p$, then $p$ is constant on the infinite set $\{g^n:n\in\mathbb{Z}\}$. The set of such $p$ has measure zero.

Let $B$ be a Borel set with $g\cdot B=B$. Let $\varepsilon>0$, and let $C$ be a set that depends on the coordinates in a finite set $J\subseteq\Gamma$ only, with $\nu(B\mathbin{\triangle}C)<\varepsilon$. For large $n$ the sets $J$ and $g^nJ$ are disjoint, so $C$ and $g^n\cdot C$ are independent and $\nu(C\cap g^n\cdot C)=\nu(C)^2$. Moreover $\nu(B\mathbin{\triangle}(C\cap g^n\cdot C))<2\varepsilon$. Hence $|\nu(B)-\nu(B)^2|<4\varepsilon$ for every $\varepsilon$, and $\nu(B)\in\{0,1\}$.
:::

(sec-uce-mixing)=
## Eventual equality

:::{prf:definition} Mixing sequence
:label: def-uce-mixing

Let $\Lambda$ be a countable group. A *mixing sequence* consists of elements $h_0,h_1,\ldots$ of $\Lambda$ and numbers $n_0<n_1<\cdots$ with the following property. If $\Lambda$ acts by linear isometries on a Banach space $Z$ and $B_0,B_1,\ldots$ is a bounded sequence in $Z$ with

$$
B_k=\tfrac12\bigl(B_{k+1}+h_kB_{k+1}\bigr)\qquad(k\in\mathbb{N}),
$$

then the sequence $(B_{n_j})_j$ converges to a vector that is fixed by $\Lambda$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.IsMixingSequence`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/Mixing.lean#L259-L263).
:::

:::{prf:lemma} Existence of mixing sequences
:label: lem-uce-mixing

Let $\Lambda$ be a countable group in which every finite subset is contained in a finite subgroup. Then $\Lambda$ has a mixing sequence.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.exists_mixing_sequence`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/Mixing.lean#L267-L348).
:::

:::{prf:proof}

Let $M$ be a finite subgroup with $m$ elements $k_1,\ldots,k_m$. In the group algebra let $L=\prod_{i=1}^m\frac12(1+k_i)$ and $P=\frac1m\sum_{i=1}^mk_i$. Let $\Lambda$ act by linear isometries on $Z$, and let $B\in Z$ with $PB=0$. If we expand the product $L$, then the terms with at most one factor $k_i$ give $2^{-m}(B+\sum_ik_iB)=2^{-m}B$. There are $2^m-m-1$ other terms. So $\|LB\|\leq r\|B\|$ with $r=1-2^{-m}m<1$. Since $LP=PL=P$, it follows that $\|L^sB-PB\|=\|L^s(B-PB)\|\leq2r^s\|B\|$ for all $B\in Z$ and $s\in\mathbb{N}$.

Let $M_0\subseteq M_1\subseteq\cdots$ be finite subgroups with union $\Lambda$. For each $j$ choose $s$ as above for $M_j$ with $2r^s\leq2^{-j}$. Let the sequence $(h_k)$ consist of the elements of $M_0$, listed $s$ times, then the elements of $M_1$, listed $s$ times with the number $s$ for $M_1$, and so on, and let $n_j$ be the place where the list for $M_j$ begins.

Let $(B_k)$ be as in {prf:ref}`def-uce-mixing`, with $\|B_k\|\leq C$ for all $k$. Then $B_{n_j}$ is the image of $B_{n_{j+1}}$ under the element $L^s$ for $M_j$. So the distance of $B_{n_j}$ to the vector $P_jB_{n_{j+1}}$ is at most $2^{-j}C$, where $P_j$ is the mean over $M_j$. This vector is fixed by $M_j$. In the same way $B_{n_{j+1}}$ has distance at most $2^{-j-1}C$ to a vector fixed by $M_{j+1}\supseteq M_j$. So $\|B_{n_{j+1}}-P_jB_{n_{j+1}}\|\leq2^{-j}C$, and $\|B_{n_{j+1}}-B_{n_j}\|\leq2^{1-j}C$. Hence $(B_{n_j})_j$ converges. Its limit is the limit of the vectors $P_jB_{n_{j+1}}$, and it is fixed by every $M_j$.
:::

Let $\mu_0$ be the product measure on $2^{\mathbb{N}}$ that gives both points of each factor mass $\frac12$. The relation $E_0$ of eventual equality is the orbit relation of the group of the flips of finitely many coordinates, which preserves $\mu_0$. Every finite set of such flips is contained in a finite subgroup.

:::{prf:definition} Product cocycle
:label: def-uce-product

Let $h_0,h_1,\ldots$ be elements of a countable group $\Lambda$. For $x\in2^{\mathbb{N}}$ let $\psi_k(x)=h_0^{x(0)}h_1^{x(1)}\cdots h_{k-1}^{x(k-1)}$. If $x(i)=y(i)$ for all $i\geq k$, let

$$
c(x,y)=\psi_k(y)\psi_k(x)^{-1}.
$$

This does not depend on $k$, and $c(x,z)=c(y,z)c(x,y)$ for $x\mathrel{E_0}y\mathrel{E_0}z$. For a unitary representation $\pi$ of $\Lambda$, the map $\pi\circ c$ is a unitary cocycle of $E_0$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.productCocycle`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/ProductCocycle.lean#L57-L59); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.repProductCocycle`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/ProductCocycle.lean#L384-L395); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.productCocycle_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/ProductCocycle.lean#L61-L65); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.productCocycle_mul`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/ProductCocycle.lean#L67-L76).
:::

:::{prf:theorem} Rigidity of product cocycles
:label: thm-uce-product

Let $h_0,h_1,\ldots$ and $n_0<n_1<\cdots$ be a mixing sequence in $\Lambda$, and let $c$ be the product cocycle. Let $\pi$ and $\pi'$ be unitary representations of $\Lambda$ on $H$ and $K$. Let $T$ be a bounded measurable field on $(2^{\mathbb{N}},\mu_0)$ of operators from $H$ to $K$ with

$$
\pi'(c(x,y))T(x)=T(y)\pi(c(x,y))
$$

for almost every $x$ and all $y\mathrel{E_0}x$. There is an operator $A$ with $T(x)=A$ for almost every $x$, and $A\pi(h)=\pi'(h)A$ for all $h\in\Lambda$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.UnitaryCocycles.exists_const_of_productCocycle`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles/ProductCocycle.lean#L225-L372).
:::

:::{prf:proof}

Let $\alpha(h)B=\pi'(h)B\pi(h)^{-1}$ for $h\in\Lambda$. This is an action by linear isometries on the Banach space of bounded operators from $H$ to $K$. Put $S_k(x)=\alpha(\psi_k(x))^{-1}T(x)$, and let $B_k$ be the operator $B_kv=\int S_k(x)v\,d\mu_0(x)$. The norms of all $B_k$ are bounded by the essential supremum of $\|T(x)\|$.

If $y$ arises from $x$ by a change of the coordinate $i<k$, then $T(y)=\alpha(c(x,y))T(x)$ and $c(x,y)=\psi_k(y)\psi_k(x)^{-1}$. So $S_k(y)=S_k(x)$ for almost every $x$. Therefore the integrals of $S_{k+1}(x)v$ over the sets $\{x(k)=0\}$ and $\{x(k)=1\}$ are equal, and both are $\frac12B_{k+1}v$. On the first set $S_k=S_{k+1}$, and on the second set $S_k=\alpha(h_k)S_{k+1}$. It follows that

$$
B_k=\tfrac12\bigl(B_{k+1}+\alpha(h_k)B_{k+1}\bigr).
$$

Since the sequence is mixing, $(B_{n_j})_j$ converges in norm to an operator $A$ with $\alpha(h)A=A$ for all $h\in\Lambda$.

For $s\in\{0,1\}^k$ let $C_s$ be the set of all $x$ that begin with $s$. On $C_s$ the function $\psi_k$ is constant, with a value $h_s$, and the integrals of $S_k(x)v$ over the $2^k$ sets of this form are equal. So

$$
\int_{C_s}T(x)v\,d\mu_0(x)=2^{-k}\bigl(\alpha(h_s)B_k\bigr)v,
$$

and the norm of $\int_{C_s}T(x)v\,d\mu_0(x)-2^{-k}Av$ is at most $2^{-k}\|B_k-A\|\|v\|$. For $l\geq k$ the set $C_s$ is the disjoint union of $2^{l-k}$ sets $C_t$ with $t\in\{0,1\}^l$. We add the estimates for these sets and find that the norm is also at most $2^{-k}\|B_l-A\|\|v\|$. For $l=n_j$ and $j\to\infty$ this gives $\int_{C_s}T(x)v\,d\mu_0(x)=\mu_0(C_s)Av$. The sets $C_s$ generate the Borel $\sigma$-algebra and any two of them are disjoint or comparable. Hence $T(x)v=Av$ for almost every $x$. We apply this to the vectors $v$ of a countable dense set.
:::

:::{prf:theorem} Locally finite groups
:label: thm-uce-locally-finite

Let $\Lambda$ be a countable group in which every finite subset is contained in a finite subgroup. Then ${\approx_\Lambda^\infty}\leq_B{\sim_{E_0,\mu_0}}$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.unitaryDual_infinite_borelReduces_unitaryCocycle`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CocycleReductions.lean#L432-L494).
:::

:::{prf:proof}

Let $c$ be the product cocycle of a mixing sequence, which exists by {prf:ref}`lem-uce-mixing`. Let $\rho$ and $\rho'$ be irreducible representations of $\Lambda$ on $\ell^2(\mathbb{N})$. By {prf:ref}`thm-uce-product` and Schur's lemma the cocycle $\rho\circ c$ is irreducible. If $\rho\circ c$ and $\rho'\circ c$ are equivalent, then the equivalence is almost everywhere equal to a unitary operator that intertwines $\rho$ and $\rho'$. The converse is clear. So $\rho\mapsto\rho\circ c$ is a reduction. It is Borel, because

$$
\int_A\langle\rho(c(x,\varphi(x)))v,w\rangle\,d\mu_0(x)=\sum_{h\in\Lambda}\mu_0(\{x\in A:c(x,\varphi(x))=h\})\langle\rho(h)v,w\rangle
$$

for every Borel map $\varphi$ with $\varphi(x)\mathrel{E_0}x$.
:::

For all countable amenable groups, Sutherland constructed cocycles with the same intertwining operators as the given representations {cite}`Sutherland1983`. The locally finite case is all that is needed below.

(sec-uce-comparison)=
## The comparison

Let $\nu$ be the product measure on $2^{F_2}$ of {prf:ref}`lem-uce-shift`, and let $E_\infty$ be the orbit relation of the shift action of $F_2$ on $2^{F_2}$. We write

$$
\mathcal{C}_0={\sim_{E_0,\mu_0}}\qquad\text{and}\qquad\mathcal{C}_\infty={\sim_{E_\infty,\nu}} .
$$

:::{prf:theorem} Cocycles of $E_\infty$, after Thomas, Theorem 5.8 of {cite}`Thomas2015`
:label: thm-uce-infinity

The relations $\mathcal{C}_\infty$ and $\approx_F$ are Borel reducible to each other. For every separable C*-algebra $D$ one has $F_D\leq_B\mathcal{C}_\infty$, and for every measure-preserving Borel action of a countable group on a standard Borel probability space $(X,\mu)$ with orbit relation $E$ one has ${\sim_{E,\mu}}\leq_B\mathcal{C}_\infty$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.cocycleRelationEInfinity_borelBireducible_free`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CocycleSeparation.lean#L186-L193); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.pureState_borelReduces_cocycleRelationEInfinity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CocycleSeparation.lean#L145-L154); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.unitaryCocycle_borelReduces_cocycleRelationEInfinity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CocycleSeparation.lean#L175-L179).
:::

:::{prf:proof}

By {prf:ref}`thm-uce-upper`(a) every relation $\sim_{E,\mu}$ is Borel reducible to $\approx_F$. By {prf:ref}`lem-uce-shift` the hypotheses of {prf:ref}`thm-uce-free` hold for $G=F_2$, $\beta=b$ and the shift. So ${\approx_F}\leq_B\mathcal{C}_\infty$. The statement on C*-algebras follows, since $F_D\leq_BF_{C^*(F)}\leq_B{\approx_F}$ by {prf:ref}`thm-usp-free` and {prf:ref}`prop-dsp-gns-presentation` and {prf:ref}`prop-udf-group-algebra`.
:::

:::{prf:theorem} Cocycles of $E_0$, after Thomas, Theorem 6.1 of {cite}`Thomas2015`
:label: thm-uce-zero

Let $G_0=\bigoplus_{n\in\mathbb{N}}\mathrm{Sym}(3)$.

- (a) The relations $\mathcal{C}_0$, $F_{M_{2^\infty}}$ and $\approx_{G_0}^\infty$ are Borel reducible to each other.

- (b) If $D$ is a separable nuclear C*-algebra, then $F_D\leq_B\mathcal{C}_0$. If $D$ is not of type I, then also $\mathcal{C}_0\leq_BF_D$.

- (c) If a countable amenable group acts on a standard Borel probability space $(X,\mu)$ by measure-preserving Borel automorphisms with orbit relation $E$, then ${\sim_{E,\mu}}\leq_B\mathcal{C}_0$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.cocycleRelationEZero_borelBireducible_car`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CocycleSeparation.lean#L102-L110); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.cocycleRelationEZero_borelBireducible_directSumSymThree`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CocycleSeparation.lean#L266-L271); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nuclear_borelReduces_cocycleRelationEZero`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CocycleSeparation.lean#L236-L240); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.cocycleRelationEZero_borelBireducible_nuclear`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CocycleSeparation.lean#L245-L251); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.unitaryCocycle_amenable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CocycleSeparation.lean#L217-L227).
:::

:::{prf:proof}

The group of the flips of finitely many coordinates is amenable by {prf:ref}`lem-udf-locally-finite`. So $\mathcal{C}_0\leq_BF_{M_{2^\infty}}$ by {prf:ref}`thm-uce-upper`(b). By {prf:ref}`cor-ncc-direct-sum` the relations $F_{M_{2^\infty}}$ and $\approx_{G_0}^\infty$ are Borel reducible to each other, and ${\approx_{G_0}^\infty}\leq_B\mathcal{C}_0$ by {prf:ref}`thm-uce-locally-finite`. This proves (a). Part (b) follows from (a) and {prf:ref}`thm-cpa-spectra`(a), and part (c) follows from (a) and {prf:ref}`thm-uce-upper`(b).
:::

:::{prf:theorem} Separation, Lupini, Section 11 of {cite}`LupiniDixmierSpectra2026`
:label: thm-uce-separation

We have $\mathcal{C}_0<_B\mathcal{C}_\infty$. More generally, ${\sim_{E,\mu}}<_B\mathcal{C}_\infty$ for the orbit relation $E$ of every measure-preserving Borel action of a countable amenable group on a standard Borel probability space $(X,\mu)$, and $F_D<_B\mathcal{C}_\infty$ for every separable nuclear C*-algebra $D$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.cocycleRelation_strictBorelReduces`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CocycleSeparation.lean#L206-L211); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.unitaryCocycle_amenable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CocycleSeparation.lean#L217-L227); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nuclear_strictBorelReduces_cocycleRelationEInfinity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CocycleSeparation.lean#L255-L259).
:::

:::{prf:proof}

The reductions exist by {prf:ref}`thm-uce-infinity`. By {prf:ref}`thm-uce-zero` it suffices to show that $\mathcal{C}_\infty$ is not Borel reducible to $F_{M_{2^\infty}}$. Otherwise ${\approx_F}\leq_B\mathcal{C}_\infty\leq_BF_{M_{2^\infty}}$, contrary to {prf:ref}`thm-cpa-spectra`(e).
:::

:::{prf:theorem} Rigidity, Lupini, Section 11 of {cite}`LupiniDixmierSpectra2026`
:label: thm-uce-rigidity

Let $R$ be the orbit relation of an ergodic action of a countable group with property (T) by measure-preserving Borel automorphisms of a standard Borel probability space $(Y,\lambda)$ without atoms. Then $\lambda$ collapses $R$ to $\mathcal{C}_0$, and $R$ is not Borel reducible to $\mathcal{C}_0$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.cocycleRelationEZero_collapsingMeasure`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CocycleSeparation.lean#L283-L288); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.not_borelReduces_cocycleRelationEZero`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CocycleSeparation.lean#L293-L299).
:::

:::{prf:proof}

By {prf:ref}`thm-ncc-collapse` the measure $\lambda$ collapses $R$ to $F_{M_{2^\infty}}$. By {prf:ref}`thm-uce-zero`(a) there is a Borel reduction of $\mathcal{C}_0$ to $F_{M_{2^\infty}}$. So the image under this reduction of a Borel homomorphism from $R$ to $\mathcal{C}_0$ is almost everywhere in one class, and the homomorphism itself is. If it were a reduction, one class of $R$ would have measure one. This is impossible, because the classes are countable and $\lambda$ has no atoms.
:::

These theorems concern invariant measures. The analogous question for ergodic quasi-invariant measures is not decided in {cite}`LupiniDixmierSpectra2026`.

% formalisation-note
Every theorem of this entry is proved in Lean in the PaperFormalizer toolkit ([commit `9b008cc`](https://github.com/eulogica/PaperFormalizerToolkit/tree/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/UnitaryCocycles), Lean 4.33.0 with Mathlib), in the files of the folders `Toolkit/Staging/MeasurableFields` and `Toolkit/Staging/UnitaryCocycles`, and in `AmenableSemidirectProduct`, `CocycleReductions` and `CocycleSeparation` of `Papers/DixmierSpectra260926319v2/Certificate`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In Lean a sign system is a group with a homomorphism to the functions from $X$ to $\{1,-1\}$, which need not be injective, and an action of $G$ on it.
