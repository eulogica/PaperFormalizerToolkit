---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-rdp-reading-principle)=
# A reading principle for functions on the Cantor space

Let $d$ be an arbitrary function from the Cantor space $C=2^{\mathbb{N}}$ to itself. In general there is no reason why the values of $d$ should be related to continuous functions. In the iterated Sacks model, however, the values of $d$ at sufficiently generic points can be read continuously from a countable power of $C$. This entry states this property of the model as a combinatorial principle, without forcing, and derives consequences of it in ZFC. That the principle is consistent with ZFC is the topic of [](#sec-srm-model).

The principle belongs to a family of statements that isolate the combinatorial core of the iterated Sacks model. The best known one is the Covering Property Axiom of Ciesielski and Pawlikowski {cite}`CiesielskiPawlikowski2004`. The version of this entry is adapted to isomorphisms of quotient spaces, which are determined by an arbitrary function on equivalence classes. Its use for such isomorphisms is due to Lupini (Section 15 of {cite}`LupiniDixmierSpectra2026`), who works in the Sacks model itself.

This entry contains:

- [](#sec-rdp-borel): perfect subsets of analytic sets and parametrisations of the Borel sets ({prf:ref}`thm-rdp-perfect` and {prf:ref}`thm-rdp-universal`);

- [](#sec-rdp-principle): the reading principle ({prf:ref}`def-rdp-principle` and {prf:ref}`thm-rdp-polish`);

- [](#sec-rdp-cover): coverings by few compact transversals ({prf:ref}`thm-rdp-cover` and {prf:ref}`cor-rdp-not-ch`);

- [](#sec-rdp-quotients): isomorphisms of quotient spaces ({prf:ref}`thm-rdp-fork` and {prf:ref}`thm-rdp-sections`).

We use the notation of [](#sec-pkm-projection-keeping). In particular, $p_\bot\colon C\to C$ is the map that is induced by a projection-keeping map $p$ at the least element $\bot$ of the set of coordinates, see {prf:ref}`lem-pkm-root`. Let $\mathfrak{c}$ be the cardinality of the continuum.

(sec-rdp-borel)=
## Perfect sets and universal Borel sets

:::{prf:theorem} Perfect set theorem, Theorem 29.1 of {cite}`Kechris1995`
:label: thm-rdp-perfect

Let $X$ be a Hausdorff space and $N\subseteq X$ an uncountable analytic set. There is a continuous injective map $g\colon C\to X$ with $g(C)\subseteq N$. More precisely, if $W$ is a Polish space and $f\colon W\to X$ is continuous with uncountable range, then there is a continuous map $g\colon C\to W$ such that $f\circ g$ is injective.

Related declaration in the PaperFormalizer toolkit: [`Toolkit.Foundations.Topology.exists_split_of_not_countable_image`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/AnalyticPerfectSet.lean#L30-L76); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.exists_cantor_injective_comp`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/AnalyticPerfectSet.lean#L80-L146); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.exists_cantor_injection_of_analyticSet`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/AnalyticPerfectSet.lean#L150-L158).
:::

:::{prf:proof}

The first statement follows from the second one for $W=\mathbb{N}^{\mathbb{N}}$. Fix a complete metric on $W$. Let $M\subseteq W$ be a closed set such that $f(M)$ is uncountable, and let $\varepsilon>0$. We claim that there are closed sets $M_0,M_1\subseteq M$ of diameter at most $\varepsilon$ such that $f(M_0)$ and $f(M_1)$ are uncountable and disjoint. Let $M'$ be the set of all $x\in M$ such that $f(M\cap O)$ is uncountable for every open $O$ with $x\in O$. As $W$ has a countable basis, $f(M\setminus M')$ is countable. So $f(M')$ has two different points $f(x_0)$ and $f(x_1)$ with $x_0,x_1\in M'$. They have disjoint neighbourhoods, and we take for $M_i$ the intersection of $M$ with a small closed ball around $x_i$.

Starting with $W$ we obtain closed sets $M_\sigma$ for all finite sequences $\sigma$ of bits, with $M_{\sigma0},M_{\sigma1}\subseteq M_\sigma$, diameters that tend to $0$ along every branch, and $f(M_{\sigma0})\cap f(M_{\sigma1})=\emptyset$. Let $g(x)$ be the only point of $\bigcap_nM_{x|n}$. Then $g$ is continuous, and $f\circ g$ is injective.
:::

:::{prf:theorem} Universal sets for the Borel sets
:label: thm-rdp-universal

Let $Y$ be a countably generated measurable space. There are measurable sets $V_\alpha\subseteq C\times Y$ for $\alpha<\omega_1$ such that every measurable subset of $Y$ is of the form $(V_\alpha)_c=\{y:(c,y)\in V_\alpha\}$ for some $\alpha<\omega_1$ and $c\in C$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.Parametrized`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/UniversalBorelSets.lean#L32-L33); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.exists_parametrization_of_measurableSet`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/UniversalBorelSets.lean#L154-L173).
:::

:::{prf:proof}

Call a family of subsets of $Y$ *parametrised* if its members are sections $V_c$ of one measurable set $V\subseteq C\times Y$. Here $C$ can be replaced by any standard Borel space, because this space has a Borel injection into $C$ with Borel range. So countable unions of parametrised families are parametrised, by the parameter space $\mathbb{N}\times C$. The complements of the members of a parametrised family are parametrised, and so are the unions of sequences of members, by the parameter space $C^{\mathbb{N}}$. Every countable family of measurable sets is parametrised.

Let $\mathcal{S}$ be a countable family that generates the $\sigma$-algebra. Let $\mathcal{S}_\alpha$ consist of the members of $\mathcal{S}$, the empty set, and the complements and countable unions of members of $\bigcup_{\beta<\alpha}\mathcal{S}_\beta$. By induction $\mathcal{S}_\alpha$ is parametrised for every $\alpha<\omega_1$, since $\alpha$ is countable. The union of all $\mathcal{S}_\alpha$ with $\alpha<\omega_1$ is a $\sigma$-algebra, so it contains all measurable sets.
:::

(sec-rdp-principle)=
## The principle

:::{prf:definition} Reading
:label: def-rdp-principle

Let $I$ be a countable well-ordered set with least element $\bot$, let $Z$ be a topological space and $R\subseteq C\times Z$ a relation. A pair $(e,f)$ of a continuous injective map $e\colon C\to C$ and a continuous map $f\colon C^I\to Z$ *reads* $R$ if for every projection-keeping map $q$ of $C^I$ there is $u\in C^I$ with

$$
\bigl(e(q(u)(\bot)),f(q(u))\bigr)\in R.
$$

The *reading principle* is the assertion that for every function $d\colon C\to C$ there are $I$, $e$ and $f$ such that $(e,f)$ reads the graph of $d$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.Reads`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/SacksReading.lean#L37-L43); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.SacksReading`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/SacksReading.lean#L47-L52).
:::

If $(e,f)$ reads the graph of $d$, we also say that it reads $d$. Then $d(e(v(\bot)))=f(v)$ for some point $v$ in the range of each projection-keeping map. Informally, $e(v(\bot))$ is a generic point of $C$, and its value under $d$ is a continuous function of this point and of countably many further generic points $v(i)$. The set $I$ can be arbitrarily large. If $I$ has one element, then $d$ agrees with the continuous function $f\circ e^{-1}$ on a set that meets every perfect subset of $e(C)$.

:::{prf:lemma}
:label: lem-rdp-refine

Let $(e,f)$ read $R$.

- (a) If $p$ is a projection-keeping map of $C^I$, then $(e\circ p_\bot,f\circ p)$ reads $R$.

- (b) If $p$ is a projection-keeping map of $C^I$ and $j\colon C\to C$ is continuous and injective, then there is $u\in C^I$ with $u(\bot)\in j(C)$ and $(e(p(u)(\bot)),f(p(u)))\in R$.

- (c) A set $N\subseteq C$ with $|N|<\mathfrak{c}$ is disjoint from $j(C)$ for some continuous injective map $j\colon C\to C$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.Reads.comp`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/SacksReading.lean#L72-L81); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.Reads.exists_rel_range`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/SacksReading.lean#L85-L89); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.exists_continuous_injective_notMem`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/SacksReading.lean#L95-L118).
:::

:::{prf:proof}

Part (a) follows from $p(u)(\bot)=p_\bot(u(\bot))$ and the fact that projection-keeping maps are closed under composition. For (b) apply the definition to $q=p\circ m$, where $m$ applies $j$ to every coordinate. For (c) let $j_x(y)$ be the sequence $x(0),y(0),x(1),y(1),\dots$ for $x,y\in C$. The sets $j_x(C)$ are pairwise disjoint, and there are $\mathfrak{c}$ of them, so one of them is disjoint from $N$.
:::

:::{prf:theorem} Functions into Polish spaces
:label: thm-rdp-polish

Assume the reading principle. For every Polish space $Z$ and every function $d\colon C\to Z$ there are a countable well-ordered set $I$ with a least element and continuous maps $e\colon C\to C$, which is injective, and $f\colon C^I\to Z$ such that $(e,f)$ reads the graph of $d$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.SacksReading.exists_reads`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/SacksReading.lean#L121-L143).
:::

:::{prf:proof}

Let $\varphi\colon Z\to C$ be an injective Borel map, and let $(e,f)$ read $\varphi\circ d$. The set $B=\{(v,z)\in C^I\times Z:f(v)=\varphi(z)\}$ is Borel. We apply {prf:ref}`thm-pkm-uniformisation` to $B$ and the identity. There is no projection-keeping map $q$ whose range is disjoint from the projection of $B$, since $f(q(u))=\varphi(d(e(q(u)(\bot))))$ for some $u$. So there are $q$ and a continuous map $\zeta\colon C^I\to Z$ with $f(q(u))=\varphi(\zeta(u))$ for all $u$. By {prf:ref}`lem-rdp-refine`(a) the pair $(e\circ q_\bot,f\circ q)$ reads $\varphi\circ d$. As $\varphi$ is injective, $(e\circ q_\bot,\zeta)$ reads $d$.
:::

(sec-rdp-cover)=
## Coverings by few transversals

:::{prf:theorem} Covering theorem
:label: thm-rdp-cover

Assume the reading principle. Let $E$ be an equivalence relation on a Polish space $Y$ that is the union of countably many closed subsets of $Y\times Y$. There is a family of fewer than $\mathfrak{c}$ compact sets, each consisting of pairwise inequivalent points, such that every point of $Y$ is equivalent to a point of one of them.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.SacksReading.exists_cover`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/SacksReading.lean#L154-L222).
:::

:::{prf:proof}

There are at most $\mathfrak{c}$ compact subsets of $Y$. Let $(P_\xi)_{\xi<\mathfrak{c}}$ be an enumeration, possibly with repetitions, of the compact sets of pairwise inequivalent points. Suppose that the theorem is false. For every $\eta<\mathfrak{c}$ there is $y_\eta\in Y$ that is not equivalent to a point of $\bigcup_{\xi\leq\eta}P_\xi$. Let $\pi\colon C\to\mathfrak{c}$ be a bijection. By {prf:ref}`thm-rdp-polish` there is a pair $(e,f)$ that reads the function $t\mapsto y_{\pi(t)}$.

By {prf:ref}`cor-pkm-transversal` there are $\eta<\mathfrak{c}$ and a projection-keeping map $q$ such that $f(q(u))$ is equivalent to a point of $P_\eta$ for all $u$. The set $N$ of all $\tau\in C$ with $\pi(e(q_\bot(\tau)))<\eta$ has fewer than $\mathfrak{c}$ elements. By {prf:ref}`lem-rdp-refine`(b) and (c) there is $u$ with $u(\bot)\notin N$ and $f(q(u))=y_\zeta$ for $\zeta=\pi(e(q_\bot(u(\bot))))$. Then $\zeta\geq\eta$, and $y_\zeta$ is equivalent to a point of $P_\eta$. This contradicts the choice of $y_\zeta$.
:::

:::{prf:corollary}
:label: cor-rdp-not-ch

The reading principle implies $\aleph_1<\mathfrak{c}$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.SacksReading.aleph_one_lt_continuum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/SacksReading.lean#L225-L273).
:::

:::{prf:proof}

Let $E_0$ be the relation of eventual equality on $C$. It is the union of the closed relations $\{(x,y):x(k)=y(k)\text{ for }k\geq m\}$. Suppose that $\mathfrak{c}=\aleph_1$. Then {prf:ref}`thm-rdp-cover` gives countably many compact sets $P_i$ of pairwise inequivalent points whose saturations cover $C$. For a finite set $s\subseteq\mathbb{N}$ let $c_s\colon C\to C$ change the values at the elements of $s$. The countably many closed sets $c_s^{-1}(P_i)$ cover $C$. By the Baire category theorem one of them has an interior point $x$. If we change $x$ at a sufficiently large number, we obtain $x'\in c_s^{-1}(P_i)$ with $x'\neq x$. Then $c_s(x)$ and $c_s(x')$ are different points of $P_i$ that are eventually equal, a contradiction.
:::

:::{prf:theorem} Reading Borel sets
:label: thm-rdp-read-borel

Assume the reading principle. Let $Y$ be a countably generated measurable space, and let $B_t\subseteq Y$ be measurable for all $t\in C$. There are a countable well-ordered set $I$ with a least element, continuous maps $e\colon C\to C$ and $f\colon C^I\to C$ and a measurable set $U\subseteq C\times Y$ such that $(e,f)$ reads the relation $\{(t,c):B_t=U_c\}$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.SacksReading.exists_reads_borel`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/SacksBorelFamilies.lean#L36-L82).
:::

:::{prf:proof}

Let $V_\alpha$ be as in {prf:ref}`thm-rdp-universal`, and choose $\rho(t)<\omega_1$ and $c(t)\in C$ with $B_t=(V_{\rho(t)})_{c(t)}$. Let $w\colon\omega_1\to C$ be injective. Let $(e,(f_1,f_2))$ read the function $t\mapsto(c(t),w(\rho(t)))$ with values in $C\times C$. By {prf:ref}`thm-pkm-canonical` for the relation of equality on $C$, there are a projection-keeping map $q$ and a lower set $A\subseteq I$ such that $f_2(q(u))=f_2(q(v))$ if and only if $u$ and $v$ agree on $A$.

Suppose that $A$ is not empty. Then $\bot\in A$. Let $N$ be the set of all $u(\bot)$ for $u\in C^I$ with $f_2(q(u))\in w(\omega_1)$. For such $u$ the value $f_2(q(u))$ determines $u(\bot)$, so $|N|\leq\aleph_1<\mathfrak{c}$ by {prf:ref}`cor-rdp-not-ch`. By {prf:ref}`lem-rdp-refine`(b) and (c) there is $u$ with $u(\bot)\notin N$ and $f_2(q(u))=w(\rho(e(q(u)(\bot))))$, a contradiction.

So $A=\emptyset$, and $f_2\circ q$ is constant. Since $(e,(f_1,f_2))$ reads the function above, its value is $w(\alpha)$ for some $\alpha<\omega_1$. By {prf:ref}`lem-rdp-refine`(a) the pair $(e\circ q_\bot,f_1\circ q)$ has the required property for $U=V_\alpha$.
:::

(sec-rdp-quotients)=
## Isomorphisms of quotient spaces

In this section $X$ is a standard Borel space with an equivalence relation $E$, and $Y$ is a Polish space with an equivalence relation $F$ that is the union of countably many closed subsets of $Y\times Y$. Let $h\colon X/E\to Y/F$ be an isomorphism of measurable spaces for the quotient $\sigma$-algebras. We do not assume that $h$ is induced by a Borel map from $X$ to $Y$. Let $S\subseteq C\times X$ be a Borel set such that $S_t=\{x:(t,x)\in S\}$ is $E$-invariant for every $t\in C$. We write

$$
S^h_t=\{y\in Y:h([x]_E)=[y]_F\text{ for some }x\in S_t\}.
$$

:::{prf:lemma}
:label: lem-rdp-transfer

- (a) For every $t\in C$ the set $S^h_t$ is Borel and $F$-invariant. If $h([x]_E)=[y]_F$, then $y\in S^h_t$ if and only if $x\in S_t$.

- (b) Let $K\subseteq Y$ be a compact set of pairwise inequivalent points. The set of all $(x,y)\in X\times K$ with $h([x]_E)=[y]_F$ is Borel in $X\times Y$.

- (c) Let $K$ be as in (b), let $W$ be a Polish space, $a,b\colon W\to C$ Borel maps and $U\subseteq C\times Y$ a Borel set. The set of all $w\in W$ such that $U_{a(w)}\cap K\neq S^h_{b(w)}\cap K$ is analytic.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.transferSection`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/SacksBorelFamilies.lean#L93-L95); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.measurableSet_transferSection`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/SacksBorelFamilies.lean#L113-L132); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.measurableSet_graph_transversal`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/SacksBorelFamilies.lean#L140-L195); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.analyticSet_exists_ne`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/SacksBorelFamilies.lean#L200-L228).
:::

:::{prf:proof}

(a) As $h$ is a bijection and $S_t$ is $E$-invariant, the second statement holds. The image of $S_t$ in $X/E$ is measurable, because its preimage $S_t$ is Borel. The set $S^h_t$ is the preimage in $Y$ of its image under $h$.

(b) For a compact set $L\subseteq Y$ the $F$-saturation of $L$ is the union over $m$ of the projections to $Y$ of the sets $D_m\cap(Y\times L)$, where $F=\bigcup_mD_m$ with closed sets $D_m$. Projections along a compact space map closed sets to closed sets, so the saturation is Borel. Hence the set $T(L)$ of all $x\in X$ such that $h([x]_E)=[y]_F$ for some $y\in L$ is Borel. Let $\mathcal{O}$ be a countable basis of $Y$. We claim that the set in (b) consists of all $(x,y)$ with $y\in K$ such that $x\in T(K\cap\overline{O})$ for all $O\in\mathcal{O}$ with $y\in O$. Clearly every pair in the set has this property. Conversely, if $(x,y)$ has the property, there is $y'\in K$ with $h([x]_E)=[y']_F$, and it is unique. So $y'\in\overline{O}$ for all $O\in\mathcal{O}$ with $y\in O$, and $y'=y$.

(c) Let $G$ be the set of all $(w,x,y)\in W\times X\times K$ such that $h([x]_E)=[y]_F$ and exactly one of the statements $(a(w),y)\in U$ and $(b(w),x)\in S$ holds. By (b) it is Borel. Every $y\in K$ corresponds to some $x\in X$. By (a) the set in question is the projection of $G$ to $W$.
:::

:::{prf:theorem} The fork
:label: thm-rdp-fork

Let $I$ be a countable well-ordered set with least element $\bot$, let $U\subseteq C\times Y$ be Borel, and let $(e,f)$ read the relation $\{(t,c):S^h_t=U_c\}$, with $f\colon C^I\to C$.

- (a) There is a projection-keeping map $p$ such that $U_{f(p(u))}$ is $F$-invariant for all $u\in C^I$.

- (b) Suppose that $U_{f(u)}$ is $F$-invariant for all $u\in C^I$. There are projection-keeping maps $q_1$ and $q_2$ of $C^I$ such that $U_{f(q_1(v))}=U_{f(q_2(v'))}$ for all $v,v'\in C^I$ with $v(\bot)=v'(\bot)$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.forkLeft`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/SacksBorelFamilies.lean#L239-L240); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.forkRight`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/SacksBorelFamilies.lean#L243-L244); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.Reads.exists_invariant`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/SacksBorelFamilies.lean#L283-L310); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.Reads.exists_fork`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/SacksBorelFamilies.lean#L314-L373).
:::

:::{prf:proof}

(a) The set $N$ of all $u$ such that $U_{f(u)}$ is not $F$-invariant is analytic. By assumption the range of every projection-keeping map contains a point $u$ for which $U_{f(u)}$ is one of the invariant sets $S^h_t$. So the assertion follows from {prf:ref}`thm-pkm-ramsey`.

(b) Let $J$ consist of $\bot$ and two disjoint copies of $I\setminus\{\bot\}$ above it, with no relations between the two copies. It has two lower sets $L$ and $R$ that are copies of $I$ with $L\cap R=\{\bot\}$. For $w\in C^J$ we regard $w|L$ and $w|R$ as points of $C^I$. Let $G$ be the Borel set of all $(w,y)\in C^J\times Y$ such that $y$ belongs to exactly one of the sets $U_{f(w|L)}$ and $U_{f(w|R)}$. We apply {prf:ref}`thm-pkm-uniformisation` to $G$ and the identity.

In the first case there is a projection-keeping map $q$ of $C^J$ such that $U_{f(q(w)|L)}=U_{f(q(w)|R)}$ for all $w$. By {prf:ref}`lem-pkm-restriction`(a) there are projection-keeping maps $q_1$ and $q_2$ of $C^I$ with $q(w)|L=q_1(w|L)$ and $q(w)|R=q_2(w|R)$. If $v(\bot)=v'(\bot)$, there is $w$ with $w|L=v$ and $w|R=v'$. So $q_1$ and $q_2$ are as required.

In the second case there are $q$ and a continuous map $\zeta\colon C^J\to Y$ such that $\zeta(w)$ belongs to exactly one of the sets $U_{f(q(w)|L)}$ and $U_{f(q(w)|R)}$ for all $w$. We derive a contradiction. The set $J$ is finitely cut by {prf:ref}`lem-pkm-finitely-cut`. By {prf:ref}`cor-pkm-transversal` we may assume, after a refinement of $q$, that there is a compact set $K$ of pairwise inequivalent points such that every $\zeta(w)$ is equivalent to a point of $K$. Let $N$ be the set of all $v\in C^I$ with $U_{f(v)}\cap K\neq S^h_{e(v(\bot))}\cap K$. It is analytic by {prf:ref}`lem-rdp-transfer`(c). Since $(e,f)$ reads the relation, $N$ does not contain the range of a projection-keeping map. We apply {prf:ref}`lem-pkm-restriction`(b) twice, to $L$ and to $R$. Thus there is $w\in C^J$ such that $v=q(w)|L$ and $v'=q(w)|R$ are not in $N$. Let $y\in K$ be equivalent to $\zeta(w)$. As $v(\bot)=v'(\bot)$, we have $y\in U_{f(v)}$ if and only if $y\in S^h_{e(v(\bot))}$, if and only if $y\in U_{f(v')}$. The sets $U_{f(v)}$ and $U_{f(v')}$ are $F$-invariant, so the same holds for $\zeta(w)$ in place of $y$. This contradicts the choice of $\zeta$.
:::

In terms of forcing, the proof amalgamates two copies of the iteration over the first generic point. The value of $S^h$ at this point does not depend on the copy, so it is determined by the first generic point alone.

:::{prf:theorem} Borel sections
:label: thm-rdp-sections

Assume the reading principle, and let $E$, $F$, $h$ and $S$ be as above. There is a continuous injective map $\varepsilon\colon C\to C$ such that the set $\{(\tau,y)\in C\times Y:y\in S^h_{\varepsilon(\tau)}\}$ is Borel.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.SacksReading.exists_borel_sections`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/SacksBorelFamilies.lean#L380-L432).
:::

:::{prf:proof}

By {prf:ref}`thm-rdp-read-borel` and {prf:ref}`lem-rdp-transfer`(a) there are $e$, $f$ and a Borel set $U$ such that $(e,f)$ reads the relation $\{(t,c):S^h_t=U_c\}$. By {prf:ref}`thm-rdp-fork`(a) and {prf:ref}`lem-rdp-refine`(a) we may assume that all sets $U_{f(u)}$ are $F$-invariant. Let $q_1$ and $q_2$ be as in {prf:ref}`thm-rdp-fork`(b). Let $\varepsilon_0=e\circ(q_1)_\bot$, and let $d(\tau)=f(q_2(\bar\tau))$, where $\bar\tau$ is the point of $C^I$ all of whose coordinates are $\tau$. Then $U_{f(q_1(v))}=U_{d(v(\bot))}$ for all $v\in C^I$.

Let $M$ be the set of all $\tau\in C$ with $U_{d(\tau)}\neq S^h_{\varepsilon_0(\tau)}$. We show $|M|<\mathfrak{c}$. By {prf:ref}`thm-rdp-cover` there are a set $\Lambda$ with $|\Lambda|<\mathfrak{c}$ and compact sets $P_i$ of pairwise inequivalent points for $i\in\Lambda$ whose saturations cover $Y$. Both sets in the definition of $M$ are $F$-invariant, so $M$ is the union of the sets $M_i$ of all $\tau$ with $U_{d(\tau)}\cap P_i\neq S^h_{\varepsilon_0(\tau)}\cap P_i$. They are analytic by {prf:ref}`lem-rdp-transfer`(c). Suppose that $M_i$ is uncountable. By {prf:ref}`thm-rdp-perfect` there is a continuous injective map $j\colon C\to C$ with $j(C)\subseteq M_i$. By {prf:ref}`lem-rdp-refine`(b) there is $u$ with $\tau=u(\bot)\in j(C)$ and $S^h_{e(q_1(u)(\bot))}=U_{f(q_1(u))}$. This says $S^h_{\varepsilon_0(\tau)}=U_{d(\tau)}$, a contradiction. So all $M_i$ are countable, and $|M|\leq|\Lambda|\cdot\aleph_0<\mathfrak{c}$.

By {prf:ref}`lem-rdp-refine`(c) there is a continuous injective map $j\colon C\to C$ with $j(C)\cap M=\emptyset$. Let $\varepsilon=\varepsilon_0\circ j$. Then $S^h_{\varepsilon(\tau)}=U_{d(j(\tau))}$ for all $\tau\in C$, and $d\circ j$ is continuous.
:::

% formalisation-note
Every theorem, lemma and corollary of this entry is proved in Lean in the PaperFormalizer toolkit ([commit `9b008cc`](https://github.com/eulogica/PaperFormalizerToolkit/tree/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology), Lean 4.33.0 with Mathlib), in the files `AnalyticPerfectSet`, `UniversalBorelSets`, `SacksReading` and `SacksBorelFamilies` of `Toolkit/Foundations/Topology`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The reading principle is a hypothesis of the theorems that mention it. By {prf:ref}`cor-rdp-not-ch` and {prf:ref}`rem-cst-goedel` it is not provable in ZFC, if ZFC is consistent. It is not an axiom of the formalisation. In Lean the well-ordered set with a least element is `WithBot I` for a countable well-order `I`.
