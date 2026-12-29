---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-cuc-category-uniformisation)=
# Baire category, uniformisation and countable Borel equivalence relations

This entry collects tools of descriptive set theory that go beyond the entry on Polish spaces and Borel sets ([](#sec-bgt-polish-spaces-borel-sets)). The first group concerns Baire category: the theorem of Kuratowski and Ulam on products, the measurability of category quantifiers, and the topological zero–one law. The second concerns uniformisation: when does a Borel set in a product contain the graph of a Borel function on its projection? The theorem of Lusin and Novikov answers this for sets with countable sections. It is derived here from the $G_0$ dichotomy of Kechris, Solecki and Todorcevic {cite}`KechrisSoleckiTodorcevic1999`. Its main application is the theorem of Feldman and Moore, by which every Borel equivalence relation with countable classes is given by a countable group.

Among these relations there is a largest one with respect to Borel reducibility, given by the shift of the free group on two generators, and it is not reducible to eventual equality of sequences {cite}`DoughertyJacksonKechris1994`. Finally, two theorems of Becker and Kechris on Polish group actions {cite}`BeckerKechris1996` are proved: eventual equality embeds into meagre orbit relations with a dense orbit, and every Borel action has a topological realisation.

This entry contains:

- [](#sec-cuc-category): Baire category in products and the zero–one law ({prf:ref}`thm-cuc-kuratowski-ulam`, {prf:ref}`thm-cuc-montgomery-novikov` and {prf:ref}`thm-cuc-zero-one`);

- [](#sec-cuc-polish): open images and isometry groups ({prf:ref}`thm-cuc-open-image` and {prf:ref}`thm-cuc-isometry-group`);

- [](#sec-cuc-g0): the $G_0$ dichotomy ({prf:ref}`thm-cuc-g0`);

- [](#sec-cuc-uniformisation): uniformisation ({prf:ref}`thm-cuc-lusin-novikov` and {prf:ref}`thm-cuc-ideals`);

- [](#sec-cuc-countable): countable Borel equivalence relations ({prf:ref}`thm-cuc-feldman-moore`, {prf:ref}`thm-cuc-universal` and {prf:ref}`thm-cuc-not-hyperfinite`);

- [](#sec-cuc-becker-kechris): the theorems of Becker and Kechris ({prf:ref}`thm-cuc-e0-embedding` and {prf:ref}`thm-cuc-realisation`).

For $A\subseteq X\times Y$ and $x\in X$ we write $A_x=\{y:(x,y)\in A\}$. For words $s\in\{0,1\}^n$ let $N_s\subseteq2^{\mathbb{N}}$ be the set of the sequences that begin with $s$, and let $sc$ be the concatenation of $s$ with a word or sequence $c$.

(sec-cuc-category)=
## Baire category in products

:::{prf:theorem} Kuratowski–Ulam, {cite}`KuratowskiUlam1932`
:label: thm-cuc-kuratowski-ulam

Let $X$ and $Y$ be topological spaces, $Y$ second countable, and let $A\subseteq X\times Y$ have the Baire property. Then $A$ is meagre if and only if $A_x$ is meagre for all $x$ in a comeagre subset of $X$, and $A$ is comeagre if and only if $A_x$ is comeagre for all $x$ in a comeagre subset of $X$.

Formalised in the PaperFormalizer toolkit as [`BaireMeasurableSet.eventually_isMeagre_curry_left_iff_isMeagre`](https://github.com/eulogica/PaperFormalizerToolkit/blob/d278e8f2ee7fda2ce0e7f05938f673266668f329/Toolkit/Foundations/External/TauCeti/Topology/Baire/KuratowskiUlam.lean#L209-L211); Formalised in the PaperFormalizer toolkit as [`BaireMeasurableSet.eventually_eventually_left_iff_mem_residual`](https://github.com/eulogica/PaperFormalizerToolkit/blob/d278e8f2ee7fda2ce0e7f05938f673266668f329/Toolkit/Foundations/External/TauCeti/Topology/Baire/KuratowskiUlam.lean#L198-L204).
:::

:::{prf:proof}

Let $O\subseteq X\times Y$ be open and dense, and let $W\neq\emptyset$ be a basic open subset of $Y$. The set of all $x$ with $O_x\cap W\neq\emptyset$ is the projection of $O\cap(X\times W)$, so it is open and dense. Hence $O_x$ is dense for all $x$ in a comeagre set. Taking complements and countable unions, we see that the sections of a meagre set are meagre over a comeagre set.

Conversely, suppose that $A$ is not meagre. Let $O$ be open with $A\mathbin{\triangle}O$ meagre. Then $O$ is not meagre. It is the union of the open boxes $V_W\times W$, where $W$ runs through a countable basis of $Y$ and $V_W$ is the interior of $\{x:W\subseteq O_x\}$. So there is $W$ for which $V_W\times W$ is not meagre. A product with a meagre factor is meagre, so neither $V_W$ nor $W$ is meagre. For all $x$ in a comeagre set $A_x\mathbin{\triangle}O_x$ is meagre, and if in addition $x\in V_W$, then $A_x$ is not meagre. Thus the set of $x$ with $A_x$ meagre does not contain a comeagre set. The second statement follows by taking complements.
:::

:::{prf:theorem} Montgomery–Novikov, Theorem 16.1 of {cite}`Kechris1995`
:label: thm-cuc-montgomery-novikov

Let $P$ be a measurable space, $H$ a second countable Baire space, and $A\subseteq P\times H$ measurable for the product of the $\sigma$-algebra of $P$ and the Borel $\sigma$-algebra of $H$. For every open $U\subseteq H$ the set of all $p\in P$ for which $A_p\cap U$ is not meagre is measurable. In particular, the sets of all $p$ with $A_p$ meagre and with $A_p$ comeagre are measurable.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.measurableSet_nonmeagreOn`](https://github.com/eulogica/PaperFormalizerToolkit/blob/d278e8f2ee7fda2ce0e7f05938f673266668f329/Toolkit/Foundations/Topology/CategoryQuantifier.lean#L85-L137); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.measurableSet_isMeagre_section`](https://github.com/eulogica/PaperFormalizerToolkit/blob/d278e8f2ee7fda2ce0e7f05938f673266668f329/Toolkit/Foundations/Topology/CategoryQuantifier.lean#L141-L147); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.measurableSet_section_mem_residual`](https://github.com/eulogica/PaperFormalizerToolkit/blob/d278e8f2ee7fda2ce0e7f05938f673266668f329/Toolkit/Foundations/Topology/CategoryQuantifier.lean#L151-L158).
:::

:::{prf:proof}

Let $A^U$ be the set in question. The assertion is clear for $A=S\times V$ with $S$ measurable and $V$ open. We have $(\bigcup_nA_n)^U=\bigcup_nA_n^U$. All sections of $A$ are Borel, so they have the Baire property, and $U\setminus A_p$ is not meagre if and only if $A_p\cap V$ is meagre for some nonempty basic open $V\subseteq U$. So the complement of $A$ satisfies $((P\times H)\setminus A)^U=\bigcup_V(P\setminus A^V)$, a countable union. Therefore the sets $A$ for which the assertion holds for all $U$ form a $\sigma$-algebra.
:::

:::{prf:theorem} Topological zero–one law, Theorem 8.46 of {cite}`Kechris1995`
:label: thm-cuc-zero-one

Let a group $G$ act by homeomorphisms on a Baire space $X$ such that for all nonempty open $U,V\subseteq X$ there is $g\in G$ with $gU\cap V\neq\emptyset$. Every $G$-invariant subset of $X$ with the Baire property is meagre or comeagre.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.isMeagre_or_mem_residual_of_invariant`](https://github.com/eulogica/PaperFormalizerToolkit/blob/d278e8f2ee7fda2ce0e7f05938f673266668f329/Toolkit/Foundations/Topology/CategoryQuantifier.lean#L165-L194).
:::

:::{prf:proof}

Let $A$ be invariant, and let $U$ and $V$ be open sets such that $A\mathbin{\triangle}U$ and $(X\setminus A)\mathbin{\triangle}V$ are meagre. If $U=\emptyset$, then $A$ is meagre, and if $V=\emptyset$, then $A$ is comeagre. Otherwise let $g\in G$ with $gU\cap V\neq\emptyset$. Since $gA=A$, the set $A\mathbin{\triangle}gU$ is meagre. So $gU\cap V$ is contained in $A\cap(X\setminus A)=\emptyset$ up to a meagre set. This is impossible in a Baire space.
:::

For example, the group of all finite changes of coordinates acts on $2^{\mathbb{N}}$ in this way. So a set with the Baire property that is invariant under eventual equality is meagre or comeagre.

(sec-cuc-polish)=
## Polish spaces from other Polish spaces

:::{prf:theorem} Open images, Theorem 8.19 of {cite}`Kechris1995`
:label: thm-cuc-open-image

Let $f\colon X\to Y$ be a continuous open map from a Polish space onto a second countable metrisable space. Then $Y$ is Polish.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.polishSpace_of_continuous_open_surjection`](https://github.com/eulogica/PaperFormalizerToolkit/blob/d278e8f2ee7fda2ce0e7f05938f673266668f329/Toolkit/Foundations/Topology/PolishOpenImage.lean#L159-L171).
:::

:::{prf:proof}

Fix a complete metric on $X$, a metric on $Y$ and the completion $Z$ of $Y$. For every basic open $W\subseteq X$ the set $f(W)$ is open in $Y$, so $f(W)=Y\cap\widehat W$ for an open set $\widehat W\subseteq Z$. Let $T$ be the set of all $z\in Z$ that belong to some $\widehat W$ and have the following property: if $z\in\widehat W$ and $n\geq1$, then there is a basic open $W'\subseteq W$ of diameter less than $\frac1n$ with $z\in\widehat{W'}$. This is a $G_\delta$ subset of $Z$, and $Y\subseteq T$. Conversely, let $z\in T$. We get basic open sets $W_1\supseteq W_2\supseteq\cdots$ with diameters tending to $0$ and $z\in\widehat W_n$. As $Y$ is dense in $Z$, there are $x_n\in W_n$ such that $f(x_n)$ is at distance less than $\frac1n$ from $z$. The sequence $(x_n)$ converges to some $x\in X$, and $f(x)=z$. So $Y=T$ is a $G_\delta$ subset of the Polish space $Z$.
:::

:::{prf:theorem} Isometry groups, Section 9.B of {cite}`Kechris1995`
:label: thm-cuc-isometry-group

Let $E$ be a separable Banach space. The surjective linear isometries of $E$ form a Polish space for the topology of pointwise convergence. In particular, the unitary group of a separable Hilbert space is Polish in the strong operator topology.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.polishSpace_linearIsometryEquiv`](https://github.com/eulogica/PaperFormalizerToolkit/blob/d278e8f2ee7fda2ce0e7f05938f673266668f329/Toolkit/Foundations/Operator/IsometryGroupPolish.lean#L60-L125).
:::

:::{prf:proof}

Let $(x_n)$ be a dense sequence in $E$. The map $e(U)=(Ux_n,U^{-1}x_n)_n$ into $(E\times E)^{\mathbb{N}}$ is injective. It is continuous, because $\|U^{-1}x-U_0^{-1}x\|=\|x-UU_0^{-1}x\|$, and it is a homeomorphism onto its range, since isometries that converge at the points $x_n$ converge everywhere. If $e(U_k)$ converges, then $U_kx$ and $U_k^{-1}x$ converge for every $x\in E$, and the limits define two isometries that are inverse to each other. So the range of $e$ is closed.
:::

(sec-cuc-g0)=
## The \texorpdfstring{$G_0$}{G0} dichotomy

:::{prf:definition} Borel colourings and the graph $G_0$
:label: def-cuc-g0

Let $G$ be a binary relation on a standard Borel space $X$. A set $B\subseteq X$ is *$G$-independent* if there are no $x,y\in B$ with $(x,y)\in G$. A *countable Borel colouring* of $G$ is a Borel map $c\colon X\to\mathbb{N}$ with $c(x)\neq c(y)$ for $(x,y)\in G$. Fix words $s_n\in\{0,1\}^n$ for $n\in\mathbb{N}$ such that every word is an initial segment of some $s_n$. The relation $G_0$ on $2^{\mathbb{N}}$ consists of all pairs $(s_n0c,s_n1c)$ with $n\in\mathbb{N}$ and $c\in2^{\mathbb{N}}$.

Defined in the PaperFormalizer toolkit as [`SetRel.HasCountableBorelColoring`](https://github.com/eulogica/PaperFormalizerToolkit/blob/d278e8f2ee7fda2ce0e7f05938f673266668f329/Toolkit/Foundations/External/TauCeti/SetTheory/Descriptive/BorelColoring.lean#L138-L139); Defined in the PaperFormalizer toolkit as [`TauCeti.orientedGS`](https://github.com/eulogica/PaperFormalizerToolkit/blob/d278e8f2ee7fda2ce0e7f05938f673266668f329/Toolkit/Foundations/External/TauCeti/SetTheory/Descriptive/GSGraph.lean#L80-L82).
:::

:::{prf:theorem} Kechris–Solecki–Todorcevic, {cite}`KechrisSoleckiTodorcevic1999`
:label: thm-cuc-g0

Let $G$ be an analytic relation on a Polish space $X$. Exactly one of the following holds.

- (a) $G$ has a countable Borel colouring.

- (b) There is a continuous map $\varphi\colon2^{\mathbb{N}}\to X$ with $(\varphi(a),\varphi(b))\in G$ for all $(a,b)\in G_0$.

Formalised in the PaperFormalizer toolkit as [`TauCeti.g0_dichotomy_oriented`](https://github.com/eulogica/PaperFormalizerToolkit/blob/d278e8f2ee7fda2ce0e7f05938f673266668f329/Toolkit/Foundations/External/TauCeti/SetTheory/Descriptive/GZeroDichotomy.lean#L419-L426).
:::

:::{prf:proof}

*Not both.* If (a) and (b) hold, then $G_0$ has a countable Borel colouring $c\circ\varphi$. By the Baire category theorem there are a colour class $D$ and a word $s$ such that $D$ is comeagre in $N_s$. Let $s_n$ extend $s$. Changing the coordinate with the index $n$ is a homeomorphism between $N_{s_n0}$ and $N_{s_n1}$, and $D$ is comeagre in both sets. So there is $c$ with $s_n0c,s_n1c\in D$, a contradiction.

*Small families.* We follow Miller's proof {cite}`Miller2012`. Suppose that (a) fails. An *assignment* of level $n$ is a map $\varphi\colon\{0,1\}^n\to X$, an element of $X^{2^n}$. We call a set of assignments of level $n$ *small* if it is the union of countably many sets $\Phi_i$ such that for every $i$ there are a word $t_i$ and a $G$-independent Borel set $B_i$ with $\varphi(t_i)\in B_i$ for all $\varphi\in\Phi_i$. Countable unions of small sets are small, and $X^{2^0}=X$ is not small. If $\Phi$ is analytic and not small, then for every word $s\in\{0,1\}^n$ the analytic set $\{\varphi(s):\varphi\in\Phi\}$ is not $G$-independent. This is true because a $G$-independent analytic set is contained in a $G$-independent Borel set, by two applications of the separation theorem.

Let $\Phi$ be analytic of level $n$ and not small. For $\varphi_0,\varphi_1\in\Phi$ let $\varphi_0*\varphi_1$ be the assignment of level $n+1$ with $(\varphi_0*\varphi_1)(si)=\varphi_i(s)$, and let $\Phi'$ be the analytic set of all $\varphi_0*\varphi_1$ with $\varphi_0,\varphi_1\in\Phi$ and $(\varphi_0(s_n),\varphi_1(s_n))\in G$. We claim that $\Phi'$ is not small. Otherwise it is covered by sets $\Phi'_i$ as above with words $u_ij_i$, $j_i\in\{0,1\}$, and Borel sets $B_i$. The set $\Phi''$ of all $\varphi\in\Phi$ with $\varphi(u_i)\notin B_i$ for all $i$ is analytic and not small. So there are $\varphi_0,\varphi_1\in\Phi''$ with $(\varphi_0(s_n),\varphi_1(s_n))\in G$. Then $\varphi_0*\varphi_1\in\Phi'_i$ for some $i$, and $\varphi_{j_i}(u_i)\in B_i$, a contradiction.

*Construction.* Let $g\colon\mathbb{N}^{\mathbb{N}}\to X\times X$ be continuous with range $G$, and fix a complete metric on $X$. An edge of level $n$ is a pair $(s_k0t,s_k1t)$ of words of length $n$. We construct analytic sets $\Phi_n$ of assignments of level $n$ that are not small and finite sequences $w_n(e)$ of natural numbers for all edges $e$ of level $n$, such that for all $n$

- (i) the diameter of $\{\varphi(s):\varphi\in\Phi_n\}$ is at most $2^{-n}$ for $s\in\{0,1\}^n$,

- (ii) if $\varphi\in\Phi_n$ and $e=(u,v)$ is an edge of level $n$, then $(\varphi(u),\varphi(v))=g(z)$ for some $z$ that begins with $w_n(e)$,

- (iii) $\Phi_{n+1}\subseteq\{\varphi_0*\varphi_1:\varphi_0,\varphi_1\in\Phi_n\}$, and $w_{n+1}(ui,vi)$ is a proper extension of $w_n(u,v)$.

Given $\Phi_n$, the set $\Phi_n'$ is not small. Its members satisfy (ii) for the words $w_n(u,v)$ at the edges $(ui,vi)$ and for the empty word at the new edge $(s_n0,s_n1)$. We divide $\Phi_n'$ into countably many analytic pieces by prescribing one more term of the words for all edges, and by prescribing sets of small diameter for the values. One of the pieces is not small.

*The limit.* Choose $\varphi_n\in\Phi_n$. For $a\in2^{\mathbb{N}}$ let $a|n$ be the word of the first $n$ terms. By (i) and (iii) the distance of $\varphi_{n+1}(a|(n+1))$ and $\varphi_n(a|n)$ is at most $2^{-n}$. So these points converge uniformly to a point $\varphi(a)$, and $\varphi$ is continuous. If $(a,b)\in G_0$, then $(a|n,b|n)$ is an edge of level $n$ for all large $n$, and the words $w_n(a|n,b|n)$ converge to some $z\in\mathbb{N}^{\mathbb{N}}$. By (ii) and the continuity of $g$, $(\varphi(a),\varphi(b))=g(z)\in G$.
:::

:::{prf:lemma} Zero–one law for $G_0$
:label: lem-cuc-g0-zero-one

Let $D\subseteq2^{\mathbb{N}}$ have the Baire property, and suppose that $a\in D$ if and only if $b\in D$ for all $(a,b)\in G_0$. Then $D$ is meagre or comeagre.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.isMeagre_or_mem_residual_of_forall_orientedGS`](https://github.com/eulogica/PaperFormalizerToolkit/blob/d278e8f2ee7fda2ce0e7f05938f673266668f329/Toolkit/Foundations/Topology/LusinNovikov.lean#L70-L116).
:::

:::{prf:proof}

We show by induction on $n$ that $sc\in D$ if and only if $tc\in D$ for all $s,t\in\{0,1\}^n$ and $c\in2^{\mathbb{N}}$. If this is true for $n$, then for $i,j\in\{0,1\}$ the points $sic$ and $s_nic$ are both in $D$ or both not in $D$, likewise $s_njc$ and $tjc$, and $s_nic$ and $s_njc$ are equal or joined by $G_0$. So $D$ is invariant under finite changes of coordinates, and {prf:ref}`thm-cuc-zero-one` applies.
:::

(sec-cuc-uniformisation)=
## Uniformisation

:::{prf:theorem} Lusin–Novikov, Theorem 18.10 of {cite}`Kechris1995`
:label: thm-cuc-lusin-novikov

Let $X$ and $Y$ be standard Borel spaces and $A\subseteq X\times Y$ a Borel set such that $A_x$ is countable for every $x\in X$. Then $A$ is the union of countably many Borel sets $R_n$ such that $(R_n)_x$ has at most one element for all $n$ and $x$. The projection of $A$ to $X$ is Borel, and there is a Borel function $f$ on the projection with $(x,f(x))\in A$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.lusin_novikov`](https://github.com/eulogica/PaperFormalizerToolkit/blob/d278e8f2ee7fda2ce0e7f05938f673266668f329/Toolkit/Foundations/Topology/LusinNovikov.lean#L191-L258).
:::

:::{prf:proof}

The set $A$ is a standard Borel space. Let $G$ be the Borel relation of all pairs $((x,y),(x,y'))$ in $A$ with $y\neq y'$.

If $G$ has a countable Borel colouring $c$, let $R_n=c^{-1}(n)$. The projection to $X$ is injective on $R_n$. So the image $X_n$ of $R_n$ is Borel by {prf:ref}`thm-bgt-lusin-souslin`, and $R_n$ is the graph of a Borel function on $X_n$. For $x$ in the projection $\bigcup_nX_n$ let $f(x)$ be the element of $(R_n)_x$ for the least $n$ with $x\in X_n$.

Otherwise we give $A$ a Polish topology with the same Borel sets. By {prf:ref}`thm-cuc-g0` there is a continuous map $\varphi=(\varphi_1,\varphi_2)\colon2^{\mathbb{N}}\to A$ with $\varphi_1(a)=\varphi_1(b)$ and $\varphi_2(a)\neq\varphi_2(b)$ for $(a,b)\in G_0$. If $B\subseteq X$ is Borel, then $\varphi_1^{-1}(B)$ is meagre or comeagre by {prf:ref}`lem-cuc-g0-zero-one`. As $X$ is countably separated, $\varphi_1$ has a constant value $x$ on a comeagre set $C$. The set $\varphi_2(C)\subseteq A_x$ is countable. So there is $y$ such that $D=\{a\in C:\varphi_2(a)=y\}$ is not meagre. As in the first part of the proof of {prf:ref}`thm-cuc-g0`, there is a pair $(a,b)\in G_0$ with $a,b\in D$. But then $\varphi_2(a)=\varphi_2(b)$, a contradiction.
:::

:::{prf:theorem} Uniformisation for large sections (Theorem 18.6 of {cite}`Kechris1995`), (Proposition 2.8 of {cite}`RancourtMiller2025`)
:label: thm-cuc-ideals

Let $X$ and $Y$ be standard Borel spaces, $P\subseteq Y\times X$ a Borel set, and for every $x\in X$ let $\mathcal{I}_x$ be a $\sigma$-ideal of subsets of $X$. Suppose that

- (i) if $x\in P_y$, then $P_y\notin\mathcal{I}_x$;

- (ii) if $x,z\in P_y$, then $\mathcal{I}_x=\mathcal{I}_z$;

- (iii) for every Borel set $S\subseteq Y\times X$ the set $\{(y,x):S_y\in\mathcal{I}_x\}$ is Borel.

Then the projection of $P$ to $Y$ is Borel, and there is a Borel function $f$ on the projection with $(y,f(y))\in P$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.exists_uniformization_of_ideals`](https://github.com/eulogica/PaperFormalizerToolkit/blob/d278e8f2ee7fda2ce0e7f05938f673266668f329/Toolkit/Foundations/Topology/IdealUniformization.lean#L231-L261).
:::

:::{prf:proof}

Give $P$ a Polish topology with the same Borel sets such that the first projection to $Y$ is continuous for some Polish topology of $Y$, and fix a complete metric on $P$. For every $n$ let $(B^n_k)_{k\in\mathbb{N}}$ be a cover of $P$ by open balls of radius $2^{-n}$.

Let $(y,x)\in P$. We define $k_0,k_1,\dots$ recursively. Let $k_n$ be the least $k$ such that the section at $y$ of $B^0_{k_0}\cap\dots\cap B^{n-1}_{k_{n-1}}\cap B^n_k$ is not in $\mathcal{I}_x$. It exists by (i) and because $\mathcal{I}_x$ is a $\sigma$-ideal. By (ii) the sequence $(k_n)$ depends only on $y$, and by (iii) it is a Borel function of $(y,x)\in P$. Choose points $p_n\in B^0_{k_0}\cap\dots\cap B^n_{k_n}$ with the first coordinate $y$. They form a Cauchy sequence. The limit $h(y,x)\in P$ is the only point in the intersection of the closed balls of the sequence, and its first coordinate is $y$.

The map $h\colon P\to P$ is Borel. It depends only on $y$, and $h\circ h=h$. So its range $\{p\in P:h(p)=p\}$ is a Borel set. The first projection maps it injectively onto the projection of $P$. By {prf:ref}`thm-bgt-lusin-souslin` the projection of $P$ is Borel, and the inverse map is Borel. Its second coordinate is $f$.
:::

For instance, let $X$ be a Polish space and suppose that all nonempty sections $P_y$ are nonmeagre. Then the theorem applies to the ideals $\mathcal{I}_x$ of all meagre sets, and (iii) is {prf:ref}`thm-cuc-montgomery-novikov`. The dependence of the ideals on $x$ is needed for sections that are orbits of a group, where $\mathcal{I}_x$ consists of the sets $S$ such that $gx\in S$ only for a meagre set of $g$.

(sec-cuc-countable)=
## Countable Borel equivalence relations

:::{prf:theorem} Feldman–Moore, Theorem 1 of {cite}`FeldmanMoore1977`
:label: thm-cuc-feldman-moore

Let $E$ be a countable Borel equivalence relation on a standard Borel space $X$. There are Borel maps $g_n\colon X\to X$ with $g_n\circ g_n=\mathrm{id}$ for $n\in\mathbb{N}$, such that $x\mathrel{E}y$ if and only if $g_n(x)=y$ for some $n$. In particular, $E$ is the orbit relation of an action of a countable group by Borel automorphisms.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.feldman_moore`](https://github.com/eulogica/PaperFormalizerToolkit/blob/d278e8f2ee7fda2ce0e7f05938f673266668f329/Toolkit/Foundations/Topology/FeldmanMoore.lean#L126-L200); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.exists_freeGroup_action_of_countable_classes`](https://github.com/eulogica/PaperFormalizerToolkit/blob/d278e8f2ee7fda2ce0e7f05938f673266668f329/Toolkit/Foundations/Topology/FeldmanMoore.lean#L205-L237).
:::

:::{prf:proof}

By {prf:ref}`thm-cuc-lusin-novikov` $E$ is the union of Borel sets $R_n$ with at most one point above every $x$. Let $U_k,V_k\subseteq X$ be Borel sets with $U_k\cap V_k=\emptyset$ such that every pair $(x,y)$ with $x\neq y$ is in some $U_k\times V_k$. The set

$$
T=\{(x,y):(x,y)\in R_n,\ (y,x)\in R_m,\ x\in U_k,\ y\in V_k\}
$$

is the graph of a bijection between two disjoint subsets of $X$, which are Borel by {prf:ref}`thm-bgt-lusin-souslin`. The map that exchanges $x$ and $y$ for $(x,y)\in T$ and fixes all other points is a Borel involution. The countably many involutions for all $n$, $m$ and $k$, together with the identity, have the required property. They generate a countable group of Borel automorphisms.
:::

:::{prf:theorem} Dougherty–Jackson–Kechris, Proposition 1.8 of {cite}`DoughertyJacksonKechris1994`
:label: thm-cuc-universal

For every countable Borel equivalence relation $E$ on a standard Borel space there is an injective Borel reduction of $E$ to $E_\infty$, the orbit relation of the shift of the free group $F_2$ on $2^{F_2}$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.exists_injective_reduction_freeGroup_shift`](https://github.com/eulogica/PaperFormalizerToolkit/blob/d278e8f2ee7fda2ce0e7f05938f673266668f329/Toolkit/Foundations/Topology/FreeGroupShift.lean#L110-L219).
:::

:::{prf:proof}

By {prf:ref}`thm-cuc-feldman-moore` $E$ is the orbit relation of a Borel action of a countable group $\Gamma$ on $X$. Let $x\mapsto u(x)$ be a Borel injection of $X$ into $2^{\mathbb{N}}$. Let $a$ and $b$ be the generators of $F_2$ and $N$ the kernel of the homomorphism $F_2\to\mathbb{Z}$ with $a\mapsto0$ and $b\mapsto1$. This group is free with the basis $b^nab^{-n}$, $n\in\mathbb{Z}$, so there is a homomorphism $q$ of $N$ onto the countable group $\Gamma\times\mathbb{Z}$.

For $x\in X$ let $c_x\colon\Gamma\times\mathbb{Z}\to\{0,1\}$ be the function whose value at $(\gamma,m)$ is $0$ for $m<0$, $1$ for $m=0$, and the term with the index $m-1$ of $u(\gamma^{-1}x)$ for $m\geq1$. Let $\theta(x)\in2^{F_2}$ be $c_x\circ q$ on $N$ and $0$ outside $N$. This is a Borel map.

If $y=\delta x$ with $\delta\in\Gamma$, then $c_x(\delta^{-1}\gamma,m)=c_y(\gamma,m)$, and $g\cdot\theta(x)=\theta(y)$ for $g\in N$ with $q(g)=(\delta,0)$. Conversely, let $g\cdot\theta(x)=\theta(y)$. Since $\theta(x)(g^{-1})=\theta(y)(1)=1$, we have $g\in N$. Let $q(g)=(\delta,k)$. Then $c_x(\delta^{-1},m-k)=c_y(1,m)$ for all $m\in\mathbb{Z}$. The first $1$ on the left-hand side is at $m=k$, and the first $1$ on the right-hand side is at $m=0$. So $k=0$, $u(\delta x)=u(y)$ and $\delta x=y$. For $g=1$ this argument gives $x=y$, so $\theta$ is injective.
:::

:::{prf:theorem} Section 1 of {cite}`DoughertyJacksonKechris1994`
:label: thm-cuc-not-hyperfinite

Eventual equality is strictly below the shift of $F_2$: there is an injective Borel reduction of $E_0$ to $E_\infty$, and $E_\infty$ is not Borel reducible to $E_0$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.exists_reduction_eventuallyEq_freeGroup_shift`](https://github.com/eulogica/PaperFormalizerToolkit/blob/d278e8f2ee7fda2ce0e7f05938f673266668f329/Toolkit/Foundations/Topology/FreeGroupShiftComplexity.lean#L375-L407); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.not_exists_reduction_freeGroup_shift_eventuallyEq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/d278e8f2ee7fda2ce0e7f05938f673266668f329/Toolkit/Foundations/Topology/FreeGroupShiftComplexity.lean#L356-L371).
:::

:::{prf:proof}

The first part is a case of {prf:ref}`thm-cuc-universal`. For the second part let $K$ be the compact group of all functions $F_2\to\mathbb{Z}/3$ with the shift action and the Haar probability measure $\mu$, which is invariant. If $g\neq1$, then $g$ has infinite order, and the functions that are constant on the cosets of the infinite cyclic group $\langle g\rangle$ form a null set. So almost every point of $K$ has a trivial stabiliser. By {prf:ref}`thm-cuc-universal` it suffices to show that the orbit relation $E$ on $K$ is not reducible to $E_0$.

Suppose that $k\colon K\to2^{\mathbb{N}}$ is a Borel reduction. For $n\in\mathbb{N}$ let $t_n(x)$ be the sequence of the terms of $k(x)$ with index at least $n$. If $t_n(x)=t_n(y)$, then $x\mathrel{E}y$, so the set of all $(t,x)$ with $t_n(x)=t$ has countable sections. By {prf:ref}`thm-cuc-lusin-novikov` there is a Borel map $\sigma_n\colon K\to K$ such that $\sigma_n(x)$ is in the orbit of $x$ and depends only on $t_n(x)$. Let $\gamma_n(x)\in F_2$ with $\gamma_n(x)x=\sigma_n(x)$, chosen in a Borel way. Let $g\in F_2$. For every $x$ we have $k(gx)\mathrel{E_0}k(x)$, so $\sigma_n(gx)=\sigma_n(x)$ for all large $n$. For almost every $x$ it follows that

$$
\gamma_n(gx)\,g=\gamma_n(x)\qquad\text{for all large }n.
$$

Let $\nu_n(S)=\mu(\{x:\gamma_n(x)\in S\})$ for $S\subseteq F_2$. As $\mu$ is invariant, $\nu_n(S)-\nu_n(Sg^{-1})\to0$ for every $S\subseteq F_2$ and $g\in F_2$.

Let $W_a$ be the set of all elements of $F_2$ whose reduced word does not end with $a$ or $a^{-1}$. The sets $W_a$, $W_aa$ and $W_aa^2$ are pairwise disjoint, so $\limsup_n\nu_n(W_a)\leq\frac13$. The same is true for the set $W_b$ defined with $b$. But $W_a\cup W_b=F_2$, and $1\leq\nu_n(W_a)+\nu_n(W_b)$ for all $n$, a contradiction.
:::

(sec-cuc-becker-kechris)=
## The theorems of Becker and Kechris

:::{prf:theorem} Becker–Kechris, Theorem 3.4.5 of {cite}`BeckerKechris1996`
:label: thm-cuc-e0-embedding

Let a group $G$ act by homeomorphisms on a Polish space $X$. Suppose that there is a dense orbit and that the orbit relation $E$ is a meagre subset of $X\times X$. Then there is a continuous injective map $f\colon2^{\mathbb{N}}\to X$ such that $x\mathrel{E_0}y$ if and only if $f(x)\mathrel{E}f(y)$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.exists_continuous_embedding_eventuallyEq_orbit`](https://github.com/eulogica/PaperFormalizerToolkit/blob/d278e8f2ee7fda2ce0e7f05938f673266668f329/Toolkit/Foundations/Topology/EventualEqualityEmbedding.lean#L149-L296).
:::

:::{prf:proof}

The diagonal is closed and contained in the meagre set $E$, so it is nowhere dense. Hence there are closed nowhere dense sets $F_0\subseteq F_1\subseteq\cdots$ that contain the diagonal and whose union contains $E$. Fix a complete metric on $X$.

We construct nonempty open sets $V_n$ and $\gamma_n\in G$. Let $V_0=X$. Suppose that $V_n$ and $\gamma_0,\dots,\gamma_{n-1}$ are given, and let $P_n$ be the finite set of all products $\gamma_0^{i_0}\cdots\gamma_{n-1}^{i_{n-1}}$ with $i_k\in\{0,1\}$. The set of all $(x,y)\in V_n\times V_n$ with $(px,qy)\notin F_n$ and $(qy,px)\notin F_n$ for all $p,q\in P_n$ is open, and it is dense in $V_n\times V_n$, because the maps $(x,y)\mapsto(px,qy)$ are homeomorphisms. As there is a dense orbit, $E$ is dense in $X\times X$. So there are $x\in V_n$ and $\gamma_n\in G$ such that $(x,\gamma_nx)$ is in this set. Let $V_{n+1}$ be a small open neighbourhood of $x$ such that

- (i) $\overline{V_{n+1}}\subseteq V_n$ and $\gamma_n\overline{V_{n+1}}\subseteq V_n$,

- (ii) the sets $pV_{n+1}$ and $p\gamma_nV_{n+1}$ for $p\in P_n$ have diameter at most $2^{-n}$, and

- (iii) $pV_{n+1}\times q\gamma_nV_{n+1}$ and $q\gamma_nV_{n+1}\times pV_{n+1}$ are disjoint from $F_n$ for $p,q\in P_n$.

For $x\in2^{\mathbb{N}}$ the closed sets $\gamma_0^{x(0)}\cdots\gamma_{n-1}^{x(n-1)}\overline{V_n}$ are decreasing by (i), and their diameters tend to $0$. Let $f(x)$ be their common point. The map $f$ is continuous.

If $x(n)\neq y(n)$, then $(f(x),f(y))\notin F_n$ by (iii). In particular $f$ is injective, and if this happens for infinitely many $n$, then $(f(x),f(y))\notin E$. If $x(k)=y(k)$ for all $k\geq n$, then $f(x)=pz$ and $f(y)=qz$ with $p,q\in P_n$ and the same point $z$, so $f(x)\mathrel{E}f(y)$.
:::

:::{prf:theorem} Topological realisation, Becker–Kechris, Section 5 of {cite}`BeckerKechris1996`
:label: thm-cuc-realisation

Let a Polish group $G$ act on a standard Borel space $X$ such that the map $G\times X\to X$ is Borel, and let $\mathcal{C}$ be a countable family of Borel subsets of $X$. There is a Polish topology on $X$ with the same Borel sets for which the action is continuous and the sets $A^{\Delta U}$ and $(X\setminus A)^{\Delta U}$ are open for all $A\in\mathcal{C}$ and all open $U\subseteq G$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.exists_polish_topology_of_borel_action`](https://github.com/eulogica/PaperFormalizerToolkit/blob/d278e8f2ee7fda2ce0e7f05938f673266668f329/Toolkit/Foundations/Topology/BeckerKechris.lean#L485-L535).
:::

:::{prf:proof}

Let $\mathcal{V}$ be a countable basis of $G$ consisting of nonempty sets. For Borel $B$ and open $U$ the set $B^{\Delta U}$ is Borel by {prf:ref}`thm-cuc-montgomery-novikov`.

*A family of sets.* There are a Polish topology $\sigma$ on $X$ with the given Borel sets and a countable basis $\mathcal{F}$ of $\sigma$ with $\mathcal{C}\subseteq\mathcal{F}$ that is closed under complements and under the maps $B\mapsto B^{\Delta V}$ for $V\in\mathcal{V}$. Indeed, countably many Borel sets can be made open by a finer Polish topology with the same Borel sets. So there are Polish topologies $\sigma_0\subseteq\sigma_1\subseteq\cdots$ with countable bases $\mathcal{F}_0\subseteq\mathcal{F}_1\subseteq\cdots$ such that $\mathcal{C}\subseteq\mathcal{F}_0$ and $\mathcal{F}_{n+1}$ contains the complements and the transforms of the members of $\mathcal{F}_n$. The topology $\sigma$ generated by all $\sigma_n$ is Polish, since the diagonal is closed in the product of the spaces $(X,\sigma_n)$, and $\mathcal{F}=\bigcup_n\mathcal{F}_n$ is a basis of it.

Let $\tau$ be the topology generated by the sets $B^{\Delta V}$ with $B\in\mathcal{F}$ and $V\in\mathcal{V}$. It is second countable and coarser than $\sigma$. For $B\in\mathcal{F}$ and every open $U\subseteq G$ the set $B^{\Delta U}$ is $\tau$-open, being the union of the sets $B^{\Delta V}$ for $V\subseteq U$.

*Continuity.* Let $g_0^{-1}x_0\in B^{\Delta U}$. This means that $\{k\in Ug_0^{-1}:kx_0\in B\}$ is not meagre. The set $Ug_0^{-1}$ is the union of countably many $V\in\mathcal{V}$ for which there is a neighbourhood $O_V$ of $g_0$ with $VO_V\subseteq U$. So $x_0\in B^{\Delta V}$ for one of them, and $g^{-1}B^{\Delta V}\subseteq B^{\Delta U}$ for $g\in O_V$. Hence the map $(g,x)\mapsto g^{-1}x$ is continuous from $G\times(X,\tau)$ to $(X,\tau)$. As $B^{\Delta V}\in\mathcal{F}$, it is also continuous from $G\times(X,\sigma)$ to $(X,\tau)$.

*The topology $\tau$ is metrisable.* Let $y\in B^{\Delta U}$ with $B\in\mathcal{F}$ and $U\in\mathcal{V}$. By the Baire property there is a nonempty open $W\subseteq U$ such that $\{g\in W:gy\notin B\}$ is meagre. Let $u\in W$. There are sets $V,V_1,U_1\in\mathcal{V}$ with $1\in V$, $u\in U_1\cap V_1$, $V_1\subseteq U$, $VU_1\subseteq W$ and $V_1U_1^{-1}\subseteq V$. Let $D=X\setminus(X\setminus B)^{\Delta V}$, a member of $\mathcal{F}$. It consists of the points $x$ for which $\{k\in V:kx\notin B\}$ is meagre. For $g\in U_1$ we have $gy\in D$, because $VU_1\subseteq W$, so $y\in D^{\Delta U_1}$. If $x\in D^{\Delta U_1}$, then $gx\in D$ for some $g\in U_1$, and $\{h\in V_1:hx\notin B\}$ is meagre, because $V_1g^{-1}\subseteq V$. So $x\notin(X\setminus B)^{\Delta V_1}$. On the other hand, if $x\notin B^{\Delta U}$, then $x\in(X\setminus B)^{\Delta V_1}$, because $V_1\subseteq U$ is not meagre. Therefore $D^{\Delta U_1}$ and $(X\setminus B)^{\Delta V_1}$ are disjoint open neighbourhoods of $y$ and of $X\setminus B^{\Delta U}$. This shows that $\tau$ is regular.

Let $x$ and $y$ be points that belong to the same $\tau$-open sets. For $B\in\mathcal{F}$ the set $\{g:gx\in B,\ gy\notin B\}$ is meagre. Otherwise it would be comeagre in some $V\in\mathcal{V}$, which implies $x\in B^{\Delta V}$ and $y\notin B^{\Delta V}$. So there is $g\in G$ such that $gx\in B$ implies $gy\in B$ for all $B\in\mathcal{F}$. As $\mathcal{F}$ is a basis of the Hausdorff topology $\sigma$, $gx=gy$ and $x=y$. By Urysohn's theorem $\tau$ is metrisable.

*It is Polish.* Let $P$ be the set of all $(g,x)\in G\times(X,\sigma)$ such that $g\in U$ and $x\in B$ imply $g^{-1}x\in B^{\Delta U}$ for all $U\in\mathcal{V}$ and $B\in\mathcal{F}$. Each of these countably many conditions defines the union of a closed and an open set, so $P$ is a $G_\delta$ set, and it is Polish. For $y\in X$ the set of all $g$ with $(g,gy)\notin P$ is contained in the union of the sets $\{g\in U:gy\in B\}$ over the pairs $(U,B)$ with $y\notin B^{\Delta U}$, so it is meagre. Consequently, for every nonmeagre $S\subseteq G$ there is $g\in S$ with $(g,gy)\in P$. In particular, the continuous map $\alpha(g,x)=g^{-1}x$ maps $P$ onto $X$. It is an open map from $P$ to $(X,\tau)$: if $(g_0,x_0)\in P$, $g_0\in U\in\mathcal{V}$ and $x_0\in B\in\mathcal{F}$, then $\alpha(g_0,x_0)\in B^{\Delta U}$, and for every $y\in B^{\Delta U}$ there is $g\in U$ with $gy\in B$ and $(g,gy)\in P$, so that $y=\alpha(g,gy)$. By {prf:ref}`thm-cuc-open-image` $\tau$ is Polish.

*Borel sets.* All $\tau$-open sets are Borel subsets of $X$. By {prf:ref}`thm-bgt-lusin-souslin` two standard Borel structures on $X$ are equal if one contains the other. So $\tau$ has the given Borel sets.
:::

:::{prf:corollary}
:label: cor-cuc-invariant-clopen

Let $X$ be a Polish $G$-space for a Polish group $G$ and $\mathcal{J}$ a countable family of invariant Borel subsets of $X$. There is a finer Polish topology on $X$ for which the action is continuous and the members of $\mathcal{J}$ are open and closed.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.exists_finer_polish_topology_isClopen`](https://github.com/eulogica/PaperFormalizerToolkit/blob/d278e8f2ee7fda2ce0e7f05938f673266668f329/Toolkit/Foundations/Topology/BeckerKechris.lean#L540-L586).
:::

:::{prf:proof}

Apply {prf:ref}`thm-cuc-realisation` to the union of $\mathcal{J}$ and a countable basis of $X$. If $A$ is invariant, then $A^{\Delta G}=A$ and $(X\setminus A)^{\Delta G}=X\setminus A$, so $A$ is open and closed. Let $O$ be open in the original topology and $x\in O$. There are an open $U\subseteq G$ with $1\in U$ and a basic open $V\subseteq X$ with $x\in V$ and $U^{-1}V\subseteq O$. Then $x\in V^{\Delta U}\subseteq O$. So $O$ is open in the new topology.
:::

% formalisation-note
Every theorem and lemma of this entry is proved in Lean in the PaperFormalizer toolkit ([commit `d278e8f`](https://github.com/eulogica/PaperFormalizerToolkit/tree/d278e8f2ee7fda2ce0e7f05938f673266668f329/Toolkit/Foundations/Topology), Lean 4.33.0 with Mathlib), in the files `CategoryQuantifier`, `PolishOpenImage`, `LusinNovikov`, `IdealUniformization`, `FeldmanMoore`, `FreeGroupShift`, `FreeGroupShiftComplexity`, `EventualEqualityEmbedding` and `BeckerKechris` of `Toolkit/Foundations/Topology` and `IsometryGroupPolish` of `Toolkit/Foundations/Operator`. {prf:ref}`thm-cuc-kuratowski-ulam` and {prf:ref}`thm-cuc-g0` are taken from the library Tau Ceti, whose files are copied to `Toolkit/Foundations/External/TauCeti` with their licence. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The proofs replace axioms of earlier versions of the formalisations of {cite}`LupiniDixmierSpectra2026` and {cite}`LupiniPolishSubgroupsArXiv2026`.
