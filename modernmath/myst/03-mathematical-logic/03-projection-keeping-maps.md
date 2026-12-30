---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-pkm-projection-keeping)=
# Projection-keeping maps of powers of the Cantor space

A perfect subset of the Cantor space $2^{\mathbb{N}}$ is the range of a continuous injective map of $2^{\mathbb{N}}$ to itself. For powers $(2^{\mathbb{N}})^I$ with a partially ordered set $I$ of coordinates, Kanovei {cite}`Kanovei1999` studied the *iterated perfect sets*. They are the ranges of the continuous injective maps that respect, in both directions, the agreement of points on the sets $\{j:j\leq i\}$. Such maps are called projection-keeping. For a countable ordinal $I$ they describe the conditions of the iteration of Sacks forcing {cite}`BaumgartnerLaver1979`, and they are the basis of the Covering Property Axiom of Ciesielski and Pawlikowski {cite}`CiesielskiPawlikowski2004`.

This entry develops the theory of projection-keeping maps without forcing. Its main tools are two constructions. A map can be changed inside one cell of the power, and countably many changes in finer and finer cells can be combined in a limit. The main results are a uniformisation theorem and a Ramsey theorem for analytic sets, and a canonical form for equivalence relations that are countable unions of closed sets.

This entry contains:

- [](#sec-pkm-basic): cells and pasting ({prf:ref}`lem-pkm-basic` and {prf:ref}`lem-pkm-pasting`);

- [](#sec-pkm-fusion): fusion ({prf:ref}`thm-pkm-fusion`);

- [](#sec-pkm-analytic): uniformisation and the Ramsey property ({prf:ref}`thm-pkm-uniformisation` and {prf:ref}`thm-pkm-ramsey`);

- [](#sec-pkm-canonical): canonical forms of equivalence relations ({prf:ref}`thm-pkm-canonical` and {prf:ref}`cor-pkm-transversal`);

- [](#sec-pkm-restriction): restriction to a lower set of coordinates ({prf:ref}`lem-pkm-restriction` and {prf:ref}`lem-pkm-root`).

Throughout, $C=2^{\mathbb{N}}$ is the Cantor space and $I$ is a partially ordered set. The points of $C^I$ are written $u=(u(i))_{i\in I}$ with $u(i)\in C$. A subset $A$ of $I$ is a *lower set* if $j\leq i\in A$ implies $j\in A$. Two points $u$ and $v$ *agree on* $A$ if $u(i)=v(i)$ for all $i\in A$. For $x\in C$ let $x|n=(x(0),\dots,x(n-1))$.

(sec-pkm-basic)=
## Cells and pasting

:::{prf:definition} Projection-keeping maps, {cite}`Kanovei1999`
:label: def-pkm-map

A map $p\colon C^I\to C^I$ is *projection-keeping* if it is continuous and for all $u,v\in C^I$ and $i\in I$ the points $p(u)$ and $p(v)$ agree on $\{j:j\leq i\}$ if and only if $u$ and $v$ agree on this set. A *refinement* of $p$ is a map $p\circ q$ with a projection-keeping map $q$.

For a finite set $F\subseteq I$ and $n\in\mathbb{N}$ the *$(F,n)$-cell* of $u\in C^I$ is the set

$$
[u]_{F,n}=\{v\in C^I:v(i)|n=u(i)|n\text{ for all }i\in F\}.
$$

A projection-keeping map $q$ *keeps the $(F,n)$-cells* if $q(u)\in[u]_{F,n}$ for all $u$. The *insertion* $\iota_{F,n}^s$ for a point $s$ maps $u$ to the point whose coordinate at $i\in F$ is $s(i)|n$ followed by $u(i)$, and whose other coordinates are those of $u$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeeping.lean#L112-L118); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.SameCell`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeeping.lean#L43-L44); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.Keeps`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeeping.lean#L281-L281); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.insert`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeeping.lean#L208-L210).
:::

The cells for all $(F,n)$ form a basis of the topology of $C^I$. For fixed $(F,n)$ there are finitely many cells, they are open and closed, and they form a partition. If $\phi_i\colon C\to C$ is continuous and injective for every $i\in I$, then $u\mapsto(\phi_i(u(i)))_i$ is projection-keeping. In particular the insertion $\iota_{F,n}^s$ is projection-keeping, and its range is the cell $[s]_{F,n}$. If $I=\{0,1\}$ with $0<1$, then the projection-keeping maps are the continuous maps of the form $(x,y)\mapsto(p_0(x),p_1(x,y))$ for which $p_0$ and all maps $p_1(x,\cdot)$ are injective.

:::{prf:lemma}
:label: lem-pkm-basic

Let $p$ and $q$ be projection-keeping maps of $C^I$.

- (a) The map $p$ is injective, and $p\circ q$ is projection-keeping. If $A\subseteq I$ is a lower set, then $p(u)$ and $p(v)$ agree on $A$ if and only if $u$ and $v$ agree on $A$.

- (b) If the range of $p$ is contained in the cell $[s]_{F,n}$, then $p=\iota_{F,n}^s\circ m$ for a projection-keeping map $m$.

- (c) If $q$ keeps the $(F,n)$-cells, then for every $s$ there is a projection-keeping map $m$ with $q\circ\iota_{F,n}^s=\iota_{F,n}^s\circ m$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.agree_on_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeeping.lean#L145-L148); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.injective`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeeping.lean#L141-L142); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.exists_eq_insert_comp`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeeping.lean#L270-L276); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.Keeps.exists_comp_insert`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeeping.lean#L292-L295).
:::

:::{prf:proof}

(a) A lower set is the union of the sets $\{j:j\leq i\}$ for its elements $i$. This gives the last statement, and for $A=I$ it says that $p$ is injective. The composition satisfies the definition.

(b) Let $\sigma\colon C^I\to C^I$ delete the first $n$ bits of the coordinates in $F$. Then $\iota_{F,n}^s(\sigma(w))=w$ for all $w\in[s]_{F,n}$, so $p=\iota_{F,n}^s\circ m$ with $m=\sigma\circ p$. The map $m$ is continuous. Since the points $p(u)$ have the same first $n$ bits at the coordinates in $F$, the points $m(u)$ and $m(v)$ agree at $i$ if and only if $p(u)$ and $p(v)$ do. So $m$ is projection-keeping.

(c) The range of $q\circ\iota_{F,n}^s$ is contained in $[s]_{F,n}$, and (b) applies.
:::

:::{prf:lemma} Pasting
:label: lem-pkm-pasting

Let $m$ be a projection-keeping map of $C^I$, let $F\subseteq I$ be finite, $n\in\mathbb{N}$ and $s\in C^I$. There is a projection-keeping map $q$ that keeps the $(F,n)$-cells and satisfies $q\circ\iota_{F,n}^s=\iota_{F,n}^s\circ m$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.exists_keeps_cell`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeeping.lean#L470-L475).
:::

:::{prf:proof}

Let $g=\iota_{F,n}^s\circ m$, and let $\sigma$ be as in the proof of {prf:ref}`lem-pkm-basic`. For $u\in C^I$ let $T_u$ be the set of all $i\in I$ such that $u(j)|n=s(j)|n$ for all $j\in F$ with $j\leq i$. This is a lower set. Let $q(u)(i)=g(\sigma(u))(i)$ if $i\in T_u$, and $q(u)(i)=u(i)$ otherwise. For a fixed $i$ the condition $i\in T_u$ defines an open and closed set of points $u$, so $q$ is continuous. If $u\in[s]_{F,n}$, then $T_u=I$, hence $q(u)=g(\sigma(u))$. This gives the equation. The map $q$ keeps the $(F,n)$-cells, because for $i\in F\cap T_u$ the first $n$ bits of $u(i)$ and of $g(\sigma(u))(i)$ are those of $s(i)$.

Let $u$ and $v$ agree on $\{j:j\leq i\}$. For $j\leq i$ we have $j\in T_u$ if and only if $j\in T_v$. As $g$ is projection-keeping, $q(u)$ and $q(v)$ agree on $\{j:j\leq i\}$. Conversely, let $q(u)$ and $q(v)$ agree on $\{j:j\leq i\}$. As $q$ keeps the cells, $u(j)|n=v(j)|n$ for all $j\in F$ with $j\leq i$. So for $j\leq i$ we have $j\in T_u$ if and only if $j\in T_v$. If $j\notin T_u$, then $u(j)=q(u)(j)=q(v)(j)=v(j)$. If $j\in T_u$, then $g(\sigma(u))$ and $g(\sigma(v))$ agree on $\{l:l\leq j\}$, so $\sigma(u)$ and $\sigma(v)$ do. As $u(j)$ and $v(j)$ have the same first $n$ bits if $j\in F$, it follows that $u(j)=v(j)$.
:::

:::{prf:lemma} Finitely many requirements
:label: lem-pkm-finite

Let $Q_1,\dots,Q_r$ be properties of projection-keeping maps that keep the $(F,n)$-cells. Suppose that for each $a$ the property $Q_a$ passes from $q$ to $q\circ q'$, and for each $q$ there is $q'$ such that $q\circ q'$ has the property $Q_a$, where $q$ and $q'$ keep the $(F,n)$-cells. Then some map that keeps the $(F,n)$-cells has all the properties.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.exists_keeps_forall`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeeping.lean#L424-L429); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Toolkit.Foundations.Topology.ProjectionKeeping.exists_keeps_forall_of_closed`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeeping.lean#L401-L419).
:::

:::{prf:proof}

Maps that keep the $(F,n)$-cells are closed under composition. Start with the identity and compose successively with maps $q_1',\dots,q_r'$, where $q_a'$ achieves the property $Q_a$ for the map that has been constructed before.
:::

Usually there is one requirement for each $(F,n)$-cell or for each pair of them. By {prf:ref}`lem-pkm-pasting` a requirement on the values on one cell can be achieved by a map that keeps the cells if it can be achieved by a refinement.

(sec-pkm-fusion)=
## Fusion

:::{prf:theorem} Fusion
:label: thm-pkm-fusion

Let $A$ be a subset of $I$, and let $E_0\subseteq E_1\subseteq\cdots$ be finite subsets of $I$ whose union contains $A$. Let $F_0\subseteq F_1\subseteq\cdots$ be finite subsets of $I$ with $E_k\subseteq F_k$, and $n_0\leq n_1\leq\cdots$ natural numbers with $k\leq n_k$. Let $p_k$ and $q_k$ be projection-keeping maps such that, for all $k$,

- (i) $p_{k+1}=p_k\circ q_k$, and $q_k$ keeps the $(F_k,n_k)$-cells;

- (ii) if $u$ and $v$ are in the same $(F_k,n_k)$-cell, then $p_k(u)$ and $p_k(v)$ are in the same $(E_k,k)$-cell;

- (iii) $p_k(u)(i)=u(i)$ for all $u$ and all $i\notin A$.

Then the maps $p_k$ converge pointwise to a projection-keeping map $P$ with $P(u)(i)=u(i)$ for $i\notin A$, and for every $k$ there is a projection-keeping map $r_k$ that keeps the $(F_k,n_k)$-cells and satisfies $P=p_k\circ r_k$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.exists_limit_of_support`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeeping.lean#L487-L575); Related declaration in the PaperFormalizer toolkit: [`Toolkit.Foundations.Topology.ProjectionKeeping.exists_fusion`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeeping.lean#L602-L651).
:::

:::{prf:proof}

For $k\leq m$ we have $p_m=p_k\circ t$ with a map $t$ that keeps the $(F_k,n_k)$-cells. By (ii), $p_m(u)$ and $p_k(u)$ are in the same $(E_k,k)$-cell. Together with (iii) this shows that $P(u)=\lim_kp_k(u)$ exists, that $P(u)$ and $p_k(u)$ are in the same $(E_k,k)$-cell, and that every bit of $P(u)$ is a continuous function of $u$. So $P$ is continuous.

Let $k$ and $u$ be given. The set $p_k([u]_{F_k,n_k})$ is compact, and it contains $p_m(u)$ for all $m\geq k$. Hence it contains $P(u)$. As $p_k$ is injective, there is exactly one point $r_k(u)$ with $p_k(r_k(u))=P(u)$, and it belongs to $[u]_{F_k,n_k}$. The map $p_k$ is a homeomorphism onto its range, so $r_k$ is continuous.

If $u$ and $v$ agree on $\{j:j\leq i\}$, then so do $p_k(u)$ and $p_k(v)$ for all $k$, and so do the limits. Conversely, let $P(u)$ and $P(v)$ agree on $\{j:j\leq i\}$, and let $j\leq i$. If $j\notin A$, then $u(j)=P(u)(j)=P(v)(j)=v(j)$. Let $j\in A$ and $l\in\mathbb{N}$, and choose $k>l$ with $j\in E_k$. Since $p_k$ is projection-keeping, $r_k(u)$ and $r_k(v)$ agree on $\{j':j'\leq i\}$. As $j\in F_k$ and $l<n_k$, the point $u(j)$ has the same $l$-th bit as $r_k(u)(j)=r_k(v)(j)$, and so has $v(j)$. So $u(j)=v(j)$, and $P$ is projection-keeping. The equation $P=p_k\circ r_k$ implies that $r_k$ is projection-keeping too.
:::

If $I$ is countable, one can take $A=I$, and then the conditions are easy to fulfil. Fix finite sets $E_k$ that exhaust $I$. When $p_k$ is constructed, it is uniformly continuous, so there are $F_k$ and $n_k$ with (ii), and they can be taken as large as one likes. Then $q_k$ is chosen. Thus in a construction by recursion it suffices to describe how $q_k$ is found for given $p_k$, $F_k$ and $n_k$. This is called a *fusion*.

:::{prf:corollary}
:label: cor-pkm-ideal

Let $I$ be countable, and let $N_0,N_1,\dots$ be subsets of $C^I$. Suppose that for each $k$ every projection-keeping map has a refinement whose range is disjoint from $N_k$. Then every projection-keeping map has a refinement whose range is disjoint from $\bigcup_kN_k$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.exists_forall_notMem_of_forall`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingAnalytic.lean#L47-L68).
:::

:::{prf:proof}

Let $p_0$ be the given map. By {prf:ref}`lem-pkm-pasting` and {prf:ref}`lem-pkm-finite`, applied to one requirement for each $(F_k,n_k)$-cell, there is a map $q_k$ that keeps the $(F_k,n_k)$-cells such that the range of $p_k\circ q_k$ is disjoint from $N_k$. The limit $P$ of {prf:ref}`thm-pkm-fusion` is a refinement of $p_0$ and of all maps $p_{k+1}=p_k\circ q_k$.
:::

(sec-pkm-analytic)=
## Analytic sets

:::{prf:theorem} Continuous uniformisation
:label: thm-pkm-uniformisation

Let $I$ be countable, $Z$ a topological space and $B$ an analytic subset of $C^I\times Z$, that is, the empty set or the image of a continuous map from $\mathbb{N}^{\mathbb{N}}$. For every projection-keeping map $p$ there is a projection-keeping map $q$ such that either $(p(q(u)),z)\notin B$ for all $u\in C^I$ and $z\in Z$, or there is a continuous map $\zeta\colon C^I\to Z$ with $(p(q(u)),\zeta(u))\in B$ for all $u\in C^I$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.exists_forall_notMem_or_uniformization`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingAnalytic.lean#L184-L196); Related declaration in the PaperFormalizer toolkit: [`Toolkit.Foundations.Topology.ProjectionKeeping.exists_forall_ne_or_section`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingAnalytic.lean#L103-L176).
:::

:::{prf:proof}

We may assume that $B$ is the image of a continuous map $(\beta,\gamma)$ from $\mathbb{N}^{\mathbb{N}}$ to $C^I\times Z$. It suffices to find $q$ such that the range of $p\circ q$ is disjoint from the range of $\beta$, or there is a continuous map $\eta\colon C^I\to\mathbb{N}^{\mathbb{N}}$ with $\beta\circ\eta=p\circ q$. In the second case let $\zeta=\gamma\circ\eta$.

For a finite sequence $\sigma$ of natural numbers let $\beta[\sigma]$ be the image under $\beta$ of the set of all extensions of $\sigma$ in $\mathbb{N}^{\mathbb{N}}$. We say that a projection-keeping map $p'$ *accepts* $\sigma$ if the range of each refinement of $p'$ meets $\beta[\sigma]$. Then all refinements of $p'$ accept $\sigma$. If $p'$ accepts $\sigma$, then some refinement of $p'$ accepts $\sigma d$ for some $d\in\mathbb{N}$. Otherwise for every $d$ each refinement of $p'$ has a refinement whose range is disjoint from $\beta[\sigma d]$. By {prf:ref}`cor-pkm-ideal`, applied to the preimages of these sets under $p'$, there is a refinement of $p'$ whose range is disjoint from $\bigcup_d\beta[\sigma d]=\beta[\sigma]$, a contradiction.

If $p$ does not accept the empty sequence, there is $q$ with the first property. Suppose that $p$ accepts it. We construct a fusion with $p_0=p$ and assign to each $(F_k,n_k)$-cell a sequence $\sigma$ of length $k$ such that $p_k\circ\iota_{F_k,n_k}^s$ accepts $\sigma$ for the points $s$ of the cell. By the preceding paragraph and {prf:ref}`lem-pkm-pasting` and {prf:ref}`lem-pkm-finite` there are a map $q_k$ that keeps the $(F_k,n_k)$-cells and numbers $d$ such that $p_k\circ q_k\circ\iota_{F_k,n_k}^s$ accepts $\sigma d$, for each of the finitely many cells. The $(F_{k+1},n_{k+1})$-cells are contained in the $(F_k,n_k)$-cells, and we assign to each of them the sequence $\sigma d$ of the larger cell. By {prf:ref}`lem-pkm-basic`(b) it is accepted there.

Let $P=p_k\circ r_k$ be the limit, and let $\eta(u)\in\mathbb{N}^{\mathbb{N}}$ be the common extension of the sequences that are assigned to the cells $[u]_{F_k,n_k}$. Then $\eta$ is continuous. For every $k$ the range of $p_k\circ\iota_{F_k,n_k}^u$ meets $\beta[\eta(u)|k]$. So there are $w_k\in\mathbb{N}^{\mathbb{N}}$ with $w_k|k=\eta(u)|k$ and $v_k\in[u]_{F_k,n_k}$ with $\beta(w_k)=p_k(v_k)$. This point is in the same $(E_k,k)$-cell as $p_k(r_k(u))=P(u)$, because $r_k(u)\in[u]_{F_k,n_k}$. For $k\to\infty$ we obtain $\beta(\eta(u))=P(u)$. As $P$ is a refinement of $p$, this proves the claim.
:::

:::{prf:theorem} The Ramsey property
:label: thm-pkm-ramsey

Let $I$ be countable and $N\subseteq C^I$ analytic. Every projection-keeping map has a refinement whose range is contained in $N$ or disjoint from $N$. In particular, if the range of every refinement of $p$ meets $N$, then the range of some refinement is contained in $N$. If the range of every refinement of $p$ meets the complement of $N$, then the range of some refinement is disjoint from $N$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.exists_forall_notMem_or_forall_mem`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingAnalytic.lean#L201-L209); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.exists_forall_mem_of_forall_exists`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingAnalytic.lean#L213-L219); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.exists_forall_notMem_of_forall_exists`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingAnalytic.lean#L223-L229).
:::

:::{prf:proof}

Apply {prf:ref}`thm-pkm-uniformisation` to a space $Z$ with one point and $B=N\times Z$.
:::

For $I$ with one element the theorem says that for each analytic set $N\subseteq2^{\mathbb{N}}$ every perfect set has a perfect subset that is contained in $N$ or disjoint from $N$.

(sec-pkm-canonical)=
## Canonical forms of equivalence relations

:::{prf:definition}
:label: def-pkm-finitely-cut

A partially ordered set $I$ is *finitely cut* if for every lower set $A\subseteq I$ there is a finite set $B\subseteq I\setminus A$ such that every element of $I\setminus A$ is $\geq b$ for some $b\in B$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.FinitelyCut`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingCanonization.lean#L37-L38).
:::

:::{prf:lemma}
:label: lem-pkm-finitely-cut

Well-ordered sets are finitely cut. If $I$ and $J$ are finitely cut, then so are the disjoint sum of $I$ and $J$ and the set $I\cup\{\bot\}$ with a new least element $\bot$. If $I$ is finitely cut, then every nonempty set of lower sets of $I$ has a minimal element for inclusion.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.finitelyCut_of_linearOrder`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingCanonization.lean#L41-L49); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.FinitelyCut.sum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingCanonization.lean#L52-L70); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.FinitelyCut.withBot`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingCanonization.lean#L73-L87); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.FinitelyCut.wellFounded`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingCanonization.lean#L90-L108).
:::

:::{prf:proof}

In a well-ordered set let $B$ consist of the least element of $I\setminus A$, if there is one. For a disjoint sum take the union of the sets for the two parts. For $I\cup\{\bot\}$ take $B=\{\bot\}$ if $\bot\notin A$, and the set for $A\setminus\{\bot\}$ otherwise. For the last statement let $A_0\supsetneq A_1\supsetneq\cdots$ be lower sets, let $A$ be their intersection and $B$ the finite set for $A$. There is $n$ with $B\cap A_n=\emptyset$. Every element of $A_n\setminus A$ is $\geq b$ for some $b\in B$, so $b\in A_n$, a contradiction. Hence $A_n=A$, which is impossible.
:::

:::{prf:lemma}
:label: lem-pkm-cell

Let $I$ be finitely cut, and let $R$ be an equivalence relation on $C^I$ with the following property. If $u\mathrel{R}v$, and $\Delta(u,v)$ is the largest lower set on which $u$ and $v$ agree, then there are $F$ and $n$ such that $u'\mathrel{R}v'$ for all $u'\in[u]_{F,n}$ and $v'\in[v]_{F,n}$ that agree on $\Delta(u,v)$. Then there are a lower set $A$ and a cell $[s]_{F,n}$ such that two points of the cell are $R$-related if and only if they agree on $A$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.exists_canonical_cell`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingCanonization.lean#L120-L174).
:::

:::{prf:proof}

Call a lower set $A$ *good* if there are $F$, $n$ and points $s,t$ with $s(i)|n=t(i)|n$ for $i\in A\cap F$ such that $u\mathrel{R}v$ for all $u\in[s]_{F,n}$ and $v\in[t]_{F,n}$ that agree on $A$. The set $I$ is good, because $R$ is reflexive. By {prf:ref}`lem-pkm-finitely-cut` there is a minimal good set $A$, with $F,n,s,t$ say.

Let $u,v\in[s]_{F,n}$ agree on $A$. Let $w$ agree with $u$ on $A$ and with $t$ on $I\setminus A$. Then $w\in[t]_{F,n}$, and $u\mathrel{R}w$ and $v\mathrel{R}w$. So $u\mathrel{R}v$.

Conversely, let $u,v\in[s]_{F,n}$ with $u\mathrel{R}v$, and let $\Delta=\Delta(u,v)$. We show that $A\cap\Delta$ is good. By minimality this implies $A\subseteq\Delta$, as desired. Let $F_1$ and $n_1$ be as in the hypothesis for $u$ and $v$, let $F_2=F\cup F_1$ and $n_2=\max(n,n_1)$, and let $u'\in[u]_{F_2,n_2}$ and $v'\in[v]_{F_2,n_2}$ agree on $A\cap\Delta$. Let $w$ agree with $u'$ on $A$ and on $I\setminus(A\cup\Delta)$, and with $v'$ on $\Delta\setminus A$. As $u$ and $v$ agree on $\Delta$, we have $w\in[u]_{F_2,n_2}$. The points $u'$ and $w$ are in $[s]_{F,n}$ and agree on $A$, so $u'\mathrel{R}w$. The points $w$ and $v'$ agree on $\Delta$, so $w\mathrel{R}v'$ by the hypothesis. Hence $u'\mathrel{R}v'$.
:::

:::{prf:lemma} Deciding a closed set
:label: lem-pkm-decide

Let $Y$ be a topological space, $D\subseteq Y\times Y$ closed, $G\colon C^I\to Y$ continuous, and let $s,t\in C^I$, $F$ and $n$ be given. Let $\Delta$ be the set of all $i\in I$ such that $s(j)|n=t(j)|n$ for all $j\in F$ with $j\leq i$. There is a projection-keeping map $q$ that keeps the $(F,n)$-cells such that one of the following holds.

- (a) $(G(q(u)),G(q(v)))\notin D$ for all $u\in[s]_{F,n}$ and $v\in[t]_{F,n}$.

- (b) $(G(q(u)),G(q(v)))\in D$ for all $u\in[s]_{F,n}$ and $v\in[t]_{F,n}$ that agree on $\Delta$.

The properties (a) and (b) pass from $q$ to $q\circ q'$ if $q'$ keeps the $(F,n)$-cells.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.Decides`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingCanonization.lean#L183-L187); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.exists_keeps_decides`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingCanonization.lean#L210-L258).
:::

:::{prf:proof}

The last statement holds because $\Delta$ is a lower set. If (b) holds for the identity, there is nothing to prove. Otherwise there are $x\in[s]_{F,n}$ and $y\in[t]_{F,n}$ that agree on $\Delta$ with $(G(x),G(y))\notin D$. As $D$ is closed, there are $F'\supseteq F$ and $n'\geq n$ such that $(G(x'),G(y'))\notin D$ for all $x'\in[x]_{F',n'}$ and $y'\in[y]_{F',n'}$. Let $q_x$ and $q_y$ be the maps that are constructed in the proof of {prf:ref}`lem-pkm-pasting` for the cells $[s]_{F,n}$ and $[t]_{F,n}$ and for $g=\iota_{F',n'}^x$ and $g=\iota_{F',n'}^y$. They keep the $(F,n)$-cells, $q_x$ maps $[s]_{F,n}$ into $[x]_{F',n'}$, and $q_y$ maps $[t]_{F,n}$ into $[y]_{F',n'}$.

Moreover, $q_x$ maps $[y]_{F',n'}$ into itself. Indeed, let $v\in[y]_{F',n'}$ and $i\in F'$. If $v(j)|n=s(j)|n$ for all $j\in F$ with $j\leq i$, then $i\in\Delta$, and $q_x(v)(i)$ begins with $x(i)|n'=y(i)|n'$. Otherwise $q_x(v)(i)=v(i)$. So for $q=q_x\circ q_y$ we have $q(u)\in[x]_{F',n'}$ and $q(v)\in[y]_{F',n'}$ for all $u\in[s]_{F,n}$ and $v\in[t]_{F,n}$, and (a) holds.
:::

:::{prf:theorem} Canonical form
:label: thm-pkm-canonical

Let $I$ be countable and finitely cut. Let $E$ be an equivalence relation on a topological space $Y$ that is the union of countably many closed subsets of $Y\times Y$, and let $g\colon C^I\to Y$ be continuous. For every projection-keeping map $p$ there are a projection-keeping map $q$ and a lower set $A\subseteq I$ such that for all $u,v\in C^I$

$$
g(p(q(u)))\mathrel{E}g(p(q(v)))\quad\text{if and only if}\quad u\text{ and }v\text{ agree on }A.
$$

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.exists_canonical`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingCanonization.lean#L266-L330).
:::

:::{prf:proof}

Let $E=\bigcup_mD_m$ with closed sets $D_m$. By a fusion that starts with $p_0=p$ and uses {prf:ref}`lem-pkm-decide` and {prf:ref}`lem-pkm-finite`, we obtain $P=p_k\circ r_k$ such that for each $k$, each $m\leq k$ and each pair of $(F_k,n_k)$-cells the map $q_k$ satisfies (a) or (b) of {prf:ref}`lem-pkm-decide` for $G=g\circ p_k$ and $D=D_m$. Let $u\mathrel{R}v$ if $g(P(u))\mathrel{E}g(P(v))$. We verify the hypothesis of {prf:ref}`lem-pkm-cell`.

Let $u\mathrel{R}v$, say $(g(P(u)),g(P(v)))\in D_m$. Let $B$ be a finite set for the lower set $\Delta(u,v)$ as in {prf:ref}`def-pkm-finitely-cut`. For each $b\in B$ there is $j\leq b$ with $u(j)\neq v(j)$. So there is $k\geq m$ such that for each $b\in B$ there is $j\in F_k$ with $j\leq b$ and $u(j)|n_k\neq v(j)|n_k$. For this $k$ let $\Delta$ be the set of {prf:ref}`lem-pkm-decide` for $s=u$, $t=v$ and $(F_k,n_k)$. Then $\Delta\subseteq\Delta(u,v)$, and equality holds because the other inclusion is clear. We have $P=p_k\circ q_k\circ r_{k+1}$, and $r_{k+1}$ keeps the $(F_k,n_k)$-cells. Since $(g(P(u)),g(P(v)))\in D_m$, case (a) is impossible. In case (b), if $u'\in[u]_{F_k,n_k}$ and $v'\in[v]_{F_k,n_k}$ agree on $\Delta(u,v)$, then so do $r_{k+1}(u')$ and $r_{k+1}(v')$, and $(g(P(u')),g(P(v')))\in D_m$. So $u'\mathrel{R}v'$.

{prf:ref}`lem-pkm-cell` gives a lower set $A$ and a cell $[s]_{F,n}$. The map $P\circ\iota_{F,n}^s$ is a refinement $p\circ q$ of $p$ with the required property, by {prf:ref}`lem-pkm-basic`(a).
:::

For Borel equivalence relations and countable ordinals $I$ the theorem is due to Kanovei (Lemma 28 of {cite}`Kanovei1999`), who used forcing over countable models.

:::{prf:corollary} Compact transversals
:label: cor-pkm-transversal

Under the assumptions of {prf:ref}`thm-pkm-canonical` there are a projection-keeping map $q$ and a compact set $K\subseteq Y$ of pairwise $E$-inequivalent points such that for every $u\in C^I$ the point $g(p(q(u)))$ is $E$-equivalent to a point of $K$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.exists_transversal`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingCanonization.lean#L335-L357).
:::

:::{prf:proof}

Let $q$ and $A$ be as in the theorem. Let $Z$ be the closed set of all $u\in C^I$ with $u(i)=0$ for $i\notin A$, and let $K$ be the image of $Z$ under $g\circ p\circ q$. Two points of $Z$ that agree on $A$ are equal. Every point of $C^I$ agrees on $A$ with a point of $Z$.
:::

(sec-pkm-restriction)=
## Restriction to lower sets

:::{prf:lemma}
:label: lem-pkm-restriction

Let $K$ be a partially ordered set and $I\subseteq K$ a lower set. For $u\in C^K$ let $u|I$ be the restriction.

- (a) For every projection-keeping map $q$ of $C^K$ there is exactly one projection-keeping map $q|I$ of $C^I$ with $(q|I)(u|I)=q(u)|I$ for all $u\in C^K$. For every projection-keeping map $m$ of $C^I$ there is a projection-keeping map $q$ of $C^K$ with $q|I=m$.

- (b) Let $I$ be countable, and let $N\subseteq C^I$ be an analytic set that does not contain the range of a projection-keeping map of $C^I$. Every projection-keeping map $p$ of $C^K$ has a refinement $p\circ q$ with $p(q(u))|I\notin N$ for all $u\in C^K$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.restrict`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingRestriction.lean#L53-L60); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.lift`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingRestriction.lean#L71-L100); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.lift_comp`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingRestriction.lean#L102-L105); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.exists_forall_comp_notMem`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingRestriction.lean#L109-L116).
:::

:::{prf:proof}

(a) By {prf:ref}`lem-pkm-basic`(a) the point $q(u)|I$ is determined by $u|I$. It depends continuously on $u|I$, since we can extend a point of $C^I$ by zeros. For $m$ let $q(u)$ be the point that agrees with $m(u|I)$ on $I$ and with $u$ on $K\setminus I$. This is a projection-keeping map, because $\{j\in I:j\leq k\}$ is a lower set of $I$ for every $k\in K$.

(b) The range of every refinement of $p|I$ meets the complement of $N$. By {prf:ref}`thm-pkm-ramsey` there is a projection-keeping map $m$ of $C^I$ such that the range of $(p|I)\circ m$ is disjoint from $N$. Take $q$ with $q|I=m$.
:::

:::{prf:lemma}
:label: lem-pkm-root

Let $I$ have a least element $\bot$. For every projection-keeping map $p$ of $C^I$ there is a continuous injective map $p_\bot\colon C\to C$ with $p(u)(\bot)=p_\bot(u(\bot))$ for all $u\in C^I$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.root`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingRestriction.lean#L125-L125); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.root_apply`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingRestriction.lean#L127-L128); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.injective_root`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingRestriction.lean#L133-L134).
:::

:::{prf:proof}

This is the case of the lower set $\{\bot\}$ in {prf:ref}`lem-pkm-basic`(a).
:::

% formalisation-note
Every theorem, lemma and corollary of this entry is proved in Lean in the PaperFormalizer toolkit ([commit `9b008cc`](https://github.com/eulogica/PaperFormalizerToolkit/tree/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology), Lean 4.33.0 with Mathlib), in the files `ProjectionKeeping`, `ProjectionKeepingAnalytic`, `ProjectionKeepingCanonization` and `ProjectionKeepingRestriction` of `Toolkit/Foundations/Topology`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In Lean the set of coordinates is a type with a preorder, and a lower set of coordinates in [](#sec-pkm-restriction) is the range of an order embedding. The recursion that is described after {prf:ref}`thm-pkm-fusion` is a separate theorem. The proofs do not use forcing.
