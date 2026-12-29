---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-mpl-projective-limits)=
# Moore groups as projective limits

A locally compact group is a *Moore group* if all its irreducible unitary representations are finite dimensional. Compact groups are Moore groups. So are the groups whose centre is large, in the sense that the quotient by the centre is compact, and their finite extensions. Is every Moore group of this kind? It is not. For every prime number $p$ choose an integer $r_p$ whose residue class generates the multiplicative group of the field $\mathbb{Z}/p$, and let $\mathbb{Z}$ act on the compact group $\prod_p\mathbb{Z}/p$ so that $t\in\mathbb{Z}$ multiplies the component at $p$ by $r_p^t$. The semidirect product $G=(\prod_p\mathbb{Z}/p)\rtimes\mathbb{Z}$ is a Moore group. A nonzero integer $t$ acts nontrivially on $\mathbb{Z}/p$ for all large $p$, and for this reason no open subgroup of finite index has a compact quotient by its centre ({prf:ref}`ex-mpl-not-central`). But if we divide by the compact normal subgroup $\prod_{p\geq q}\mathbb{Z}/p$ for a prime number $q$, only finitely many components are left. Some $m\geq1$ acts trivially on all of them, and $m\mathbb{Z}$ is a central subgroup of finite index in the quotient by a finite group.

Moore proved that this is the general picture (Theorems 2 and 3 of {cite}`Moore1972`). Every Moore group is the projective limit of its quotients $G/K$ by certain compact normal subgroups $K$, and each $G/K$ has an open subgroup of finite index whose quotient by its centre is compact ({prf:ref}`thm-mpl-moore`). The converse holds as well ({prf:ref}`prop-mpl-converse`).

The proof given here starts from Robertson's theorem: a Moore group $G$ has a closed normal subgroup $F$ of finite index whose commutators lie in a compact normal subgroup $D$ of $G$. The subgroups $K$ are the intersections of $D$ with the kernels of finite-dimensional unitary representations. To find central elements of $F/K$ we use a device from the calculus of variations. Let $f\colon G\to U(n)$ be a representation with $D\cap\ker f=K$ and let $g\in F$. Conjugation by an element of $F$ maps the compact set $f(gD)$ onto itself and does not change the trace. If the real part of the trace has only one maximum on $f(gD)$, then the point at which it is attained commutes with $f(F)$. For $g$ close to the kernel of $f$ the maximum is indeed unique ({prf:ref}`thm-mpl-maximum`).

Topological groups are Hausdorff, unless they are quotients by subgroups that are not closed. We write $[x,y]=xyx^{-1}y^{-1}$ and $Z(H)$ for the centre of a group $H$. The group $U(n)$ of unitary matrices is compact, $1$ denotes the unit matrix as well, and $\tau(a)$ is the real part of the trace of a matrix $a\in M_n(\mathbb{C})$. So $\tau(a^*)=\tau(a)$, $\tau(ab)=\tau(ba)$, and $\tau(a^*a)>0$ if $a\neq0$.

This entry contains:

- [](#sec-mpl-limits): projective limits of quotients by compact normal subgroups ({prf:ref}`thm-mpl-limit`);

- [](#sec-mpl-maximum): uniqueness of the maximum of the trace on cosets in $U(n)$ ({prf:ref}`thm-mpl-maximum`);

- [](#sec-mpl-centres): quotients with a large centre ({prf:ref}`thm-mpl-quotient`);

- [](#sec-mpl-moore): Moore's theorem ({prf:ref}`thm-mpl-moore`), its converse, and the example above.

(sec-mpl-limits)=
## Projective limits

A product $\prod_nG_n$ of compact groups is determined by its finite subproducts, which are the quotients by the compact normal subgroups $\prod_{n\geq m}G_n$. The following definition generalises this.

:::{prf:definition} Projective limits of quotients
:label: def-mpl-limit

Let $G$ be a topological group and $(N_i)_{i\in I}$ a family of normal subgroups of $G$. The *projective limit* $\varprojlim G/N_i$ is the subgroup of $\prod_{i\in I}G/N_i$ consisting of the families $(x_i)_{i\in I}$ such that $x_i$ is mapped to $x_j$ by the homomorphism $G/N_i\to G/N_j$ whenever $N_i\subseteq N_j$. It carries the topology induced by the product of the quotient topologies. The *canonical homomorphism* $G\to\varprojlim G/N_i$ maps $g$ to the family $(gN_i)_{i\in I}$. The family $(N_i)$ is *directed* if $I\neq\varnothing$ and for all $i,j\in I$ there is $k\in I$ with $N_k\subseteq N_i\cap N_j$.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.quotientInverseLimitBond`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/MooreInverseLimitStructure.lean#L37-L40); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.quotientInverseLimitSubgroup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/MooreInverseLimitStructure.lean#L45-L57); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.toQuotientInverseLimit`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/MooreInverseLimitStructure.lean#L61-L67).
:::

The canonical homomorphism is continuous, and its kernel is $\bigcap_iN_i$. In general it is neither onto nor open.

:::{prf:theorem} Compact normal subgroups
:label: thm-mpl-limit

Let $G$ be a Hausdorff topological group and $(N_i)_{i\in I}$ a directed family of compact normal subgroups with $\bigcap_iN_i=\{1\}$. Then the canonical homomorphism $G\to\varprojlim G/N_i$ is an isomorphism of topological groups.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.quotientInverseLimitEquiv`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/MooreInverseLimitStructure.lean#L152-L165); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.toQuotientInverseLimit_injective`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/MooreInverseLimitStructure.lean#L80-L84); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.toQuotientInverseLimit_surjective`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/MooreInverseLimitStructure.lean#L88-L119); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.isOpenMap_toQuotientInverseLimit`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/MooreInverseLimitStructure.lean#L124-L147).
:::

:::{prf:proof}

The homomorphism is injective, because its kernel is trivial.

It is onto: let $(x_i)$ be an element of the projective limit. As a subset of $G$, each $x_i$ is a coset $g_iN_i$, hence a nonempty compact set. If $N_k\subseteq N_i$, then $x_k\subseteq x_i$. So the sets $x_i$ form a directed family of nonempty compact subsets of a Hausdorff space, and they have a common point $g$. Then $x_i=gN_i$ for every $i$.

It is open: let $U$ be an open neighbourhood of $1$ in $G$. The intersection of the directed family of compact sets $N_i$ is contained in $U$, so $N_i\subseteq U$ for some $i$. As $N_i$ is compact, there is a neighbourhood $V$ of $1$ with $VN_i\subseteq U$. The quotient map $G\to G/N_i$ is open, so the families $(x_j)$ in the projective limit with $x_i\in VN_i/N_i$ form a neighbourhood of $1$. If the image of $g\in G$ belongs to it, then $g\in VN_i\subseteq U$. So the image of $U$ is a neighbourhood of $1$. A homomorphism with this property for every $U$ is open.
:::

(sec-mpl-maximum)=
## Maxima of the trace

Among the unitary matrices the unit matrix has the largest trace. More precisely, for $y\in U(n)$

$$
\tau\bigl((y-1)^*(y-1)\bigr)=2n-2\tau(y),
$$

so $\tau(y)\leq n$, and equality holds only for $y=1$. Let $N$ be a subgroup of $U(n)$. If $x$ is far from $1$, the function $\tau$ may have many maxima on the coset $xN$. For example, let $N$ be the group of all diagonal unitary matrices. If all diagonal entries of $x$ are zero, then $\tau$ vanishes on $xN$. If all of them are different from zero, there is only one element of $xN$ with positive diagonal entries, and it is the only maximum. The general case is similar, although $N$ need not be closed or connected.

:::{prf:theorem} Unique maxima
:label: thm-mpl-maximum

Let $N$ be a subgroup of $U(n)$. There is a neighbourhood $V$ of $1$ in $U(n)$ such that for every $x\in V$ the function $\tau$ attains its maximum on the coset $xN$ at most at one point.

Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.PedersenFellMooreRanks.eventually_unique_maximum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/TraceMaximum.lean#L45-L200).
:::

:::{prf:proof}

Suppose that there is no such neighbourhood. Then there are a sequence $x_k\to1$ in $U(n)$ and points $y_k\neq z_k$ of $x_kN$ with $\tau(w)\leq\tau(y_k)=\tau(z_k)$ for all $w\in x_kN$.

*The maxima converge to $1$.* Let $y$ be the limit of a subsequence of $(y_k)$. From $\tau(x_k)\leq\tau(y_k)$ we get $n\leq\tau(y)$, so $y=1$ by the formula above. As $U(n)$ is compact, $y_k\to1$, and in the same way $z_k\to1$. The elements $d_k=y_k^{-1}z_k$ belong to $N$, are different from $1$, and converge to $1$.

*A limit direction.* Put $s_k=\|d_k-1\|>0$ and $e_k=s_k^{-1}(d_k-1)$. Passing to a subsequence, we may assume that $e_k$ converges to a matrix $Y$ with $\|Y\|=1$. Since $d_k$ is unitary, $(d_k-1)^*(d_k-1)+(d_k-1)^*+(d_k-1)=0$. We divide by $s_k$ and get $s_ke_k^*e_k+e_k^*+e_k=0$, hence $Y^*=-Y$ in the limit.

*The derivative vanishes at a maximum.* Let $w\in U(n)$ satisfy $\tau(wc)\leq\tau(w)$ for all $c\in N$. We claim that $\tau(wY)=0$. For every $k$

$$
\tau(we_k)=s_k^{-1}\bigl(\tau(wd_k)-\tau(w)\bigr)\leq0,\qquad
\tau(we_k^*)=s_k^{-1}\bigl(\tau(wd_k^{-1})-\tau(w)\bigr)\leq0,
$$

because $d_k^*=d_k^{-1}$. In the limit $\tau(wY)\leq0$ and $-\tau(wY)=\tau(wY^*)\leq0$.

*Conclusion.* The claim applies to $w=y_k$ and to $w=z_k=y_kd_k$, for every $k$. So

$$
0=\tau(z_kY)-\tau(y_kY)=\tau\bigl(y_k(d_k-1)Y\bigr)=s_k\,\tau(y_ke_kY).
$$

We divide by $s_k$ and let $k$ tend to infinity. This gives $\tau(Y^2)=0$. But $Y^2=-Y^*Y$ and $Y\neq0$, so $\tau(Y^2)<0$, a contradiction.
:::

If $N$ is closed, it is a Lie group by Cartan's theorem, and one can prove {prf:ref}`thm-mpl-maximum` with the exponential map. In the proof above the limit direction $Y$ replaces the Lie algebra.

(sec-mpl-centres)=
## Quotients with a large centre

:::{prf:lemma} Subgroups of finite index
:label: lem-mpl-finite-index

Let $F$ be a subgroup of finite index of a group $G$, $f\colon G\to C$ a homomorphism into a compact group and $V$ a neighbourhood of $1$ in $C$. If a subgroup $H$ of $G$ contains every $g\in F$ with $f(g)\in V$, then $H$ has finite index in $G$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.finiteIndex_of_compact_hom`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/TraceMaximum.lean#L212-L241).
:::

:::{prf:proof}

Choose a neighbourhood $W$ of $1$ in $C$ with $a^{-1}b\in V$ for all $a,b\in W$. Finitely many translates $c_1W,\dots,c_mW$ cover $C$. We assign to $g\in G$ the coset $gF$ and an index $i$ with $f(g)\in c_iW$. If $g$ and $h$ have the same coset and the same index, then $g^{-1}h\in F$ and $f(g^{-1}h)=(c_i^{-1}f(g))^{-1}(c_i^{-1}f(h))\in V$, so $g^{-1}h\in H$. So the index of $H$ is at most $m$ times the index of $F$.
:::

:::{prf:proposition} Elements that commute modulo the kernel
:label: prop-mpl-commute

Let $G$ be a topological group, $D$ a compact normal subgroup of $G$ and $F$ a subgroup of $G$ with $D\subseteq F$ and $[x,y]\in D$ for all $x,y\in F$. Let $f\colon G\to U(n)$ be a continuous homomorphism. There is a neighbourhood $V$ of $1$ in $U(n)$ such that for every $g\in F$ with $f(g)\in V$ there is $d\in D$ with

$$
[gd,x]\in D\cap\ker f\qquad\text{for all }x\in F.
$$

Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.PedersenFellMooreRanks.eventually_exists_commutator_mem`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/TraceMaximum.lean#L251-L280).
:::

:::{prf:proof}

Let $V$ be the neighbourhood of {prf:ref}`thm-mpl-maximum` for the subgroup $N=f(D)$, and let $g\in F$ with $f(g)\in V$. As $D$ is compact, the function $d\mapsto\tau(f(gd))$ attains its maximum on $D$ at some point $d$. Then $f(gd)$ is the only maximum of $\tau$ on the coset $f(g)f(D)$. Let $x\in F$. The element

$$
xgdx^{-1}=g\cdot[g^{-1},x]\cdot xdx^{-1}
$$

belongs to $gD$, and $\tau(f(xgdx^{-1}))=\tau(f(gd))$. By uniqueness $f(xgdx^{-1})=f(gd)$, that is, $[gd,x]\in\ker f$. Moreover $[gd,x]\in D$, because $gd$ and $x$ belong to $F$.
:::

:::{prf:theorem} Finite extensions of groups with cocompact centre
:label: thm-mpl-quotient

Let $G$ be a topological group, $D$ a compact normal subgroup of $G$ and $F$ an open subgroup of finite index with $D\subseteq F$ and $[x,y]\in D$ for all $x,y\in F$. Let $f\colon G\to U(n)$ be a continuous homomorphism and $K=D\cap\ker f$. Then $G/K$ has an open subgroup $H$ of finite index such that $H/Z(H)$ is compact.

Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.PedersenFellMooreRanks.exists_open_finiteIndex_compactSpace_quotient_center`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/TraceMaximum.lean#L287-L349).
:::

:::{prf:proof}

Let $q\colon G\to G/K$ be the quotient map, $Z$ the centre of $q(F)$ and $H=q(D)Z$. This is a subgroup of $q(F)$, because $q(D)$ is normal in $G/K$. Let $V$ be as in {prf:ref}`prop-mpl-commute`. If $g\in F$ and $f(g)\in V$, there is $d\in D$ such that $q(gd)$ commutes with $q(F)$. So $q(gd)\in Z$ and $q(g)=q(gd)q(d)^{-1}\in H$. Hence the subgroup $q^{-1}(H)$ contains every $g\in F$ with $f(g)\in V$. These elements form a neighbourhood of $1$ in $G$, so $q^{-1}(H)$ is open, and therefore $H$ is open. By {prf:ref}`lem-mpl-finite-index` $q^{-1}(H)$ has finite index in $G$, so $H$ has finite index in $G/K$. The elements of $Z$ commute with $q(F)\supseteq H$, so $Z\subseteq Z(H)$. Hence the continuous map $D\to H/Z(H)$ is onto, and $H/Z(H)$ is compact.
:::

(sec-mpl-moore)=
## Moore's theorem

:::{prf:theorem} Moore, Theorems 2 and 3 of {cite}`Moore1972`
:label: thm-mpl-moore

Let $G$ be a Moore group. There is a directed family $(K_i)_{i\in I}$ of compact normal subgroups of $G$ with the following properties.

- (a) $\bigcap_iK_i=\{1\}$, and the canonical homomorphism $G\to\varprojlim G/K_i$ is an isomorphism of topological groups.

- (b) Every $G/K_i$ has an open subgroup $H$ of finite index such that $H/Z(H)$ is compact.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_compact_kernels`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/FiniteDimensionalKernels.lean#L186-L234); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.mooreInverseLimitStructure_holds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/MooreInverseLimitStructure.lean#L205-L217).
:::

:::{prf:proof}

By {prf:ref}`thm-rob-robertson` the closed normal subgroup $F=G_{\mathrm{FC}}$ has finite index in $G$, and the closure $D$ of $[F,F]$ is compact. So $F$ is open, and $D$ is a normal subgroup of $G$ contained in $F$. By {prf:ref}`prop-rob-embedding`(a) there is for every $g\in G\setminus\{1\}$ an irreducible unitary representation $\sigma_g$ with $\sigma_g(g)\neq1$, and it is finite dimensional.

Let $I$ be the set of finite subsets of $G\setminus\{1\}$. For $S\in I$ let $f_S$ be the direct sum of the representations $\sigma_g$ with $g\in S$, a continuous homomorphism into a group $U(n)$, or the trivial homomorphism if $S=\varnothing$, and let $K_S=D\cap\ker f_S$. This is a closed subgroup of $D$, so it is compact, and it is normal in $G$. As $K_{S\cup T}\subseteq K_S\cap K_T$, the family is directed. If $g\neq1$, then $g\notin K_{\{g\}}$, so the intersection of the family is trivial. Now (a) follows from {prf:ref}`thm-mpl-limit` and (b) from {prf:ref}`thm-mpl-quotient`.
:::

:::{prf:proposition} Converse
:label: prop-mpl-converse

Let $G$ be a locally compact group with a directed family $(K_i)_{i\in I}$ of compact normal subgroups such that $\bigcap_iK_i=\{1\}$ and every $G/K_i$ has an open subgroup $H$ of finite index with $H/Z(H)$ compact. Then $G$ is a Moore group.
:::

:::{prf:proof}

*Groups with cocompact centre.* Let $H$ be a locally compact group with $C=H/Z(H)$ compact, let $\sigma$ be an irreducible unitary representation of $H$ and $v\in H_\sigma$ a unit vector. By {prf:ref}`thm-cpd-schur` the elements of $Z(H)$ act by scalars of absolute value one. So for $\xi\in H_\sigma$ the vector $\langle\xi,\sigma(h)v\rangle\sigma(h)v$ depends only on the class of $h$ in $C$, and $S\xi=\int_C\langle\xi,\sigma(h)v\rangle\sigma(h)v\,dh$ defines a bounded operator $S$, where the integral is taken with respect to the Haar measure of $C$ of total mass one. It commutes with $\sigma(H)$, so $S=c1$ for a scalar $c$, and $c=\langle Sv,v\rangle=\int_C|\langle v,\sigma(h)v\rangle|^2\,dh>0$. For orthonormal vectors $e_1,\dots,e_m$ in $H_\sigma$, Bessel's inequality gives

$$
mc=\sum_{j=1}^m\langle Se_j,e_j\rangle=\int_C\sum_{j=1}^m|\langle e_j,\sigma(h)v\rangle|^2\,dh\leq1 .
$$

So the dimension of $H_\sigma$ is at most $1/c$, and $H$ is a Moore group.

*The quotients.* By {prf:ref}`thm-mfi-moore` every $G/K_i$ is a Moore group.

*The group $G$.* Let $\pi$ be an irreducible unitary representation of $G$ and $\xi\in H_\pi$ a unit vector. The set $U=\{g\in G:\|\pi(g)\xi-\xi\|<1\}$ is an open neighbourhood of $1$. Since the sets $K_i$ are compact and directed with intersection $\{1\}$, there is $i$ with $K_i\subseteq U$. The average of $\pi(k)\xi$ over $k\in K_i$ with respect to the Haar measure of $K_i$ is a vector fixed by $K_i$. Its distance from $\xi$ is less than one, so it is not zero. The space of vectors fixed by $K_i$ is closed, and it is invariant under $G$ because $K_i$ is normal. So it is equal to $H_\pi$. Hence $\pi$ is an irreducible representation of $G/K_i$ and has finite dimension.
:::

:::{prf:example} A Moore group without cocompact centres
:label: ex-mpl-not-central

For every prime number $p$ let $r_p$ be an integer that generates the multiplicative group of $\mathbb{Z}/p$. Let $P=\prod_p\mathbb{Z}/p$ and $G=P\rtimes\mathbb{Z}$, where $t\in\mathbb{Z}$ acts on the component at $p$ by multiplication with $r_p^t$; the subgroup $P$ is open in $G$. For a prime number $q$ the compact subgroup $K_q=\prod_{p\geq q}\mathbb{Z}/p$ is normal in $G$, and these subgroups form a directed family with trivial intersection. The group $G/K_q$ is the semidirect product of the finite group $\prod_{p<q}\mathbb{Z}/p$ and $\mathbb{Z}$. Let $m$ be the product of the numbers $p-1$ with $p<q$. Then $m$ acts trivially on the finite group, so $m\mathbb{Z}$ is a central subgroup of finite index, and $G/K_q$ has a compact quotient by its centre. By {prf:ref}`prop-mpl-converse` $G$ is a Moore group.

But no open subgroup $H$ of finite index in $G$ has a compact quotient by its centre. Indeed, $H$ contains $K_q$ for some $q$, because it is a neighbourhood of $1$. Let $(a,t)\in Z(H)$. For every prime $p\geq q$ this element commutes with $\mathbb{Z}/p\subseteq K_q$. As $P$ is Abelian, this means that $r_p^t=1$ in $\mathbb{Z}/p$, that is, $p-1$ divides $t$. There are infinitely many such $p$, so $t=0$. Hence $Z(H)\subseteq P$, and $H/Z(H)$ has the infinite discrete group $H/(H\cap P)$ as a quotient, so it is not compact.
:::

% formalisation-note
Every theorem and lemma of this entry, and {prf:ref}`prop-mpl-commute`, are proved in Lean in the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806) (commit `4a4a2a5`, Lean 4.33.0 with Mathlib), in the files `TraceMaximum`, `FiniteDimensionalKernels` and `MooreInverseLimitStructure` of `Papers/PedersenFellMooreRanks/Helpers`. {prf:ref}`prop-mpl-converse` and {prf:ref}`ex-mpl-not-central` are not formalised. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In Lean the results of [](#sec-mpl-maximum) and [](#sec-mpl-centres) are proved for the unitary group of a real normed $*$-algebra with compact unitary group, on which $\tau$ is a continuous linear functional with the three properties listed in the introduction; they are applied to finite products of the algebras of operators on finite-dimensional Hilbert spaces, instead of direct sums of representations. Ultrafilters take the place of subsequences. Until December 2026 the formalisation of {cite}`CodenottiLupiniMilizia2026` assumed {prf:ref}`thm-mpl-moore` as an axiom ({prf:ref}`lem-fmr-moore-structure`).
