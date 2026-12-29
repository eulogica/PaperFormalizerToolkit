---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-rob-moore-structure)=
# The structure of Moore groups

A locally compact group is a *Moore group* if all its irreducible unitary representations are finite dimensional. Compact groups and Abelian groups have this property, and it passes between a group and its open subgroups of finite index ({prf:ref}`thm-mfi-moore`). So the infinite dihedral group $\mathbb{Z}\rtimes\{1,-1\}$ is a Moore group, and so is every semidirect product $\mathbb{R}^n\rtimes F$ with a finite group $F$ ({prf:ref}`cor-mfi-semidirect`). How far can a Moore group be from a compact group and from an Abelian one?

Let $G$ be the discrete group of all sequences in the symmetric group $S_3$ that have only finitely many entries different from $1$. Every conjugacy class of $G$ is finite, $G$ is the union of an increasing sequence of finite normal subgroups, and $G$ is contained in the compact group of all sequences in $S_3$. Yet $G$ is not a Moore group ({prf:ref}`ex-rob-examples`), because its commutator subgroup is too large. It consists of the sequences in $G$ with entries in the alternating group $A_3$, and it is infinite.

Robertson characterised the Moore groups by their commutators. A locally compact group $G$ is a Moore group if and only if it has a characteristic subgroup $H$ of finite index such that $H$ admits a continuous injective homomorphism into a compact group and the commutator subgroup $[H,H]$ has compact closure ({prf:ref}`thm-rob-robertson`, (Theorem 1 of {cite}`Robertson1969`)). For discrete groups Thoma proved more: a discrete group that is only assumed to be of type I has an Abelian subgroup of finite index {cite}`Thoma1968`. Robertson's theorem is used to bound the Pedersen rank of a Moore group ({prf:ref}`thm-fmr-pedersen-rank-bound`).

The harder part is to find compact sets in a group about which only the dimensions of its representations are known. The proof starts from an irreducible representation $\pi_0$ whose dimension $n$ is maximal among the irreducible representations near it. Such a representation exists because the dual of a C*-algebra is a Baire space. All irreducible representations that are close enough to $\pi_0$ then agree with $\pi_0$ on a given compact set, up to a small error and a unitary change of the space. For instance, the trace of $\sigma(g)$ does not change when $g$ is replaced by a conjugate, and this can be expressed by inequalities between norms of vectors that hold in all $\sigma$ near $\pi_0$. Such inequalities pass to certain vectors of the regular representation $\lambda$ on $L^2(G)$. The coefficients of $\lambda$ vanish at infinity, and in this way statements about unitary matrices of size $n$ become statements about compact subsets of $G$. The combinatorial part of the proof is an argument of B.\,H. Neumann, who proved that a group has a finite commutator subgroup if the sizes of its conjugacy classes are bounded {cite}`Neumann1954`.

Locally compact groups are Hausdorff, inner products are linear in the first variable, and $[x,y]=xyx^{-1}y^{-1}$. Unitary representations are as in {prf:ref}`def-fmr-unitary-dual`. A unitary representation $\sigma$ of a locally compact group $G$ is also regarded as a representation of $C^*(G)$, with $\sigma(f)=\int_Gf(g)\sigma(g)\,dg$ for $f\in L^1(G)$, and every nondegenerate representation of $C^*(G)$, in particular every irreducible one, arises in this way from exactly one unitary representation of $G$ ({prf:ref}`thm-igf-representations`). For unitary representations $\lambda$ and $\sigma$ of $G$ we write $\sigma\prec\lambda$ if $\sigma$ is weakly contained in $\lambda$, that is, if $\sigma(a)=0$ for all $a\in C^*(G)$ with $\lambda(a)=0$. By {prf:ref}`thm-prm-norm-attained`, an element $a\in C^*(G)$ satisfies $\lambda(a)=0$ if and only if $\sigma(a)=0$ for all irreducible $\sigma\prec\lambda$.

This entry contains:

- [](#sec-rob-commutators): groups in which the conjugacy classes are covered by a bounded number of translates of a compact set ({prf:ref}`thm-rob-neumann`);

- [](#sec-rob-near): the representations near a representation of locally maximal dimension ({prf:ref}`thm-rob-approximate-equivalence` and {prf:ref}`prop-rob-frame`);

- [](#sec-rob-classes): conjugacy classes in Moore groups ({prf:ref}`thm-rob-conjugacy` and {prf:ref}`cor-rob-fc`);

- [](#sec-rob-compact): Moore groups whose commutators lie in a compact set, and the necessity of Robertson's condition ({prf:ref}`thm-rob-rigidity`, {prf:ref}`thm-rob-compact-commutators` and {prf:ref}`thm-rob-necessity`);

- [](#sec-rob-sufficiency): the sufficiency of the condition ({prf:ref}`thm-rob-sufficiency`);

- [](#sec-rob-theorem): Robertson's theorem ({prf:ref}`thm-rob-robertson`) and examples.

(sec-rob-commutators)=
## Groups with covered conjugacy classes

:::{prf:definition} Separated and covered conjugates
:label: def-rob-separated

Let $\Gamma$ be a group, $K\subseteq\Gamma$, $a\in\Gamma$ and $L\in\mathbb{N}$. A finite set $s\subseteq\Gamma$ *separates the conjugates of $a$ modulo $K$* if $(cac^{-1})(dad^{-1})^{-1}\notin K$ for all $c,d\in s$ with $c\neq d$. We say that *$L$ translates of $K$ cover the conjugates of $a$* if there is a set $s\subseteq\Gamma$ with at most $L$ elements such that for every $g\in\Gamma$ there is $c\in s$ with $gag^{-1}\in K\,cac^{-1}$.

If $\Gamma$ is a topological group, a *bounded invariant neighbourhood* in $\Gamma$ is a neighbourhood $K$ of $1$ that has compact closure and satisfies $K^{-1}=K$ and $gKg^{-1}=K$ for all $g\in\Gamma$.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.SeparatesConjugates`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/BoundedCommutators.lean#L145-L146); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.CoversConjugates`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/BoundedCommutators.lean#L150-L151); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.IsBoundedInvariantNhd`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/BoundedCommutators.lean#L156-L160).
:::

If $K$ and $K'$ are bounded invariant neighbourhoods in a Hausdorff group, so is $KK'$, and $KK'$ contains $K$ and $K'$.

:::{prf:lemma} Covers of conjugacy classes
:label: lem-rob-covering

Let $K$ be a bounded invariant neighbourhood in a Hausdorff topological group $\Gamma$, let $a,b\in\Gamma$ and $L,L'\in\mathbb{N}$.

- (a) Some set of $L+1$ elements separates the conjugates of $a$ modulo $K$, or $L$ translates of $K$ cover the conjugates of $a$.

- (b) If $L$ translates of $K$ cover the conjugates of $a$, then no set of more than $L$ elements separates the conjugates of $a$ modulo $KK$.

- (c) If $L$ translates of $K$ cover the conjugates of $a$, then the same holds for $a^{-1}$. If moreover $L'$ translates of $K$ cover the conjugates of $b$, then $LL'$ translates of $KKKK$ cover the conjugates of $ab$.

- (d) If all conjugacy classes of $\Gamma$ have compact closure, then every compact subset of $\Gamma$ is contained in a bounded invariant neighbourhood, and so is every conjugacy class.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_separatesConjugates_or_coversConjugates`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/BoundedCommutators.lean#L215-L219); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.CoversConjugates.not_separatesConjugates`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/BoundedCommutators.lean#L224-L238); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.CoversConjugates.inv`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/BoundedCommutators.lean#L248-L254); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.CoversConjugates.mul`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/BoundedCommutators.lean#L259-L294); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_isBoundedInvariantNhd_of_isCompact`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/BoundedCommutators.lean#L327-L345); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_isBoundedInvariantNhd_of_invariant`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/BoundedCommutators.lean#L305-L322).
:::

:::{prf:proof}

Write $x\sim y$ if $xy^{-1}\in K$. This relation is reflexive and symmetric, and it is preserved by simultaneous conjugation of $x$ and $y$.

(a) If no set of $L+1$ elements separates the conjugates of $a$ modulo $K$, let $s$ be a set with the largest possible number of elements that separates them. It has at most $L$ elements. If some $g\in\Gamma$ satisfied $gag^{-1}\not\sim cac^{-1}$ for all $c\in s$, then $s\cup\{g\}$ would separate the conjugates of $a$ as well, and it has one element more than $s$.

(b) Let $s$ be as in the definition of a cover, and let $t$ have more than $L$ elements. Two different elements $g,h\in t$ belong to the same $c\in s$, and $(gag^{-1})(hah^{-1})^{-1}=(gag^{-1})(cac^{-1})^{-1}\cdot(cac^{-1})(hah^{-1})^{-1}\in KK$.

(c) If $gag^{-1}=k\,cac^{-1}$ with $k\in K$, then $ga^{-1}g^{-1}=(cac^{-1})^{-1}k^{-1}\in K\,ca^{-1}c^{-1}$ by the invariance of $K$. For the second assertion let $s$ and $s'$ be sets that define the two covers. For every pair $(c,d)\in s\times s'$ for which this is possible choose $h\in\Gamma$ with $hah^{-1}\in K\,cac^{-1}$ and $hbh^{-1}\in K\,dbd^{-1}$. If $g\in\Gamma$ is arbitrary and $c$ and $d$ belong to $g$, then the element $h$ chosen for $(c,d)$ satisfies $gag^{-1}\in KK\,hah^{-1}$ and $gbg^{-1}\in KK\,hbh^{-1}$. As $KK$ is invariant, the product $gabg^{-1}$ belongs to $KKKK\,habh^{-1}$.

(d) Let $S$ be compact. It is covered by finitely many translates $Kx_1,\dots,Kx_m$. Let $C_i$ be the conjugacy class of $x_i$, and let $C$ be the union of the sets $C_i$ and $C_i^{-1}$. Then $S\subseteq KC$, and $K'=K\cup C\cup\{1\}$ is a bounded invariant neighbourhood. So $S\subseteq K'K'$. The conjugacy class of $x$ is contained in the bounded invariant neighbourhood $K\cup D\cup D^{-1}$, where $D$ is this class.
:::

:::{prf:lemma} Increasing sequences of sets
:label: lem-rob-sequence

Let $T_0\subseteq T_1\subseteq\cdots$ be subsets of a group $\Gamma$ with $1\in T_0$, $T_m^{-1}=T_m$ and $T_mT_m\subseteq T_{m+1}$ for all $m$. If finitely many translates $fT_0$ cover $\Gamma$, then there are an $m$ and a subgroup $H$ of finite index with $T_0\subseteq H\subseteq T_m$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_subgroup_of_sequence`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/BoundedCommutators.lean#L94-L136).
:::

:::{prf:proof}

The union $H$ of the sets $T_m$ is a subgroup. Let $F$ be a finite set with $\Gamma=FT_0$. As $T_0\subseteq H$, the group $H$ has finite index. Choose $m$ with $F\cap H\subseteq T_m$. If $h\in H$, then $h\in fT_0$ for some $f\in F$. Here $f\in hT_0\subseteq H$, so $f\in T_m$ and $h\in T_mT_m\subseteq T_{m+1}$. Therefore $H\subseteq T_{m+1}$.
:::

:::{prf:lemma} Finite partitions
:label: lem-rob-colouring

Let $K$ be a bounded invariant neighbourhood in a topological group $\Gamma$, and let $c\in\Gamma$ be an element whose conjugacy class has compact closure. There is a partition of $\Gamma$ into finitely many sets such that $[c,f^{-1}g]\in K$ whenever $f$ and $g$ belong to the same set.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_coloring_commutator`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/BoundedCommutators.lean#L349-L375).
:::

:::{prf:proof}

Let $W$ be an open neighbourhood of $1$ with $WW^{-1}\subseteq K$. The class of $c$ is covered by finitely many translates $Wy_1,\dots,Wy_m$. Assign to $f\in\Gamma$ the first $i$ with $fcf^{-1}\in Wy_i$. If $f$ and $g$ have the same $i$, then

$$
f[c,f^{-1}g]f^{-1}=(fcf^{-1})(gcg^{-1})^{-1}\in WW^{-1}\subseteq K,
$$

and $K$ is invariant.
:::

:::{prf:theorem} Boundedness of commutators
:label: thm-rob-neumann

Let $\Gamma$ be a Hausdorff topological group in which every conjugacy class has compact closure and which has a bounded invariant neighbourhood. Suppose that there are a compact set $K_0\subseteq\Gamma$ and numbers $r$ and $L$ such that among any $r$ elements of $\Gamma$ there are two different ones, $x$ and $y$, for which no set of $L+1$ elements separates the conjugates of $x^{-1}y$ modulo $K_0$. Then there are a subgroup $N$ of finite index in $\Gamma$ and a set $C\subseteq\Gamma$ with compact closure such that $[g,x]\in C$ for all $g\in\Gamma$ and $x\in N$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_subgroup_commutators_of_not_separates`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/BoundedCommutators.lean#L472-L510); Related declaration in the PaperFormalizer toolkit: [`Papers.PedersenFellMooreRanks.exists_subgroup_commutators_of_covers`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/BoundedCommutators.lean#L382-L465).
:::

:::{prf:proof}

The proof has two steps.

*Step 1: a subgroup $H$ of finite index, a bounded invariant neighbourhood $K$ and a number $M$ such that $M$ translates of $K$ cover the conjugates of each element of $H$.* By {prf:ref}`lem-rob-covering`(d) there is a bounded invariant neighbourhood $K_1\supseteq K_0$. Put $L_1=L+1$ and, inductively, $K_{m+1}=K_mK_mK_mK_m$ and $L_{m+1}=L_m^2$. Let $T_m$ be the set of the elements $a$ such that $L_{m+1}$ translates of $K_{m+1}$ cover the conjugates of $a$. Then $1\in T_0\subseteq T_1\subseteq\cdots$, and by {prf:ref}`lem-rob-covering`(c) we have $T_m^{-1}=T_m$ and $T_mT_m\subseteq T_{m+1}$. Let $x_1,\dots,x_p$ be elements with $x_i^{-1}x_j\notin T_0$ for $i\neq j$. By {prf:ref}`lem-rob-covering`(a) some set of $L+1$ elements separates the conjugates of $x_i^{-1}x_j$ modulo $K_1$, hence modulo $K_0$. By hypothesis $p<r$. If $p$ is as large as possible, then every $g\in\Gamma$ satisfies $x_i^{-1}g\in T_0$ for some $i$ (with $x_i^{-1}g=1$ if $g=x_i$), so the translates $x_iT_0$ cover $\Gamma$. {prf:ref}`lem-rob-sequence` gives a subgroup $H\subseteq T_m$ of finite index, and $K=K_{m+1}$ and $M=L_{m+1}$ have the required property.

*Step 2: a neighbourhood of bounded commutators.* By {prf:ref}`lem-rob-covering`(b) no set of $M+1$ elements separates the conjugates of an element of $H$ modulo $KK$. Let $p$ be the least number for which there is a bounded invariant neighbourhood $Q$ such that no set of $p$ elements separates the conjugates of an element of $H$ modulo $Q$. The empty set separates all conjugates, so $p\geq1$. As $p$ is minimal, there are $a\in H$ and a set $s$ with $p-1$ elements that separates the conjugates of $a$ modulo $QQQ$. Let $A$ be a bounded invariant neighbourhood that contains the conjugacy class of $a$, and let $B=QQAA$, which is again a bounded invariant neighbourhood. We claim that

$$
x\in H,\quad [c,x]\in Q\ \text{ for all }c\in s\qquad\Longrightarrow\qquad[g,x]\in B\ \text{ for all }g\in\Gamma.
$$

For $c\in s$ we have $c(xa)c^{-1}=[c,x]\,x\,cac^{-1}$. So for $c,d\in s$

$$
x\,(cac^{-1})(dad^{-1})^{-1}x^{-1}=[c,x]^{-1}\cdot(cxac^{-1})(dxad^{-1})^{-1}\cdot[d,x],
$$

and if the middle factor belonged to $Q$ for some $c\neq d$, then $(cac^{-1})(dad^{-1})^{-1}$ would belong to $QQQ$. So $s$ separates the conjugates of $xa$ modulo $Q$. As $xa\in H$, no set of $p$ elements does so. Hence for every $g\in\Gamma$ there is $c\in s$ with $u=(gxag^{-1})(cxac^{-1})^{-1}\in Q$, and

$$
[g,x]=gxag^{-1}\cdot(gag^{-1})^{-1}x^{-1}=u\,[c,x]\cdot x\,(cac^{-1})(gag^{-1})^{-1}x^{-1}\in QQAA .
$$

This proves the claim.

By {prf:ref}`lem-rob-colouring`, applied to the elements $c\in s$ and to $Q$, and since $H$ has finite index, there is a partition of $\Gamma$ into finitely many sets such that $f^{-1}g\in H$ and $[c,f^{-1}g]\in Q$ for all $c\in s$ if $f$ and $g$ belong to the same set. Put $C_0=B$, $C_{m+1}=C_mC_m$ and $T'_m=\{x\in\Gamma:[g,x]\in C_m\text{ for all }g\in\Gamma\}$. By the claim, finitely many translates of $T'_0$ cover $\Gamma$. The identities $[g,x^{-1}]=x^{-1}[g,x]^{-1}x$ and $[g,xy]=[g,x]\cdot x[g,y]x^{-1}$ show that the sets $T'_m$ satisfy the hypotheses of {prf:ref}`lem-rob-sequence`. So some $T'_m$ contains a subgroup $N$ of finite index, and we put $C=C_m$.
:::

(sec-rob-near)=
## Representations near a given one

:::{prf:lemma} Inequalities between sums of squares
:label: lem-rob-squares

Let $(\rho_i)_{i\in I}$ be a family of representations of a C*-algebra $A$ and let $\tau$ be a representation of $A$ with $\ker(\tau)\supseteq\bigcap_i\ker(\rho_i)$. Let $b_1,\dots,b_k,c_1,\dots,c_l\in A$. If

$$
\sum_{j=1}^k\|\rho_i(b_j)v\|^2\leq\sum_{j=1}^l\|\rho_i(c_j)v\|^2
$$

for all $i\in I$ and $v\in H_{\rho_i}$, then the same inequality holds for $\tau$ and all $v\in H_\tau$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.sum_norm_sq_le_of_kernel`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/ApproximateUnitaryEquivalence.lean#L59-L81).
:::

:::{prf:proof}

Let $a=\sum_jb_j^*b_j-\sum_jc_j^*c_j$. For every representation $\rho$, $\langle\rho(a)v,v\rangle$ is the difference of the two sums. By {prf:ref}`lem-wkc-cutoff` with $s=0$ the inequality holds in $\rho$ if and only if $\rho(a_+)=0$. This passes from the $\rho_i$ to $\tau$.
:::

:::{prf:lemma} Approximate relations
:label: lem-rob-approximate-vector

Let $\tau$ be a representation of a C*-algebra $A$, $b,c_1,\dots,c_k\in A$ and $\varepsilon>0$. Suppose that there is $e\in H_\tau$ with $\tau(b)e\neq0$ and $\tau(c_j)e=0$ for all $j$. Then there is $a\in A$ with $\tau(a)\neq0$ and the following property: for every representation $\rho$ of $A$ with $\rho(a)\neq0$ there is $v\in H_\rho$ with $\rho(b)v\neq0$ and $\|\rho(c_j)v\|\leq\varepsilon\|\rho(b)v\|$ for all $j$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_approximate_vector`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/ApproximateUnitaryEquivalence.lean#L106-L134).
:::

:::{prf:proof}

Let $a=(\varepsilon^2b^*b-\sum_jc_j^*c_j)_+$. By {prf:ref}`lem-wkc-cutoff`, $\rho(a)\neq0$ if and only if $\varepsilon^2\|\rho(b)v\|^2>\sum_j\|\rho(c_j)v\|^2$ for some $v\in H_\rho$. For $\rho=\tau$ the vector $v=e$ satisfies this.
:::

:::{prf:lemma} Almost orthonormal vectors
:label: lem-rob-almost-orthonormal

Let $E$ be a Hilbert space with an orthonormal basis $u_1,\dots,u_n$, and let $E'$ be a Hilbert space of dimension at most $n$. Let $t_1,\dots,t_n\in E'$ and $\delta\geq0$ with $|\langle t_j,t_k\rangle-\delta_{jk}|\leq\delta$ for all $j,k$, where $\delta_{jk}$ is Kronecker's symbol, and $n^2\delta<1$. Then there is a unitary operator $U\colon E\to E'$ with $\|t_j-Uu_j\|\leq n^2\delta$ for all $j$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_linearIsometryEquiv_of_inner`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/ApproximateUnitaryEquivalence.lean#L231-L265).
:::

:::{prf:proof}

Let $T\colon E\to E'$ be the linear map with $Tu_j=t_j$. The entries of the matrix of $T^*T-1$ have modulus at most $\delta$, so $\|T^*T-1\|\leq n\delta\leq n^2\delta<1$. So $|T|=(T^*T)^{1/2}$ is invertible, and $U=T|T|^{-1}$ is an isometry, which is onto because $\dim E'\leq n$. From $|t-1|\leq|t^2-1|$ for $t\geq0$ we get $\|T-U\|=\||T|-1\|\leq\|T^*T-1\|\leq n^2\delta$.
:::

:::{prf:theorem} Representations of locally maximal dimension
:label: thm-rob-approximate-equivalence

Let $\tau$ be an irreducible representation of a C*-algebra $A$ of finite dimension $n$ and let $\mathcal{R}$ be a set of representations of $A$. Suppose that there is $a_0\in A$ with $\tau(a_0)\neq0$ such that $\dim\rho\leq n$ for every $\rho\in\mathcal{R}$ with $\rho(a_0)\neq0$. Then for every finite set $X\subseteq A$ and every $\varepsilon>0$ there is $a\in A$ with $\tau(a)\neq0$ such that for every $\rho\in\mathcal{R}$ with $\rho(a)\neq0$ there is a unitary operator $U\colon H_\tau\to H_\rho$ with

$$
\|\rho(x)U-U\tau(x)\|\leq\varepsilon\qquad(x\in X).
$$

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_approximate_unitaryEquivalence`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/ApproximateUnitaryEquivalence.lean#L281-L419).
:::

:::{prf:proof}

The space $\tau(A)$ is a subspace of the finite-dimensional space $B(H_\tau)$, hence closed, and it is dense by {prf:ref}`thm-kte-density`. So $\tau(A)=B(H_\tau)$. Let $u_1,\dots,u_n$ be an orthonormal basis of $H_\tau$. Choose $y_j\in A$ with $\tau(y_j)v=\langle v,u_1\rangle u_j$ for all $v$. Choose $e\in H_\tau$ with $\tau(a_0)e\neq0$ and $b\in Aa_0$ with $\tau(b)e=u_1$. The vector $e$ is annihilated by the images under $\tau$ of the elements

$$
y_j^*y_kb-\delta_{jk}b\qquad\text{and}\qquad xy_jb-\sum_{k}\langle\tau(x)u_j,u_k\rangle y_kb\qquad(1\leq j,k\leq n,\ x\in X).
$$

Let $\delta>0$ with $n^2\delta<1$, and let $a$ be the element given by {prf:ref}`lem-rob-approximate-vector` for these elements and $\delta$. Let $\rho\in\mathcal{R}$ with $\rho(a)\neq0$. There is $v\in H_\rho$ such that $w=\rho(b)v$ is a unit vector and the vectors $t_j=\rho(y_j)w$ satisfy

$$
\|\rho(y_j)^*t_k-\delta_{jk}w\|\leq\delta,\qquad\Bigl\|\rho(x)t_j-\sum_k\langle\tau(x)u_j,u_k\rangle t_k\Bigr\|\leq\delta .
$$

In particular $\rho(a_0)\neq0$, because $b\in Aa_0$, so $\dim\rho\leq n$. The first inequality gives $|\langle t_k,t_j\rangle-\delta_{jk}|\leq\delta$. By {prf:ref}`lem-rob-almost-orthonormal` there is a unitary operator $U\colon H_\tau\to H_\rho$ with $\|t_j-Uu_j\|\leq n^2\delta$, and then

$$
\|\rho(x)Uu_j-U\tau(x)u_j\|\leq\|x\|n^2\delta+\delta+n\|x\|n^2\delta
$$

for all $j$ and $x\in X$. If $\delta$ is small enough, this is at most $\varepsilon/n$, and $\|\rho(x)U-U\tau(x)\|\leq\varepsilon$.
:::

:::{prf:proposition} Dimension on the dual
:label: prop-rob-dimension

Let $A$ be a C*-algebra all of whose irreducible representations are finite dimensional.

- (a) For every $n$ the irreducible representations of dimension at most $n$ form a closed subset of $\widehat A$.

- (b) Let $\varphi$ be a nonzero representation of $A$. There are an irreducible representation $\pi$ of $A$ with $\ker(\pi)\supseteq\ker(\varphi)$ and an element $a\in A$ with $\pi(a)\neq0$ such that $\dim\sigma\leq\dim\pi$ for every irreducible representation $\sigma$ with $\ker(\sigma)\supseteq\ker(\varphi)$ and $\sigma(a)\neq0$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.isClosed_finrank_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/MooreFrame.lean#L46-L75); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_irreducible_locally_maximal_finrank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/MooreFrame.lean#L84-L125).
:::

:::{prf:proof}

(a) Let $\mathcal{R}$ be the set of the irreducible representations of dimension at most $n$, up to equivalence, and let $\tau$ be an irreducible representation with $\dim\tau>n$. Choose $a_0$ with $\tau(a_0)\neq0$. {prf:ref}`thm-rob-approximate-equivalence`, with $X=\varnothing$, gives $a\in A$ with $\tau(a)\neq0$ such that every $\rho\in\mathcal{R}$ with $\rho(a)\neq0$ has the same dimension as $\tau$. There is no such $\rho$, so all elements of $\mathcal{R}$ annihilate $a$, and $\tau$ does not belong to the closure of $\mathcal{R}$.

(b) Let $S\subseteq\widehat A$ be the closed set of the irreducible representations whose kernel contains $\ker(\varphi)$. It is not empty by {prf:ref}`thm-prm-norm-attained`, and it is a Baire space by {prf:ref}`cor-prm-fell-space`. It is the union of the sets $S_n$ of its elements of dimension at most $n$, which are closed by (a). Let $n$ be the least number for which $S_n$ contains a nonempty open subset $W$ of $S$. Then $W\not\subseteq S_{n-1}$, so there is $\pi\in W$ of dimension $n$. The sets $\{\sigma\in\widehat A:\sigma(a)\neq0\}$ form a base of the topology of $\widehat A$. So there is $a\in A$ with $\pi(a)\neq0$ such that every $\sigma\in S$ with $\sigma(a)\neq0$ belongs to $W$, and $\dim\sigma\leq n$.
:::

Now let $G$ be a locally compact group. The operators $\sigma(g)$ and $\sigma(c)$, for $g\in G$ and $c\in C^*(G)$, are defined in all unitary representations $\sigma$ of $G$. The next definition treats them together.

:::{prf:definition} Multipliers
:label: def-rob-multiplier

A *multiplier* of the locally compact group $G$ is a family $m=(m_\sigma)$ of bounded operators $m_\sigma$ on $H_\sigma$, one for every unitary representation $\sigma$ of $G$, such that for every $a\in C^*(G)$ there is $b\in C^*(G)$ with $\sigma(b)=m_\sigma\sigma(a)$ for all $\sigma$.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.IsGroupMultiplier`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/GroupMultipliers.lean#L79-L81).
:::

:::{prf:lemma} Properties of multipliers
:label: lem-rob-multipliers

Let $G$ be a locally compact group.

- (a) For $c\in C^*(G)$ and $g\in G$ the families $(\sigma(c))$ and $(\sigma(g))$ are multipliers. Sums, products and scalar multiples of multipliers are multipliers.

- (b) Let $a\in C^*(G)$. For $g\in G$ let $ga\in C^*(G)$ be the element with $\sigma(ga)=\sigma(g)\sigma(a)$ for all $\sigma$. The map $g\mapsto ga$ from $G$ to $C^*(G)$ is continuous.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.IsGroupMultiplier.of_algebra`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/GroupMultipliers.lean#L101-L103); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.IsGroupMultiplier.of_group`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/GroupMultipliers.lean#L106-L139); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.IsGroupMultiplier.add`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/GroupMultipliers.lean#L150-L156); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.IsGroupMultiplier.mul`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/GroupMultipliers.lean#L175-L179); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.IsGroupMultiplier.smul`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/GroupMultipliers.lean#L159-L163); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_continuous_translate`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/TakahashiMoore.lean#L57-L76).
:::

:::{prf:proof}

The norm of $C^*(G)$ is $\|a\|=\sup_\sigma\|\sigma(a)\|$, so there is at most one element $ga$. If $a$ is the image of $f\in L^1(G)$, then $ga$ is the image of the function $L_gf$ of {prf:ref}`prop-igf-left-translation`. The map $a\mapsto ga$ is isometric on the image of $L^1(G)$, because the operators $\sigma(g)$ are unitary, and it extends to $C^*(G)$ by continuity. This shows that $(\sigma(g))$ is a multiplier. The other assertions of (a) are clear. For $f\in L^1(G)$ the map $g\mapsto L_gf$ is continuous with values in $L^1(G)$. As $\|ga-ga'\|=\|a-a'\|$ and the image of $L^1(G)$ is dense, (b) follows.
:::

:::{prf:proposition} Transfer of inequalities
:label: prop-rob-transfer

Let $\lambda$ be a unitary representation of the locally compact group $G$, let $a\in C^*(G)$, and let $m^1,\dots,m^k,n^1,\dots,n^l$ be multipliers. Suppose that

$$
\sum_{j=1}^k\|m^j_\sigma w\|^2\leq\sum_{j=1}^l\|n^j_\sigma w\|^2\qquad(w\in H_\sigma)
$$

for every irreducible $\sigma\prec\lambda$ with $\sigma(a)\neq0$. Then the inequality holds for $\sigma=\lambda$ and all vectors $w=\lambda(a)v$ with $v\in H_\lambda$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.sum_norm_sq_multiplier_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/MooreFrame.lean#L177-L196).
:::

:::{prf:proof}

There are elements $b_j,c_j\in C^*(G)$ with $\sigma(b_j)=m^j_\sigma\sigma(a)$ and $\sigma(c_j)=n^j_\sigma\sigma(a)$ for all unitary representations $\sigma$. The inequality $\sum_j\|\sigma(b_j)v\|^2\leq\sum_j\|\sigma(c_j)v\|^2$ holds for every irreducible $\sigma\prec\lambda$ and all $v\in H_\sigma$: if $\sigma(a)\neq0$, apply the hypothesis to $w=\sigma(a)v$, and if $\sigma(a)=0$, both sides vanish. The intersection of the kernels of these $\sigma$ is the kernel of $\lambda$ by {prf:ref}`thm-prm-norm-attained`. By {prf:ref}`lem-rob-squares` the inequality holds for $\lambda$.
:::

:::{prf:proposition} Agreement on compact sets
:label: prop-rob-frame

Let $G$ be a Moore group and $\lambda$ a unitary representation of $G$ on a nonzero space. There is an irreducible unitary representation $\pi_0\prec\lambda$ with the following property. For every compact set $Q\subseteq G$, every finite set $X\subseteq C^*(G)$ and every $\varepsilon>0$ there is $a\in C^*(G)$ with $\lambda(a)\neq0$ such that for every irreducible $\sigma\prec\lambda$ with $\sigma(a)\neq0$ there is a unitary operator $U\colon H_{\pi_0}\to H_\sigma$ with

$$
\|\sigma(q)U-U\pi_0(q)\|\leq\varepsilon\quad(q\in Q)\qquad\text{and}\qquad\|\sigma(x)U-U\pi_0(x)\|\leq\varepsilon\quad(x\in X).
$$

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_group_frame`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/MooreFrame.lean#L225-L294).
:::

:::{prf:proof}

The representation $\lambda$ of $C^*(G)$ is not zero. Let $\pi_0$ be the representation given by {prf:ref}`prop-rob-dimension`(b) for $\varphi=\lambda$. As in the proof of {prf:ref}`thm-rob-approximate-equivalence`, $\pi_0$ maps $C^*(G)$ onto $B(H_{\pi_0})$, so there is $e\in C^*(G)$ with $\pi_0(e)=1$. By {prf:ref}`lem-rob-multipliers`(b) and the compactness of $Q$ there are $g_1,\dots,g_m\in G$ such that every $q\in Q$ satisfies $\|qe-g_ie\|\leq\varepsilon/4$ for some $i$. Apply {prf:ref}`thm-rob-approximate-equivalence` to $\tau=\pi_0$, the set $\mathcal{R}$ of the irreducible $\sigma\prec\lambda$, the finite set $X\cup\{e,g_1e,\dots,g_me\}$ and $\varepsilon/4$. We obtain $a\in C^*(G)$ with $\pi_0(a)\neq0$. Then $\lambda(a)\neq0$, because $\pi_0\prec\lambda$. Let $\sigma\in\mathcal{R}$ with $\sigma(a)\neq0$, let $U$ be the unitary operator given by the theorem, and let $q\in Q$ and $i$ be as above. In the sequence of operators

$$
\sigma(q)U,\quad\sigma(q)\sigma(e)U=\sigma(qe)U,\quad\sigma(g_ie)U,\quad U\pi_0(g_ie),\quad U\pi_0(qe)=U\pi_0(q)
$$

the distance of any two consecutive members is at most $\varepsilon/4$; for the first two this follows from $\|\sigma(e)U-U\pi_0(e)\|\leq\varepsilon/4$ and $\pi_0(e)=1$.
:::

(sec-rob-classes)=
## Conjugacy classes in Moore groups

:::{prf:lemma} Traces
:label: lem-rob-traces

Let $E$ be a Hilbert space of finite dimension $n\geq1$ with an orthonormal basis $u_1,\dots,u_n$, and let $e_{ij}v=\langle v,u_j\rangle u_i$.

- (a) $\sum_{i,j}e_{ij}Te_{ji}=\operatorname{tr}(T)1$ for every linear operator $T$ on $E$.

- (b) Among any $n^2+1$ invertible operators $S_0,\dots,S_{n^2}$ on $E$ there are two with different indices $i,j$ and $|\operatorname{tr}(S_i^{-1}S_j)|\geq1/n$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.sum_inner_smul_eq_trace_smul`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/MooreConjugacyCounting.lean#L43-L51); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_one_div_le_norm_trace`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/MooreConjugacyCounting.lean#L55-L97).
:::

:::{prf:proof}

(a) We have $e_{ij}Te_{ji}=\langle Tu_j,u_j\rangle e_{ii}$.

(b) The space of the operators on $E$ has dimension $n^2$, so there is a relation $\sum_j\alpha_jS_j=0$ with coefficients that are not all zero. Let $|\alpha_i|$ be the largest of the numbers $|\alpha_j|$. Multiply the relation by $S_i^{-1}$ and take traces. This gives

$$
n=\operatorname{tr}(1)=-\sum_{j\neq i}\frac{\alpha_j}{\alpha_i}\operatorname{tr}(S_i^{-1}S_j)\leq\sum_{j\neq i}|\operatorname{tr}(S_i^{-1}S_j)| .
$$

One of the $n^2$ summands on the right is at least $n/n^2$.
:::

:::{prf:definition} Trace operators
:label: def-rob-trace-operator

Let $b=(b_{ij})_{1\leq i,j\leq n}$ be a matrix of elements of $C^*(G)$ and $g\in G$. For every unitary representation $\sigma$ of $G$ let

$$
E^b_\sigma(g)=\sum_{i,j=1}^n\sigma(b_{ij})\sigma(g)\sigma(b_{ij})^* .
$$

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.traceOperator`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/MooreConjugacyCounting.lean#L172-L174).
:::

By {prf:ref}`lem-rob-multipliers`(a) the family $(E^b_\sigma(g))_\sigma$ is a multiplier, and for $\xi\in H_\sigma$

$$
\langle E^b_\sigma(g)\xi,\xi\rangle=\sum_{i,j}\langle\sigma(g)\eta_{ij},\eta_{ij}\rangle\qquad\text{with }\eta_{ij}=\sigma(b_{ij})^*\xi .
$$

:::{prf:proposition} Vectors on which trace operators behave like traces
:label: prop-rob-trace-frame

Let $G$ be a Moore group and $\lambda$ a unitary representation of $G$ on a nonzero space. There are $n\geq1$ and a matrix $b=(b_{ij})_{1\leq i,j\leq n}$ over $C^*(G)$ such that for every $\theta>0$ there is a nonzero vector $\xi\in H_\lambda$ with the following properties, where $E(g)=E^b_\lambda(g)$.

- (a) $\|E(kgk^{-1})\xi-E(g)\xi\|\leq\theta\|\xi\|$ for all $g,k\in G$.

- (b) $\|E(1)\xi-n\xi\|\leq\theta\|\xi\|$.

- (c) Among any $n^2+1$ elements of $G$ there are two different ones, $x$ and $y$, with
$$
\|E(x^{-1}y)\xi\|\geq\frac{\|\xi\|}{4n(n^2+1)} .
$$

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_trace_frame`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/MooreConjugacyClasses.lean#L35-L172).
:::

:::{prf:proof}

Let $\pi_0$ be the representation of {prf:ref}`prop-rob-frame`, $n$ its dimension, $u_1,\dots,u_n$ an orthonormal basis of $H_{\pi_0}$, and $b_{ij}\in C^*(G)$ with $\pi_0(b_{ij})=e_{ij}$ as in {prf:ref}`lem-rob-traces`. Put $\beta=\sum_{i,j}(\|b_{ij}\|+1)$, let $\varepsilon>0$ with $2\varepsilon\beta\leq\min(\theta,1/n)$, and let $a$ be the element given by {prf:ref}`prop-rob-frame` for $\varepsilon$ and the set $X$ of the elements $b_{ij}$ and $b_{ij}^*$. Let $\sigma\prec\lambda$ be irreducible with $\sigma(a)\neq0$, and let $U$ be the corresponding unitary operator. The operator $\sigma(b_{ij})\sigma(g)\sigma(b_{ij})^*U$ differs from $\sigma(b_{ij})\sigma(g)Ue_{ji}$ by at most $\varepsilon\|b_{ij}\|$, and the latter differs from $Ue_{ij}\,U^*\sigma(g)U\,e_{ji}$ by at most $\varepsilon$. By {prf:ref}`lem-rob-traces`(a)

$$
\|E^b_\sigma(g)-\operatorname{tr}(\sigma(g))1\|\leq\varepsilon\beta\qquad(g\in G).
$$

As $\operatorname{tr}(\sigma(kgk^{-1}))=\operatorname{tr}(\sigma(g))$ and $\operatorname{tr}(\sigma(1))=n$, it follows that $\|E^b_\sigma(kgk^{-1})-E^b_\sigma(g)\|\leq\theta$ and $\|E^b_\sigma(1)-n\|\leq\theta$. If $x_0,\dots,x_{n^2}$ are elements of $G$, then by {prf:ref}`lem-rob-traces`(b) there are $i\neq j$ with $|\operatorname{tr}(\sigma(x_i^{-1}x_j))|\geq1/n$, and therefore

$$
\|E^b_\sigma(x_i^{-1}x_j)w\|\geq\frac{\|w\|}{2n}\qquad(w\in H_\sigma).
$$

The pair $(i,j)$ depends on $\sigma$. But in every case

$$
\frac{\|w\|^2}{4n^2}\leq\sum_{i\neq j}\|E^b_\sigma(x_i^{-1}x_j)w\|^2 .
$$

By {prf:ref}`prop-rob-transfer` the three inequalities hold for $\lambda$ on the range of $\lambda(a)$. This range is not zero. Let $\xi\neq0$ be one of its elements. It satisfies (a) and (b). One of the $n^2(n^2+1)$ summands $\|E(x_i^{-1}x_j)\xi\|^2$ is at least $\|\xi\|^2/(4n^4(n^2+1))$, and

$$
\frac{\|\xi\|}{2n^2\sqrt{n^2+1}}\geq\frac{\|\xi\|}{2n(n^2+1)},
$$

which gives (c).
:::

The *regular representation* $\lambda$ of $G$ on $L^2(G)$ is given by $(\lambda(x)\xi)(y)=\xi(x^{-1}y)$.

:::{prf:lemma} Coefficients vanish at infinity
:label: lem-rob-regular

Let $\lambda$ be the regular representation of a locally compact group $G$, $\xi,\eta\in L^2(G)$ and $\varepsilon>0$. There is a compact set $Q\subseteq G$ with $|\langle\lambda(x)\xi,\eta\rangle|<\varepsilon$ for all $x\in G\setminus Q$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_isCompact_regular_coefficient_lt`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/RegularRepresentation.lean#L129-L132).
:::

:::{prf:proof}

The square-integrable functions that vanish outside a compact set are dense in $L^2(G)$, and $|\langle\lambda(x)\xi,\eta\rangle|\leq\|\xi\|\|\eta\|$ for all $x$. So we may assume that $\xi$ and $\eta$ vanish outside compact sets $R$ and $S$. If $\langle\lambda(x)\xi,\eta\rangle\neq0$, there is $y\in S$ with $x^{-1}y\in R$, and $x\in SR^{-1}$.
:::

:::{prf:proposition} Elements with many separated conjugates
:label: prop-rob-long-classes

Let $\lambda$ be the regular representation of a locally compact group $G$, $b$ a square matrix over $C^*(G)$, $\theta>0$ and $\xi\in L^2(G)$ a nonzero vector such that the operators $E(g)=E^b_\lambda(g)$ satisfy

$$
\|E(kgk^{-1})\xi-E(g)\xi\|\leq\theta\|\xi\|\qquad(g,k\in G).
$$

There are a compact set $K_0\subseteq G$ and a number $L$ such that $\|E(a^{-1})\xi\|\leq2\theta\|\xi\|$ for every $a\in G$ whose conjugates are separated modulo $K_0$ by a set of $L+1$ elements.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_isCompact_norm_traceOperator_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/MooreConjugacyClasses.lean#L179-L262).
:::

:::{prf:proof}

Let $\eta_{ij}=\lambda(b_{ij})^*\xi$ and $\delta>0$. By {prf:ref}`lem-rob-regular` there is a compact set $K_0$ with $|\langle\lambda(g)\eta_{ij},\eta_{ij}\rangle|\leq\delta$ for all $i,j$ and $g\notin K_0$. Let $s$ be a set of $N$ elements that separates the conjugates of $a$ modulo $K_0$, and $x_c=cac^{-1}$ for $c\in s$. Then $x_dx_c^{-1}\notin K_0$ for $c\neq d$, so

$$
\Bigl\|\sum_{c\in s}\lambda(x_c^{-1})\eta_{ij}\Bigr\|^2=\sum_{c,d\in s}\langle\lambda(x_dx_c^{-1})\eta_{ij},\eta_{ij}\rangle\leq N\|\eta_{ij}\|^2+N^2\delta .
$$

As $E(g)\xi=\sum_{i,j}\lambda(b_{ij})\lambda(g)\eta_{ij}$, we obtain

$$
\Bigl\|\frac1N\sum_{c\in s}E(x_c^{-1})\xi\Bigr\|\leq\sum_{i,j}\|b_{ij}\|\Bigl(\frac{\|\eta_{ij}\|^2}N+\delta\Bigr)^{1/2} .
$$

If $\delta$ is small enough and $N=L+1$ is large enough, the right-hand side is at most $\theta\|\xi\|$. The elements $x_c^{-1}$ are conjugates of $a^{-1}$. By hypothesis each vector $E(x_c^{-1})\xi$, and hence also their mean value, has distance at most $\theta\|\xi\|$ from $E(a^{-1})\xi$.
:::

:::{prf:theorem} Conjugacy classes in Moore groups
:label: thm-rob-conjugacy

Let $G$ be a Moore group.

- (a) There are a compact set $K_0\subseteq G$ and numbers $r$ and $L$ such that among any $r$ elements of $G$ there are two different ones, $x$ and $y$, for which no set of $L+1$ elements separates the conjugates of $x^{-1}y$ modulo $K_0$.

- (b) $G$ has a bounded invariant neighbourhood.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_isCompact_not_separatesConjugates`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/MooreConjugacyClasses.lean#L268-L287); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_isBoundedInvariantNhd_of_isMoore`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/MooreConjugacyClasses.lean#L292-L370).
:::

:::{prf:proof}

Let $\lambda$ be the regular representation of $G$, and let $n$ and $b$ be as in {prf:ref}`prop-rob-trace-frame`.

(a) Let $\theta>0$ with $2\theta<1/(4n(n^2+1))$, and let $\xi$ be the corresponding vector. Let $K_0$ and $L$ be as in {prf:ref}`prop-rob-long-classes`, and $r=n^2+1$. Among $r$ elements of $G$ there are two different ones, $x$ and $y$, with $\|E(y^{-1}x)\xi\|>2\theta\|\xi\|$. As $y^{-1}x=(x^{-1}y)^{-1}$, no set of $L+1$ elements separates the conjugates of $x^{-1}y$ modulo $K_0$.

(b) Let $\xi$ be the vector for $\theta=1/8$, and $\varphi(g)=\langle E(g)\xi,\xi\rangle$. The function $\varphi$ is a sum of coefficients $\langle\lambda(g)\eta,\eta\rangle$. So it is continuous, $\varphi(g^{-1})=\overline{\varphi(g)}$, and by {prf:ref}`lem-rob-regular` the set of all $g$ with $|\varphi(g)|\geq\|\xi\|^2/2$ is compact. Let $S$ be the set of all $g\in G$ with $|\varphi(kgk^{-1})|\geq\|\xi\|^2/2$ for all $k\in G$. It is contained in this compact set, and it is invariant under inversion and conjugation. By (b) of {prf:ref}`prop-rob-trace-frame`, $|\varphi(1)|\geq(n-\frac18)\|\xi\|^2\geq\frac78\|\xi\|^2$. So $|\varphi(g)|\geq\frac34\|\xi\|^2$ for all $g$ in a neighbourhood of $1$, and for these $g$ and all $k$ we have $|\varphi(kgk^{-1})|\geq(\frac34-\frac18)\|\xi\|^2$. Therefore $S$ is a neighbourhood of $1$.
:::

:::{prf:corollary} The subgroup $G_{\mathrm{FC}}$
:label: cor-rob-fc

In a Moore group $G$ the elements whose conjugacy class has compact closure form an open subgroup $G_{\mathrm{FC}}$ of finite index.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.isOpen_relativelyCompactConjugacySubgroup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/MooreCompactCommutator.lean#L224-L232); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.finiteIndex_relativelyCompactConjugacySubgroup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/MooreCompactCommutator.lean#L237-L256).
:::

:::{prf:proof}

If $C$ and $D$ are the conjugacy classes of $x$ and $y$, the class of $xy^{-1}$ is contained in $CD^{-1}$. So $G_{\mathrm{FC}}$ is a subgroup. It contains the bounded invariant neighbourhoods of $G$, so it is open by {prf:ref}`thm-rob-conjugacy`(b).

Let $K_0$, $r$ and $L$ be as in {prf:ref}`thm-rob-conjugacy`(a). Let $a\in G$ be an element whose conjugates are not separated modulo $K_0$ by any set of $L+1$ elements. Choose a set $s$ with the largest possible number of elements that separates them. For every $g\in G$ there is $c\in s$ such that $gag^{-1}$ belongs to the compact set $(K_0\cup K_0^{-1}\cup\{1\})cac^{-1}$. So $a\in G_{\mathrm{FC}}$. Consequently, among any $r$ elements of $G$ there are two different ones, $x$ and $y$, with $x^{-1}y\in G_{\mathrm{FC}}$, and the index of $G_{\mathrm{FC}}$ is less than $r$.
:::

(sec-rob-compact)=
## Groups with relatively compact commutators

By the preceding results a Moore group has a subgroup of finite index whose commutators lie in a compact set. It is a further step to show that the products of any number of commutators lie in a compact set. For this we use that a unitary representation that is close to $\pi_0$ on all commutators and on finitely many further elements is close to $\pi_0$ on the whole commutator subgroup.

:::{prf:lemma} Burnside
:label: lem-rob-burnside

If $\pi$ is an irreducible unitary representation of a group on a finite-dimensional space, then the operators $\pi(g)$ span $B(H_\pi)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.mem_span_range_op`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/MooreCompactCommutator.lean#L43-L72).
:::

:::{prf:proof}

The span of the operators $\pi(g)$ is closed under products and adjoints and has finite dimension, so it is a C*-algebra. It acts irreducibly on $H_\pi$. By {prf:ref}`thm-kte-density` it is dense in $B(H_\pi)$, and it is closed.
:::

:::{prf:lemma} Three estimates
:label: lem-rob-three

Let $E$ be a Hilbert space of finite dimension $n\geq1$.

- (a) Let $(T_x)_{x\in X}$ be a family of operators that spans $B(E)$. There are a finite set $F\subseteq X$ and a constant $C\geq0$ such that for every $\varepsilon\geq0$ and every operator $W$ on $E$ with $\|WT_x-T_xW\|\leq\varepsilon$ for all $x\in F$ there is $z\in\mathbb{C}$ with $\|W-z1\|\leq C\varepsilon$.

- (b) There is $s>0$ such that $|z-1|\leq2|z^n-1|$ for all $z\in\mathbb{C}$ with $|z-1|<s$.

- (c) For every $\omega>0$ there is $\delta>0$ such that $|\det(S)-\det(T)|<\omega$ for all operators $S,T$ on $E$ with $\|S\|,\|T\|\leq2$ and $\|S-T\|<\delta$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_norm_sub_smul_one_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/CommutatorRigidity.lean#L68-L108); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_norm_sub_one_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/CommutatorRigidity.lean#L112-L125); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_norm_det_sub_lt`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/CommutatorRigidity.lean#L129-L138).
:::

:::{prf:proof}

(a) Let $e_{ij}$ be the matrix units of an orthonormal basis. By {prf:ref}`lem-rob-traces`(a), applied to $W$ and to $1$,

$$
\operatorname{tr}(W)1-nW=\sum_{i,j}(e_{ij}W-We_{ij})e_{ji} .
$$

So $\|W-\frac1n\operatorname{tr}(W)1\|\leq\frac1n\sum_{i,j}\|e_{ij}W-We_{ij}\|$. Each $e_{ij}$ is a linear combination of finitely many $T_x$, and the assertion follows.

(b) The quotient $(z^n-1)/(z-1)=1+z+\dots+z^{n-1}$ tends to $n\geq1$ for $z\to1$.

(c) The determinant is uniformly continuous on compact sets.
:::

:::{prf:theorem} Rigidity on the commutator subgroup
:label: thm-rob-rigidity

Let $\Gamma$ be a group, $S_0\colon\Gamma\to U(E)$ a homomorphism into the unitary group of a nonzero finite-dimensional Hilbert space $E$ such that the operators $S_0(g)$ span $B(E)$, and $\rho>0$. There are $\varepsilon>0$ and a finite set $F\subseteq\Gamma$ such that every homomorphism $S\colon\Gamma\to U(E)$ with

$$
\|S([g,x])-S_0([g,x])\|\leq\varepsilon\quad(g,x\in\Gamma)\qquad\text{and}\qquad\|S(q)-S_0(q)\|\leq\varepsilon\quad(q\in F)
$$

satisfies $\|S(h)-S_0(h)\|\leq\rho$ for all $h\in[\Gamma,\Gamma]$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_commutator_rigidity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/CommutatorRigidity.lean#L149-L299).
:::

:::{prf:proof}

Let $n=\dim E$. Let $F$ and $C$ be as in {prf:ref}`lem-rob-three`(a) for the family $(S_0(g))_{g\in\Gamma}$ and $s$ as in (b). We may assume that $\rho\leq1/4$ and $\rho\leq s/2$. Let $\delta$ be as in (c) for $\omega=\rho/4$, and choose $\varepsilon>0$ with

$$
\varepsilon+3C\varepsilon<\tfrac s2,\qquad3C\varepsilon<\delta,\qquad3C\varepsilon\leq\tfrac\rho2,\qquad\varepsilon+3C\varepsilon\leq\tfrac14 .
$$

Every element of $[\Gamma,\Gamma]$ is a product of commutators, because $[x,y]^{-1}=[y,x]$. We prove the inequality for $h$ by induction on the number of factors. It holds for $h=1$. Let $h=h'c$, where $c$ is a commutator and $\|S(h')-S_0(h')\|\leq\rho$. Then $\|S(h)-S_0(h)\|\leq\rho+\varepsilon$. So the unitary operator $W=S_0(h)^{-1}S(h)$ satisfies $\|W-1\|\leq\rho+\varepsilon$.

Let $q\in F$ and $\kappa=[q,h]$, so that $qhq^{-1}=\kappa h$. The operator $S_0(q)S(h)S_0(q)^{-1}$ has distance at most $2\varepsilon$ from $S(qhq^{-1})=S(\kappa)S(h)$, and hence distance at most $3\varepsilon$ from $S_0(\kappa)S(h)$. Therefore $S_0(q)WS_0(q)^{-1}=S_0(\kappa h)^{-1}S_0(q)S(h)S_0(q)^{-1}$ has distance at most $3\varepsilon$ from $S_0(\kappa h)^{-1}S_0(\kappa)S(h)=W$, and $\|WS_0(q)-S_0(q)W\|\leq3\varepsilon$. By the choice of $F$ and $C$ there is $z\in\mathbb{C}$ with $\|W-z1\|\leq3C\varepsilon$. Then $|z-1|\leq\rho+\varepsilon+3C\varepsilon<s$ and $|z|\leq2$.

The determinants of $S(h)$ and $S_0(h)$ are $1$, because $h$ is a product of commutators. So $\det W=1$, and $|z^n-1|=|\det(z1)-\det(W)|<\rho/4$. By (b) of {prf:ref}`lem-rob-three`, $|z-1|\leq2|z^n-1|\leq\rho/2$. Consequently $\|S(h)-S_0(h)\|=\|W-1\|\leq3C\varepsilon+\rho/2\leq\rho$.
:::

:::{prf:theorem} Compactness of the commutator subgroup
:label: thm-rob-compact-commutators

Let $G$ be a Moore group all of whose commutators lie in a compact set $K\subseteq G$. Then $\overline{[G,G]}$ is compact.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.isCompact_closure_commutator_of_isCompact`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/MooreCompactCommutator.lean#L84-L187).
:::

:::{prf:proof}

Let $\lambda$ be the regular representation of $G$ and $\pi_0$ the representation of {prf:ref}`prop-rob-frame`. By {prf:ref}`lem-rob-burnside` we can apply {prf:ref}`thm-rob-rigidity` to $S_0=\pi_0$ and $\rho=1/8$. Let $\varepsilon$ and $F$ be as in that theorem, and let $a$ be the element given by {prf:ref}`prop-rob-frame` for $Q=K\cup F$, $X=\varnothing$ and $\varepsilon$. Let $\sigma\prec\lambda$ be irreducible with $\sigma(a)\neq0$, and let $U$ be the corresponding unitary operator. The homomorphism $S(g)=U^*\sigma(g)U$ satisfies the hypotheses of {prf:ref}`thm-rob-rigidity`. So $\|U^*\sigma(h)U-\pi_0(h)\|\leq1/8$ for all $h\in[G,G]$. If $g,h\in[G,G]$ satisfy $\|\pi_0(g)-\pi_0(h)\|\leq1/8$, then $\|\sigma(g)-\sigma(h)\|\leq3/8$ for all these $\sigma$.

As $\lambda(a)\neq0$, there is a nonzero vector $\xi$ in the range of $\lambda(a)$. By {prf:ref}`prop-rob-transfer`, applied to the multipliers $(\sigma(g)-\sigma(h))$ and $(\frac12)$, we have

$$
g,h\in[G,G],\quad\|\pi_0(g)-\pi_0(h)\|\leq\tfrac18\qquad\Longrightarrow\qquad\|\lambda(h^{-1}g)\xi-\xi\|=\|\lambda(g)\xi-\lambda(h)\xi\|\leq\tfrac12\|\xi\| .
$$

In this case $|\langle\lambda(h^{-1}g)\xi,\xi\rangle|\geq\frac12\|\xi\|^2$, and by {prf:ref}`lem-rob-regular` $h^{-1}g$ belongs to a compact set $Q'$ that does not depend on $g$ and $h$. The set $\pi_0([G,G])$ is a bounded subset of a finite-dimensional space. So there are finitely many $h_1,\dots,h_m\in[G,G]$ such that every $g\in[G,G]$ satisfies $\|\pi_0(g)-\pi_0(h_i)\|\leq1/8$ for some $i$. Hence $[G,G]\subseteq h_1Q'\cup\dots\cup h_mQ'$.
:::

:::{prf:theorem} Necessity of Robertson's condition
:label: thm-rob-necessity

Every Moore group $G$ has a closed normal subgroup $N$ of finite index such that $\overline{[N,N]}$ is compact.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_closed_normal_finiteIndex_isCompact_commutator`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/MooreCompactCommutator.lean#L287-L344).
:::

:::{prf:proof}

By {prf:ref}`cor-rob-fc` the subgroup $\Gamma=G_{\mathrm{FC}}$ is open and of finite index. It is closed, its conjugacy classes have compact closure in $\Gamma$, and it is a Moore group by {prf:ref}`thm-mfi-moore`. By {prf:ref}`thm-rob-conjugacy`, applied to $\Gamma$, the hypotheses of {prf:ref}`thm-rob-neumann` are satisfied. So there are a subgroup $N_1$ of finite index in $\Gamma$ and a compact set $C$ with $[g,x]\in C$ for $g\in\Gamma$ and $x\in N_1$. The closure $M$ of $N_1$ in $\Gamma$ is a closed subgroup of finite index, hence open, and its commutators belong to $C$ by continuity. By {prf:ref}`thm-mfi-moore` $M$ is a Moore group, and by {prf:ref}`thm-rob-compact-commutators` $\overline{[M,M]}$ is compact. The intersection $N$ of the finitely many conjugates of $M$ in $G$ is a closed normal subgroup of finite index, and $[N,N]\subseteq[M,M]$.
:::

(sec-rob-sufficiency)=
## Sufficiency

:::{prf:lemma} Nonzero integrals
:label: lem-rob-nonzero-integral

Let $K$ be a compact group with normalised Haar measure $dk$, let $j\colon K\to C$ be a continuous injective homomorphism into a locally compact group $C$, and let $h\colon K\to\mathbb{C}$ be a continuous function with $\operatorname{Re}h(1)>0$. There are an irreducible unitary representation $\sigma$ of $C$ and a vector $w\in H_\sigma$ with

$$
\int_Kh(k)\sigma(j(k))w\,dk\neq0 .
$$

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_irreducible_integral_ne_zero`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/TakahashiMoore.lean#L134-L233).
:::

:::{prf:proof}

Suppose that all these integrals vanish. Let $a\in C^*(C)$. By {prf:ref}`lem-rob-multipliers`(b) the function $k\mapsto j(k)a$ is continuous, and we can form the element $z=\int_Kh(k)\,j(k)a\,dk$ of $C^*(C)$. It satisfies $\sigma(z)=\int_Kh(k)\sigma(j(k))\sigma(a)\,dk=0$ for every irreducible unitary representation $\sigma$ of $C$. So $z=0$ by {prf:ref}`thm-prm-norm-attained`. For the regular representation $\lambda$ of $C$ it follows that $\int_Kh(k)\lambda(j(k))w\,dk=0$ for all vectors $w=\lambda(a)v$. These vectors span a dense subspace of $L^2(C)$ ({prf:ref}`lem-igf-approximate-unit`), so the integral vanishes for all $w\in L^2(C)$.

Let $\delta=\frac12\operatorname{Re}h(1)$. As $j$ is a homeomorphism onto its image, there is a neighbourhood $O$ of $1$ in $C$ such that $\operatorname{Re}h(k)>\delta$ for all $k$ with $j(k)\in O$. Let $V$ be a compact neighbourhood of $1$ in $C$ with $VV^{-1}\subseteq O$ and $w$ its indicator function. The coefficient $r(c)=\langle\lambda(c)w,w\rangle$ is the Haar measure of $cV\cap V$. It is continuous and nonnegative, it is zero for $c\notin O$, and $r(1)>0$. Therefore

$$
0=\operatorname{Re}\int_Kh(k)\,r(j(k))\,dk\geq\delta\int_Kr(j(k))\,dk>0,
$$

a contradiction.
:::

:::{prf:theorem} Sufficiency of Robertson's condition
:label: thm-rob-sufficiency

Let $L$ be a topological group that admits a continuous injective homomorphism $f$ into a compact group $C$ and for which $\overline{[L,L]}$ is compact. Then every irreducible unitary representation of $L$ is finite dimensional.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.isMooreGroup_of_compact_commutator_closure`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/TakahashiMoore.lean#L268-L303).
:::

:::{prf:proof}

The group $K=\overline{[L,L]}$ is a compact normal subgroup of $L$, and $L/K$ is Abelian. Let $\tau$ be an irreducible unitary representation of $L$ and $v\in H_\tau$ a nonzero vector. The function $h(k)=\langle v,\tau(k)v\rangle$ is continuous on $K$, and $h(1)>0$. By {prf:ref}`lem-rob-nonzero-integral`, applied to $f|_K$, there are an irreducible unitary representation $\sigma$ of $C$ and $w\in H_\sigma$ such that $w'=\int_Kh(k)\sigma(f(k))w\,dk$ is not zero. By {prf:ref}`thm-cpd-finite-dimensional` $\sigma$ is finite dimensional. The operator

$$
A\xi=\int_K\langle\xi,\sigma(f(k))w\rangle\,\tau(k)v\,dk\qquad(\xi\in H_\sigma)
$$

satisfies $A\sigma(f(k))=\tau(k)A$ for $k\in K$ by {prf:ref}`lem-cpd-average`, and $\langle A\xi,v\rangle=\langle\xi,w'\rangle$, so $A\neq0$. Thus $\operatorname{Hom}_K(\sigma\circ f,\tau)\neq0$, and by {prf:ref}`thm-cba-finite-dimensional` $\tau$ is finite dimensional.
:::

(sec-rob-theorem)=
## Robertson's theorem

:::{prf:proposition} Embedding in compact groups
:label: prop-rob-embedding

Let $G$ be a locally compact group.

- (a) For every $g\in G$ with $g\neq1$ there is an irreducible unitary representation $\sigma$ of $G$ with $\sigma(g)\neq1$.

- (b) If $G$ is a Moore group, then $G$ admits a continuous injective homomorphism into a compact group.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Topology.exists_irreducible_unitary_separating`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Staging/PedersenFellMooreRanksAThmRobertson/MooreGroups.lean#L206-L216); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Topology.isMaximallyAlmostPeriodic_of_isMoore`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Staging/PedersenFellMooreRanksAThmRobertson/MooreGroups.lean#L257-L265).
:::

:::{prf:proof}

(a) Let $\lambda$ be the regular representation. If $V$ is a compact neighbourhood of $1$ with $gV\cap V=\varnothing$, then $\lambda(g)$ does not fix the indicator function of $V$, so $\lambda(g)\neq1$. By {prf:ref}`lem-igf-approximate-unit` there is $a\in C^*(G)$ with $\lambda(g)\lambda(a)\neq\lambda(a)$, that is, $ga-a\neq0$ in the notation of {prf:ref}`lem-rob-multipliers`(b). By {prf:ref}`thm-prm-norm-attained` there is an irreducible $\sigma$ with $\sigma(g)\sigma(a)\neq\sigma(a)$.

(b) Choose one representation $\sigma$ from each class in $\widehat G$. The unitary groups $U(H_\sigma)$ are compact, because the spaces $H_\sigma$ are finite dimensional, and $g\mapsto(\sigma(g))_\sigma$ is a continuous homomorphism into their product. It is injective by (a).
:::

:::{prf:proposition} Dense subgroups
:label: prop-rob-dense

Let $G$ be a locally compact group with a dense subgroup $H$ such that $H$ admits a continuous injective homomorphism into a compact group and $[H,H]$ has compact closure in $H$. Then $G$ admits a continuous injective homomorphism into a compact group, and $\overline{[G,G]}$ is compact and contained in $H$.

Formalised in part in the PaperFormalizer toolkit as [`Toolkit.Tricks.Topology.StructuralSupport.dense_compact_derivedClosure_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Staging/PedersenFellMooreRanksAThmRobertson/DenseCompactEmbedding.lean#L67-L99); Formalised in part in the PaperFormalizer toolkit as [`Toolkit.Tricks.Topology.StructuralSupport.dense_compact_embedding_product`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Staging/PedersenFellMooreRanksAThmRobertson/DenseCompactEmbedding.lean#L103-L133).
:::

:::{prf:proof}

Let $D\subseteq H$ be the closure of $[H,H]$ in $H$. It is a compact subgroup, hence closed in $G$. The map $(x,y)\mapsto[x,y]$ is continuous on $G\times G$ and maps the dense subset $H\times H$ into $D$. So $[G,G]\subseteq D$, and $\overline{[G,G]}$ is compact and contained in $H$.

Let $f\colon H\to C$ be a continuous injective homomorphism into a compact group. Compact groups are complete, so $f$ extends to a continuous homomorphism $\overline f\colon G\to C$. The group $G/\overline{[G,G]}$ is locally compact and Abelian. By {prf:ref}`thm-bgg-pontryagin-duality` its characters separate its points, so it admits a continuous injective homomorphism into a product $P$ of circle groups. Let $q\colon G\to P$ be the composition of this homomorphism with the quotient map. The homomorphism $g\mapsto(\overline f(g),q(g))$ from $G$ to $C\times P$ is injective: if $q(g)=1$, then $g\in\overline{[G,G]}\subseteq H$, and if also $\overline f(g)=f(g)=1$, then $g=1$.
:::

A subgroup of a topological group $G$ is called *characteristic* here if every automorphism of $G$ that is a homeomorphism maps it onto itself. In particular such a subgroup is normal.

:::{prf:theorem} Robertson, Theorem 1 of {cite}`Robertson1969`
:label: thm-rob-robertson

A locally compact group $G$ is a Moore group if and only if it has a characteristic subgroup $H$ of finite index that admits a continuous injective homomorphism into a compact group and whose commutator subgroup $[H,H]$ has compact closure in $H$. If $G$ is a Moore group, then $H=G_{\mathrm{FC}}$ has these properties.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.robertsonStatement`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/T4.lean#L26-L36); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Topology.isMoore_iff_exists_characteristic_finiteIndex`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Staging/PedersenFellMooreRanksAThmRobertson/MooreGroups.lean#L467-L480); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Topology.isTopologicallyCharacteristic_relativelyCompactConjugacySubgroup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Staging/PedersenFellMooreRanksAThmRobertson/MooreGroups.lean#L128-L133); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Topology.hasCompactCommutator_relativelyCompactConjugacySubgroup_of_isMoore`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Staging/PedersenFellMooreRanksAThmRobertson/MooreGroups.lean#L321-L352).
:::

:::{prf:proof}

Let $G$ be a Moore group. By {prf:ref}`cor-rob-fc` the subgroup $G_{\mathrm{FC}}$ is open and of finite index, and it is clearly characteristic. It is closed, and $\overline{[G_{\mathrm{FC}},G_{\mathrm{FC}}]}$ is compact by {prf:ref}`prop-akm-moore-commutators`, whose proof uses {prf:ref}`thm-rob-necessity`. The restriction to $G_{\mathrm{FC}}$ of the homomorphism of {prf:ref}`prop-rob-embedding`(b) is a continuous injective homomorphism into a compact group.

Conversely, let $H$ be a subgroup of finite index with the two properties. Its closure $L$ in $G$ is a closed subgroup of finite index, hence open. By {prf:ref}`prop-rob-dense`, $L$ admits a continuous injective homomorphism into a compact group, and $\overline{[L,L]}$ is compact. By {prf:ref}`thm-rob-sufficiency` $L$ is a Moore group, and by {prf:ref}`thm-mfi-moore` so is $G$.
:::

The proof of the converse does not use that $H$ is characteristic. So it suffices to find any subgroup of finite index with the two properties. Together with {prf:ref}`prop-rob-embedding`(a), the theorem gives a description of Moore groups as projective limits of finite extensions of groups with a large centre ({prf:ref}`thm-mpl-moore`).

:::{prf:example} Discrete and connected groups
:label: ex-rob-examples

(a) Let $G=\mathbb{Z}\rtimes\{1,-1\}$ be the infinite dihedral group, with the discrete topology. The conjugacy class of $(m,1)$ is $\{(m,1),(-m,1)\}$, and the class of $(m,-1)$ is infinite. So $G_{\mathrm{FC}}=\mathbb{Z}$. This group is Abelian and is contained in the compact group $\prod_n\mathbb{Z}/n\mathbb{Z}$. The commutator subgroup of $G$ itself is the infinite group $2\mathbb{Z}$. So one cannot take $H=G$ in {prf:ref}`thm-rob-robertson`.

(b) Let $G=\bigoplus_{i\in\mathbb{N}}S_3$ be the discrete group considered in the introduction. Its conjugacy classes are finite, so $G_{\mathrm{FC}}=G$, and $[G,G]=\bigoplus_{i\in\mathbb{N}}A_3$ is infinite. By {prf:ref}`prop-akm-moore-commutators` $G$ is not a Moore group. It is a dense subgroup of the compact group $\prod_{i\in\mathbb{N}}S_3$, which is a Moore group.

(c) Let $H$ be the quotient of the Heisenberg group by an infinite cyclic subgroup of its centre, as in {prf:ref}`ex-cba-heisenberg`. Its commutator subgroup is a circle group and hence compact. But $H$ has irreducible representations of infinite dimension. By {prf:ref}`thm-rob-sufficiency` $H$ admits no continuous injective homomorphism into a compact group.
:::

% formalisation-note
Every theorem, proposition, lemma and corollary of this entry is formalised in Lean in the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers) (commit `7d13ce2`, Lean 4.33.0 with Mathlib). The files `BoundedCommutators`, `ApproximateUnitaryEquivalence`, `GroupMultipliers`, `MooreFrame`, `RegularRepresentation`, `MooreConjugacyCounting`, `MooreConjugacyClasses`, `CommutatorRigidity`, `MooreCompactCommutator` and `TakahashiMoore` of `Papers/PedersenFellMooreRanks/Helpers` contain the proofs of [](#sec-rob-commutators) to [](#sec-rob-sufficiency). The results of [](#sec-rob-theorem) are in the modules `DenseCompactEmbedding` and `MooreGroups` of `Toolkit/Staging/PedersenFellMooreRanksAThmRobertson`. The code contains no `sorry`, and the results depend on no axioms other than `propext`, `Classical.choice` and `Quot.sound`. In the formalisation the elements that separate the conjugates of a group element form a finite set of group elements, as in {prf:ref}`def-rob-separated`, families of representations of a C*-algebra are indexed by a type together with a condition on the indices, and groups, C*-algebras and Hilbert spaces belong to the same universe. In the formal version of {prf:ref}`prop-rob-dense` the homomorphism of the Abelian group $G/\overline{[G,G]}$ into a compact group is a hypothesis, which is verified in the proof of {prf:ref}`thm-rob-robertson`. The examples are not formalised. Until December 2026 the formalisation of the paper on Moore groups assumed Robertson's theorem as an axiom.
