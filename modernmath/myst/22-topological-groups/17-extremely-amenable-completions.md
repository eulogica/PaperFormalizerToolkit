---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-eac-completions)=
# Extremely amenable completions of countable Abelian groups

A topological group is extremely amenable if each of its continuous actions on a non-empty compact Hausdorff space has a fixed point ({prf:ref}`def-uvg-extremely-amenable`). A discrete group $G\neq0$ is never extremely amenable, since it acts on its Stone–\v{C}ech compactification without fixed points. The situation changes if $G$ is given a coarser group topology. For a countable Abelian group $G$ such topologies are defined by values, that is, by functions $\lambda\colon G\to[0,\infty)$ for which $d(x,y)=\lambda(x-y)$ is an invariant metric ({prf:ref}`def-uvg-value`). The completion of $G$ for this metric is a Polish Abelian group, and one can ask for which values it is extremely amenable.

Even for $G=\mathbb{Z}$ it is not obvious that there are any such values. They were first found by Glasner {cite}`Glasner1998`, and independently by Furstenberg and Weiss. Melleray and Tsankov proved that they are typical {cite}`MellerayTsankov2013`: the values on $\mathbb{Z}$ with extremely amenable completion form a dense $G_\delta$ subset of the Polish space of all values. The same holds for every countable Abelian group that is not of bounded exponent, and for groups of bounded exponent under a condition on the number of cyclic summands ({prf:ref}`thm-eac-melleray-tsankov`). If this condition fails, then no completion is extremely amenable ({prf:ref}`rem-eac-necessary`). So for every countable Abelian group there are either generically many such values or none.

The proof of Melleray and Tsankov studies generic homomorphisms from $G$ to the isometry group of the Urysohn space. This entry gives a direct proof. First, extreme amenability of the completion is expressed by a condition on the finite subsets of $G$: every Lipschitz map from a suitable finite set $B$ to a cube is almost constant on a translate of a given finite set $A$ ({prf:ref}`thm-eac-oscillation`). It follows that the set of values in question is a $G_\delta$ set. To prove that it is dense, we approximate a given value $\lambda$ on a finite set. This is done with homomorphisms $\pi_1,\ldots,\pi_m$ from $G$ to a torus, by taking the mean of the values that they induce. For large $m$ the group $G$ then contains an approximate copy of a finite group $S^m$ in which the distance of two points is small if they differ in one coordinate only. On such a product Lipschitz functions are almost constant on a large set, by an elementary form of concentration of measure ({prf:ref}`lem-eac-variance`).

This entry contains:

- [](#sec-eac-oscillation): the oscillation condition and its equivalence with extreme amenability ({prf:ref}`thm-eac-oscillation`);

- [](#sec-eac-characters): homomorphisms from countable Abelian groups to tori ({prf:ref}`lem-eac-characters`);

- [](#sec-eac-generic): approximation of values, and the theorem of Melleray and Tsankov ({prf:ref}`thm-eac-melleray-tsankov`).

(sec-eac-oscillation)=
## The oscillation condition

:::{prf:definition} Oscillation condition
:label: def-eac-oscillation

Let $G$ be an Abelian group and let $\lambda$ be a value on $G$. Let $k,L\in\mathbb{N}$, let $A\subseteq G$ be finite and let $\varepsilon>0$. A finite set $B\subseteq G$ is *$(k,L,A,\varepsilon)$-good* for $\lambda$ if for every map $f=(f_1,\ldots,f_k)\colon B\to[0,1]^k$ with

$$
|f_i(x)-f_i(y)|\leq L\lambda(x-y)\qquad(x,y\in B,\ 1\leq i\leq k)
$$

there is $c\in G$ such that $c+A\subseteq B$ and $|f_i(c+a)-f_i(c+b)|<\varepsilon$ for all $a,b\in A$ and all $i$. The value $\lambda$ satisfies the *oscillation condition* if for all $k$, $L$, $A$ and $\varepsilon$ there is a $(k,L,A,\varepsilon)$-good set.

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.OscGood`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/NiemiecUniversalGroups260925151v1/Helpers/OscillationCriterion.lean#L31-L34); Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.HasOscillation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/NiemiecUniversalGroups260925151v1/Helpers/OscillationCriterion.lean#L84-L85).
:::

It is enough to consider $\varepsilon=1/(n+1)$ with $n\in\mathbb{N}$. So there are only countably many conditions if $G$ is countable.

:::{prf:theorem} Extreme amenability and oscillation
:label: thm-eac-oscillation

Let $G$ be a countable Abelian group and let $\lambda$ be a value on $G$. The completion $\widehat{(G,\lambda)}$ is extremely amenable if and only if $\lambda$ satisfies the oscillation condition.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.extremelyAmenable_valuedCompletion_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/NiemiecUniversalGroups260925151v1/Helpers/GenericAmenability.lean#L435-L438); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.NiemiecUniversalGroups260925151v1.hasOscillation_of_extremelyAmenable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/NiemiecUniversalGroups260925151v1/Helpers/OscillationCriterion.lean#L106-L290); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.NiemiecUniversalGroups260925151v1.extremelyAmenable_of_hasOscillation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/NiemiecUniversalGroups260925151v1/Helpers/OscillationCriterion.lean#L294-L421).
:::

:::{prf:proof}

Let $\widehat G=\widehat{(G,\lambda)}$, and denote the value on $\widehat G$ by $\lambda$ as well.

Assume that $\lambda$ satisfies the oscillation condition, and let $\widehat G$ act continuously on a compact Hausdorff space $X\neq\emptyset$. We write the action as $(g,x)\mapsto gx$. We claim that for all continuous functions $\varphi_1,\ldots,\varphi_k\colon X\to[0,1]$, every finite set $A\subseteq G$ and every $\varepsilon>0$ there is $x\in X$ with

$$
|\varphi_i(ax)-\varphi_i(x)|\leq\varepsilon\qquad(a\in A,\ 1\leq i\leq k).
$$

By compactness there is then a point $x$ with $\varphi(ax)=\varphi(x)$ for all $a\in G$ and all continuous functions $\varphi\colon X\to[0,1]$. This point is fixed by $G$, and by continuity it is fixed by $\widehat G$.

To prove the claim we may assume that $0\in A$. By compactness of $X$ there is $\delta>0$ with $|\varphi_i(gx)-\varphi_i(x)|\leq\varepsilon/3$ for all $i$, all $x\in X$ and all $g\in\widehat G$ with $\lambda(g)<\delta$. Let $L\in\mathbb{N}$ with $L\geq1/\delta$. Fix $x_0\in X$ and let $f_i(g)=\varphi_i(gx_0)$ for $g\in G$. For $g,h\in G$ we have

$$
f_i(g)\leq f_i(h)+L\lambda(g-h)+\varepsilon/3,
$$

because either $\lambda(g-h)<\delta$ or $L\lambda(g-h)\geq1$. The functions $F_i(g)=\inf_{h\in G}(f_i(h)+L\lambda(g-h))$ satisfy $f_i-\varepsilon/3\leq F_i\leq f_i$ and $|F_i(g)-F_i(h)|\leq L\lambda(g-h)$, and they have values in $[0,1]$. Let $B$ be $(k,L,A,\varepsilon/3)$-good. There is $c\in G$ with $|F_i(c+a)-F_i(c)|<\varepsilon/3$ for all $a\in A$ and all $i$. Then $|f_i(c+a)-f_i(c)|\leq\varepsilon$, and the point $x=cx_0$ has the required property.

Conversely assume that for some $k$, $L$, $A$ and $\varepsilon$ there is no good set. For a finite set $B\subseteq G$ let $C_B$ be the set of all maps $f\colon G\to[0,1]^k$ such that $|f_i(x)-f_i(y)|\leq L\lambda(x-y)$ for all $x,y\in B$ and all $i$, and such that for every $c\in G$ with $c+A\subseteq B$ there are $a,b\in A$ and $i$ with $|f_i(c+a)-f_i(c+b)|\geq\varepsilon$. The sets $C_B$ are closed in the compact space of all maps from $G$ to $[0,1]^k$. By assumption they are not empty, and they decrease if $B$ increases. So there is a map $f$ that belongs to all of them. This $f$ is Lipschitz with constant $L$ in every coordinate, and it extends to a map from $\widehat G$ to $[0,1]^k$ with the same property.

Let $S$ be the set of all maps $F\colon\widehat G\to[0,1]^k$ such that all $F_i$ are Lipschitz with constant $L$ and such that

$$
\text{for every }y\in\widehat G\text{ there are }a,b\in A\text{ and }i\text{ with }|F_i(y+a)-F_i(y+b)|\geq\varepsilon.
$$

For the topology of pointwise convergence $S$ is a compact Hausdorff space. The extension of $f$ belongs to $S$, since for every $y$ one of finitely many closed conditions holds and $G$ is dense in $\widehat G$. The group $\widehat G$ acts on $S$ by $(gF)(y)=F(y+g)$. This action is continuous because

$$
|F_i(y+g)-F'_i(y+g')|\leq L\lambda(g-g')+|F_i(y+g')-F'_i(y+g')|.
$$

A fixed point of the action is a constant map. But constant maps do not belong to $S$. So $\widehat G$ is not extremely amenable.
:::

:::{prf:proposition} The oscillation condition is a $G_\delta$ condition
:label: prop-eac-g-delta

Let $G$ be a countable Abelian group. For all $k$, $L$, $A$, $\varepsilon$ and every finite set $B\subseteq G$ the set of all $\lambda\in\mathfrak{M}_\infty(G)$ for which $B$ is $(k,L,A,\varepsilon)$-good is open. The set of all $\lambda\in\mathfrak{M}_\infty(G)$ that satisfy the oscillation condition is a $G_\delta$ set.

Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.NiemiecUniversalGroups260925151v1.isOpen_oscGood`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/NiemiecUniversalGroups260925151v1/Helpers/OscillationCriterion.lean#L38-L80); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.NiemiecUniversalGroups260925151v1.isGδ_hasOscillation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/NiemiecUniversalGroups260925151v1/Helpers/OscillationCriterion.lean#L89-L96).
:::

:::{prf:proof}

Consider the pairs $(\lambda,f)$ of a value $\lambda$ and a map $f\colon B\to[0,1]^k$ such that $|f_i(x)-f_i(y)|\leq L\lambda(x-y)$ for all $x,y\in B$ and all $i$, and such that $\max_{a,b,i}|f_i(c+a)-f_i(c+b)|\geq\varepsilon$ for every $c$ with $c+A\subseteq B$. They form a closed subset of $\mathfrak{M}_\infty(G)\times([0,1]^k)^B$. Its projection to the first factor is closed, because the second factor is compact, and it is the complement of the set in question. The second assertion follows, since there are countably many conditions with $\varepsilon=1/(n+1)$, and each of them defines a union of open sets.
:::

(sec-eac-characters)=
## Homomorphisms to tori

Let $\mathbb{T}=\mathbb{R}/\mathbb{Z}$, and let $\|x\|\in[0,1/2]$ be the distance of a real number that represents $x\in\mathbb{T}$ to the nearest integer. For a finite set $R$ let $\|x\|=\max_{r\in R}\|x_r\|$ for $x\in\mathbb{T}^R$. The group $\mathbb{T}$ is divisible. Therefore every homomorphism from a subgroup of an Abelian group $G$ to $\mathbb{T}$ extends to $G$, and the same holds for $\mathbb{R}$. The *exponent* of a group of bounded exponent is the least $e\geq1$ with $eG=0$. We use the multiplicities $m_G(p^n)$ and the exponent condition of {prf:ref}`def-uvg-prufer-multiplicity` and {prf:ref}`def-uvg-exponent-condition`. The next lemma is the only place where this condition is needed.

:::{prf:lemma} Independent homomorphisms
:label: lem-eac-characters

Let $G$ be an Abelian group that is unbounded, or of bounded exponent and satisfies the exponent condition. Let $R$ and $Q$ be finite sets, $\rho\colon G\to\mathbb{T}^R$ a homomorphism, $A\subseteq G$ finite and $\kappa>0$. Then there are homomorphisms $\chi_q\colon G\to\mathbb{T}$ for $q\in Q$ with the following properties.

- (a) $\|\chi_q(a)\|\leq\kappa$ for all $q\in Q$ and $a\in A$.

- (b) Let $x_q\in\mathbb{T}$ for $q\in Q$, and assume that every $x_q$ is a coordinate of an element of $\rho(G)$. Then there is $c\in G$ with $\|\rho(c)\|\leq\kappa$ and $\|\chi_q(c)-x_q\|\leq\kappa$ for all $q\in Q$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exists_independent_characters`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/NiemiecUniversalGroups260925151v1/Helpers/CircleCharacters.lean#L674-L695); Formalised in part in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exists_independent_of_unbounded`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/NiemiecUniversalGroups260925151v1/Helpers/CircleCharacters.lean#L360-L411); Formalised in part in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exists_independent_of_bounded`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/NiemiecUniversalGroups260925151v1/Helpers/CircleCharacters.lean#L628-L661).
:::

:::{prf:proof}

*Unbounded groups, one homomorphism.* Let $G$ be unbounded. We show first that for every $\kappa>0$ there is a homomorphism $\chi\colon G\to\mathbb{T}$ with $\|\chi(a)\|\leq\kappa$ for $a\in A$ such that for every $x\in\mathbb{T}$ there is $c\in G$ with $\|\rho(c)\|\leq\kappa$ and $\|\chi(c)-x\|\leq\kappa$.

Assume that there is an element $z\in G$ of infinite order. There is a homomorphism $h\colon G\to\mathbb{R}$ with $h(z)=1$. As $\mathbb{T}^R$ is compact, there is $N\in\mathbb{N}$ such that for every $l\in\mathbb{Z}$ there is $j\in\mathbb{Z}$ with $|j|\leq N$ and $\|l\rho(z)-j\rho(z)\|\leq\kappa$. Let $\theta>0$ be so small that $\theta(N+1)\leq\kappa$ and $\theta|h(a)|\leq\kappa$ for $a\in A$, and let $\chi(g)$ be the class of $\theta h(g)$. If $x$ is the class of $t\in\mathbb{R}$, let $l=\lfloor t/\theta\rfloor$, choose $j$ for this $l$ and put $c=(l-j)z$. Then $\|\rho(c)\|\leq\kappa$ and $|\theta h(c)-t|\leq|\theta l-t|+\theta|j|\leq\theta(1+N)\leq\kappa$.

Assume now that every element of $G$ has finite order. The subgroup $\Delta$ generated by $A$ is finite. Let $J\geq1/\kappa$ be a positive integer. By compactness of $\mathbb{T}^R$ there is $N$ such that for every $y\in\mathbb{T}^R$ there is $j$ with $1\leq j\leq N$ and $\|jy\|\leq\kappa/(2J)$. There is $g_0\in G$ with $ng_0\notin\Delta$ for $1\leq n\leq JN$, as otherwise $(JN)!\,|\Delta|$ annihilates $G$. Choose $j$ for $y=\rho(g_0)$ and let $g=jg_0$. Let $o$ be the order of $g$ modulo $\Delta$. Then $o>J$. Let $k=\lfloor o/J\rfloor\geq1$ and $\theta=k/o$. We have $1/(2J)\leq\theta\leq1/J$. Since $o\theta$ is an integer, there is a homomorphism $\chi\colon G\to\mathbb{T}$ that vanishes on $\Delta$ and maps $g$ to the class of $\theta$. Let $x\in\mathbb{T}$ be the class of $t\in[0,1)$, let $l=\lfloor t/\theta\rfloor\leq2J$ and $c=lg$. Then $\|\rho(c)\|\leq l\|\rho(g)\|\leq\kappa$ and $\|\chi(c)-x\|\leq\theta\leq1/J\leq\kappa$.

*Unbounded groups, several homomorphisms.* Let $Q=\{0,\ldots,M-1\}$, let $K\geq2/\kappa$ be an integer, and let $\chi$ be as above for the number $\kappa'=\kappa/(2K^M)$ in place of $\kappa$. We claim that the homomorphisms $\chi_q=K^q\chi$ have the required properties. For $a\in A$ we have $\|\chi_q(a)\|\leq K^q\kappa'\leq\kappa$. Let $x_0,\ldots,x_{M-1}\in\mathbb{T}$. There is $x\in\mathbb{T}$ with $\|K^qx-x_q\|\leq1/K$ for all $q$. This is proved by induction on $M$. If $y$ is such a point for $x_1,\ldots,x_{M-1}$, then the solutions $x$ of $Kx=y$ divide the circle into arcs of length $1/K$, so that one of them has distance at most $1/K$ to $x_0$. Now let $c\in G$ with $\|\rho(c)\|\leq\kappa'$ and $\|\chi(c)-x\|\leq\kappa'$. Then $\|\chi_q(c)-x_q\|\leq K^q\kappa'+1/K\leq\kappa$.

*Groups of bounded exponent.* Let $G$ have the exponent $e$ and satisfy the exponent condition. We proceed in three steps.

(1) *For every prime divisor $p$ of $e$ the group $(e/p)G$ is infinite.* Let $e=p^nu$ with $p\nmid u$. There is $x\in G$ with $y=(e/p)x\neq0$. Then $py=0$ and $y\in p^{n-1}G$. On the other hand $G[p]\cap p^nG=0$, because an element of this group is annihilated by $p$ and by $u$. So $m_G(p^n)>0$, and by the exponent condition $m_G(p^k)=\infty$ for some $k\geq n$. In particular $G[p]\cap p^{k-1}G$ is infinite. Multiplication by $u$ is bijective on $G[p]$ and maps this group to itself, so it is contained in $up^{k-1}G\subseteq up^{n-1}G=(e/p)G$.

(2) *Let $H$ be a subgroup of finite index and $\Delta$ a finite subgroup of $G$. There is $c\in H$ such that $kc\in\Delta$ implies $e\mid k$, for all $k\in\mathbb{Z}$.* Let $c\in H$ and assume that $kc\in\Delta$ for some $k$ not divisible by $e$. Then $dc\in\Delta$ for the greatest common divisor $d$ of $k$ and $e$. As $d\neq e$, the number $d$ divides $e/p$ for some prime divisor $p$ of $e$, and so $c$ belongs to the group $K_p=\{g\in G\mid(e/p)g\in\Delta\}$. If this happens for all $c\in H$, then $H$ is covered by the finitely many groups $K_p$, and $G$ is covered by finitely many cosets of them. By a theorem of B. H. Neumann {cite}`Neumann1954` one of the groups $K_p$ has finite index in $G$. Then $(e/p)G$ has a finite quotient by its finite subgroup $(e/p)G\cap\Delta$. So $(e/p)G$ is finite, in contradiction to (1).

(3) Let $Q=\{1,\ldots,M\}$. Note that a homomorphism from $G$ to $\mathbb{T}^R$ or to $\mathbb{T}$ has finite image, because its image is annihilated by $e$. So the kernels of such homomorphisms have finite index. By (2) we can choose elements $c_1,\ldots,c_M$ and homomorphisms $\chi_1,\ldots,\chi_M\colon G\to\mathbb{T}$ successively as follows. Let $\Delta_q$ be the finite group generated by $A$ and $c_1,\ldots,c_{q-1}$. The element $c_q$ belongs to the kernels of $\rho$ and of $\chi_1,\ldots,\chi_{q-1}$, and $kc_q\in\Delta_q$ implies $e\mid k$. The homomorphism $\chi_q$ vanishes on $\Delta_q$ and maps $c_q$ to the class of $1/e$. Then $\chi_q$ vanishes on $A$ and on $c_{q'}$ for all $q'\neq q$. If the elements $x_q$ are coordinates of elements of $\rho(G)$, then $ex_q=0$, and $x_q$ is the class of $n_q/e$ with $n_q\in\mathbb{Z}$. For $c=\sum_qn_qc_q$ we obtain $\rho(c)=0$ and $\chi_q(c)=x_q$.
:::

:::{prf:lemma} Values induced from tori
:label: lem-eac-torus

Let $\lambda$ be a value on an Abelian group $G$, let $D\subseteq G$ be finite and let $\Delta$ be the subgroup generated by $D$. Then there are a finite set $R$, a homomorphism $\rho\colon G\to\mathbb{T}^R$ such that $\rho(\Delta)$ is finite, a semivalue $t$ on $\mathbb{T}^R$ and a number $C\geq0$ with

$$
t(x)\leq C\|x\|\ \text{ for all }x\in\mathbb{T}^R\qquad\text{and}\qquad t(\rho(a))=\lambda(a)\ \text{ for all }a\in D.
$$

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exists_torus_seminorm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/NiemiecUniversalGroups260925151v1/Helpers/GenericAmenability.lean#L75-L208).
:::

:::{prf:proof}

We may assume that $0\notin D$. For $z\in\mathbb{Z}^D$ let $q(z)=\sum_{a\in D}z_aa\in\Delta$ and $w(z)=\sum_{a\in D}|z_a|\lambda(a)$. Then $w$ is a value on $\mathbb{Z}^D$ and $\lambda(q(z))\leq w(z)$. Let $\Lambda=\max_{a\in D}\lambda(a)$. There are only finitely many $z$ with $w(z)\leq\Lambda$. So the set $R$ of all elements $a-q(z)\neq0$ of $\Delta$ with $a\in D$ and $w(z)\leq\Lambda$ is finite.

The finitely generated group $\Delta$ is a direct sum of cyclic groups. Hence for every $x\in R$ there is a homomorphism $\chi_x\colon\Delta\to\mathbb{T}$ with finite image and $\chi_x(x)\neq0$. We extend $\chi_x$ to $G$. Let $\rho=(\chi_x)_{x\in R}$. Then $\rho(\Delta)$ is finite and $\rho(x)\neq0$ for $x\in R$. Choose $C\geq0$ with $C\|\rho(x)\|\geq\Lambda$ for all $x\in R$, and define

$$
t(y)=\inf_{z\in\mathbb{Z}^D}\bigl(C\|y-\rho(q(z))\|+w(z)\bigr)\qquad(y\in\mathbb{T}^R).
$$

This is a semivalue with $t(y)\leq C\|y\|$. Let $a\in D$. If $z$ is the basis vector that belongs to $a$, then $q(z)=a$ and $w(z)=\lambda(a)$. So $t(\rho(a))\leq\lambda(a)$. It remains to show that $C\|\rho(a-q(z))\|+w(z)\geq\lambda(a)$ for all $z$. This is clear if $w(z)>\Lambda$. If $a=q(z)$, then it follows from $\lambda(q(z))\leq w(z)$. In the remaining case $a-q(z)\in R$, and the first summand is at least $\Lambda$.
:::

(sec-eac-generic)=
## Generic values

:::{prf:lemma} Functions on a finite power
:label: lem-eac-variance

Let $S$ be a finite non-empty set, $m\in\mathbb{N}$ and $b\geq0$. Let $g\colon S^m\to\mathbb{R}$ be a function with $|g(s)-g(s')|\leq b$ whenever $s$ and $s'$ differ in at most one coordinate. Then there is $e\in\mathbb{R}$ with

$$
\frac1{|S|^m}\sum_{s\in S^m}(g(s)-e)^2\leq mb^2.
$$

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exists_sum_sq_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/NiemiecUniversalGroups260925151v1/Helpers/CubeConcentration.lean#L20-L85).
:::

:::{prf:proof}

For $0\leq j\leq m$ let $g_j(s)$ be the mean of $g$ over all points of $S^m$ with the same first $j$ coordinates as $s$. So $g_0$ is a constant $e$ and $g_m=g$. If $h$ is a function of the first $j-1$ coordinates, then $\sum_s(g_j(s)-g_{j-1}(s))h(s)=0$. Hence the differences $g_j-g_{j-1}$ are pairwise orthogonal in $\ell^2(S^m)$. Since $g_{j-1}(s)$ is the mean of the numbers $g_j(s')$ over the points $s'$ which differ from $s$ at most in the coordinate $j$, and these numbers differ from $g_j(s)$ by at most $b$, we have $|g_j-g_{j-1}|\leq b$. So the mean of $(g-e)^2=\bigl(\sum_j(g_j-g_{j-1})\bigr)^2$ is at most $mb^2$.
:::

:::{prf:corollary} A common point of concentration
:label: cor-eac-point

Let $S$ be a finite Abelian group, let $g_1,\ldots,g_k\colon S^m\to\mathbb{R}$ be functions as in {prf:ref}`lem-eac-variance`, let $d_1,\ldots,d_l\in S$ and let $\tau>0$ with $klmb^2<\tau^2$. Then there are $s\in S^m$ and $e_1,\ldots,e_k\in\mathbb{R}$ with

$$
|g_i(s_1+d_j,\ldots,s_m+d_j)-e_i|\leq\tau\qquad(1\leq i\leq k,\ 1\leq j\leq l).
$$

Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.NiemiecUniversalGroups260925151v1.exists_concentrated_point`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/NiemiecUniversalGroups260925151v1/Helpers/CubeConcentration.lean#L92-L132).
:::

:::{prf:proof}

Let $e_i$ be the number of {prf:ref}`lem-eac-variance` for $g_i$. The map $s\mapsto(s_1+d_j,\ldots,s_m+d_j)$ is a permutation of $S^m$. So the mean over $s\in S^m$ of the sum of all $(g_i(s_1+d_j,\ldots,s_m+d_j)-e_i)^2$ is at most $klmb^2<\tau^2$. There is $s$ for which this sum is less than $\tau^2$.
:::

:::{prf:proposition} Approximation of values
:label: prop-eac-approximation

Let $G$ be an Abelian group that is unbounded, or of bounded exponent and satisfies the exponent condition. Let $\lambda$ be a value on $G$, let $D\subseteq G$ be finite and $\varepsilon>0$. Let $k,L\in\mathbb{N}$, $A\subseteq G$ finite and $\eta>0$. Then there is a value $\mu$ on $G$ with $|\mu(a)-\lambda(a)|<\varepsilon$ for all $a\in D$ that has a $(k,L,A,\eta)$-good set.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exists_value_near`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/NiemiecUniversalGroups260925151v1/Helpers/GenericAmenability.lean#L220-L410).
:::

:::{prf:proof}

We may assume that $A\subseteq D$. Let $R$, $\rho$, $t$ and $C$ be as in {prf:ref}`lem-eac-torus`, and let $S$ be the finite group $\rho(\Delta)$, where $\Delta$ is generated by $D$. Let $\tau=\eta/8$, and choose $m\geq1$ with

$$
\frac{k\,|A|\,(L(C+1))^2}m<\tau^2.
$$

Then choose $\sigma>0$ with $\sigma\leq\varepsilon/4$, $3\sigma\leq1/m$ and $4L\sigma\leq\tau$, and $\kappa>0$ with $2C\kappa\leq\sigma$. We apply {prf:ref}`lem-eac-characters` to $\rho$, the finite set $Q=\{1,\ldots,m\}\times R$, the finite set $D$ and the number $\kappa$, and obtain homomorphisms $\chi_{i,r}\colon G\to\mathbb{T}$. For $1\leq i\leq m$ let $\pi_i\colon G\to\mathbb{T}^R$ be the homomorphism $\pi_i=\rho+(\chi_{i,r})_{r\in R}$. Then

- (1) $t(\pi_i(a)-\rho(a))\leq C\kappa\leq\sigma$ for all $a\in D$ and all $i$;

- (2) for every $s=(s_1,\ldots,s_m)\in S^m$ there is $c(s)\in G$ with $t(\pi_i(c(s))-s_i)\leq2C\kappa\leq\sigma$ for all $i$.

For (2) we use {prf:ref}`lem-eac-characters`(b) for the coordinates of the points $s_i\in\rho(G)$. It gives an element $c$ with $\|\rho(c)\|\leq\kappa$ and $\|\chi_{i,r}(c)-(s_i)_r\|\leq\kappa$ for all $i$ and $r$.

Let $\mu(0)=0$ and

$$
\mu(g)=\sigma+\frac1m\sum_{i=1}^mt(\pi_i(g))\qquad(g\neq0).
$$

This is a value on $G$. For $a\in D$ the numbers $t(\pi_i(a))$ differ from $t(\rho(a))=\lambda(a)$ by at most $\sigma$, by (1). So $|\mu(a)-\lambda(a)|\leq2\sigma<\varepsilon$.

Let $B$ be the finite set of all elements $c(s)$ and $c(s)+a$ with $s\in S^m$ and $a\in A$. We show that $B$ is $(k,L,A,\eta)$-good for $\mu$. We need two estimates.

- (3) If $s,s'\in S^m$ differ in one coordinate only, then $\mu(c(s)-c(s'))\leq(C+1)/m$.

- (4) If $a\in A$ and $s'_i=s_i+\rho(a)$ for all $i$, then $\mu(c(s)+a-c(s'))\leq4\sigma$.

To prove (3), let $j$ be this coordinate. By (2) the number $t(\pi_i(c(s)-c(s')))$ is at most $2\sigma+t(s_i-s'_i)$. This is $2\sigma$ for $i\neq j$ and at most $2\sigma+C$ for $i=j$. So $\mu(c(s)-c(s'))\leq3\sigma+C/m\leq(C+1)/m$. For (4) we write

$$
\pi_i(c(s)+a-c(s'))=\bigl(\pi_i(c(s))-s_i\bigr)+\bigl(\pi_i(a)-\rho(a)\bigr)+\bigl(s'_i-\pi_i(c(s'))\bigr).
$$

By (1) and (2) the semivalue $t$ is at most $3\sigma$ at this element, and (4) follows.

Let $f\colon B\to[0,1]^k$ with $|f_i(x)-f_i(y)|\leq L\mu(x-y)$ for all $x,y\in B$ and all $i$. By (3) the functions $g_i(s)=f_i(c(s))$ on $S^m$ change by at most $b=L(C+1)/m$ if one coordinate is changed. By the choice of $m$ we have $k|A|mb^2<\tau^2$. So {prf:ref}`cor-eac-point` for the elements $\rho(a)$ with $a\in A$ gives $s\in S^m$ and numbers $e_i$ such that $|f_i(c(s'))-e_i|\leq\tau$ whenever $s'=(s_1+\rho(a),\ldots,s_m+\rho(a))$ with $a\in A$. By (4) we obtain

$$
|f_i(c(s)+a)-e_i|\leq4L\sigma+\tau\leq2\tau\qquad(a\in A,\ 1\leq i\leq k).
$$

Let $c=c(s)$. Then $c+A\subseteq B$ and $|f_i(c+a)-f_i(c+b)|\leq4\tau<\eta$ for all $a,b\in A$ and all $i$.
:::

:::{prf:theorem} Melleray–Tsankov, Theorem 6.4 of {cite}`MellerayTsankov2013`
:label: thm-eac-melleray-tsankov

Let $G$ be a countable Abelian group that is unbounded, or of bounded exponent and satisfies the exponent condition. Then the set of all $\lambda\in\mathfrak{M}_\infty(G)$ for which the completion $\widehat{(G,\lambda)}$ is extremely amenable is a dense $G_\delta$ subset of $\mathfrak{M}_\infty(G)$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.genericExtremeAmenabilityCriterion_holds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/NiemiecUniversalGroups260925151v1/Helpers/GenericAmenability.lean#L491-L498); Related declaration in the PaperFormalizer toolkit: [`Papers.NiemiecUniversalGroups260925151v1.dense_isGδ_hasOscillation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/NiemiecUniversalGroups260925151v1/Helpers/GenericAmenability.lean#L465-L488).
:::

:::{prf:proof}

By {prf:ref}`thm-eac-oscillation` this is the set of all values that satisfy the oscillation condition. For $k,L\in\mathbb{N}$, a finite set $A\subseteq G$ and $\eta=1/(n+1)$ let $O_{k,L,A,\eta}$ be the set of all values with a $(k,L,A,\eta)$-good set. It is open by {prf:ref}`prop-eac-g-delta`. It is dense by {prf:ref}`prop-eac-approximation`, since the basic open sets of $\mathfrak{M}_\infty(G)$ are given by finite sets $D\subseteq G$ and $\varepsilon>0$. The set in question is the intersection of these countably many sets. As $\mathfrak{M}_\infty(G)$ is a Polish space ({prf:ref}`lem-uvg-space-of-values-polish`), it is dense by the Baire category theorem.
:::

Melleray and Tsankov state the theorem for the topological group $(G,\lambda)$ instead of its completion. This is the same, because a topological group is extremely amenable if and only if its completion is (see {prf:ref}`rem-uvg-completion-formulation`).

:::{prf:remark} The exponent condition is necessary
:label: rem-eac-necessary

Let $G$ be a countable Abelian group of bounded exponent that does not satisfy the exponent condition. Then $\widehat{(G,\lambda)}$ is not extremely amenable for any value $\lambda$ on $G$. To see this, let $p$ be a prime and $n\geq1$ with $m_G(p^n)>0$ and $m_G(p^k)<\infty$ for all $k\geq n$. Let $p^Nu$ be the exponent of $G$, where $p\nmid u$. The group $F=p^{n-1}uG$ is a direct sum of $m_G(p^k)$ cyclic groups of order $p^{k-n+1}$ for $k=n,\ldots,N$. So it is finite and not zero. The continuous homomorphism $x\mapsto p^{n-1}ux$ maps $\widehat{(G,\lambda)}$ onto $F$, since the finite set $F$ is closed and $G$ is dense. The translations of the finite group $F$ then give an action of $\widehat{(G,\lambda)}$ on $F$ without fixed points.
:::

:::{prf:example} Monothetic groups and groups of prime exponent
:label: ex-eac-integers

For $G=\mathbb{Z}$ every completion is a monothetic group, that is, it has a dense cyclic subgroup. By {prf:ref}`thm-eac-melleray-tsankov` the completion of $\mathbb{Z}$ is extremely amenable for the values in a dense $G_\delta$ subset of $\mathfrak{M}_\infty(\mathbb{Z})$.

Let $p$ be a prime and let $G$ be a direct sum of cyclic groups of order $p$. If there are infinitely many summands, then the theorem applies to $G$. If their number is finite and not zero, then $G$ is a non-trivial finite group and is its own completion, which is not extremely amenable.
:::

% formalisation-note
Every definition, theorem, proposition, lemma and corollary of this entry is formalised in Lean in the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/NiemiecUniversalGroups260925151v1/Helpers) (commit `acd74a4`, Lean 4.33.0 with Mathlib). The proofs are in the files `OscillationCriterion`, `CircleCharacters`, `CubeConcentration` and `GenericAmenability` of `Papers/NiemiecUniversalGroups260925151v1/Helpers`. The code contains no `sorry`, and the results depend on no axioms other than `propext`, `Classical.choice` and `Quot.sound`. In the formalisation the oscillation condition is stated with $\varepsilon=1/(n+1)$ and for arbitrary functions $\lambda\colon G\to\mathbb{R}$. The formal proof of {prf:ref}`lem-eac-variance` is by induction on $m$. The remark and the example are not formalised. Until December 2026 the formalisation of the paper on Niemiec's groups assumed {prf:ref}`thm-eac-melleray-tsankov`.
