---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-cba-compact-by-abelian)=
# Compact normal subgroups with Abelian quotient

Let $G$ be a locally compact group with a compact normal subgroup $K$ such that $G/K$ is Abelian. This entry proves that the dimension of irreducible unitary representations of $G$, a natural number or $\infty$, is a locally constant function on the unitary dual $\widehat G$. If $G$ is also of type I, it follows that $C^*(G)$ is a $c_0$-direct sum of C*-algebras $A_d$, $d\in\{1,2,\dots,\infty\}$, such that all irreducible representations of $A_d$ have dimension $d$. For second countable groups of type I these are results of Pahor (Corollary 4 of {cite}`Pahor1993`). They are used to bound the Pedersen rank of a Moore group ({prf:ref}`thm-fmr-pedersen-length-bound`).

The compactness of $K$ is needed. The irreducible representations of the Heisenberg group are its characters, which have dimension $1$, and infinite-dimensional representations $\pi_t$ with $t\in\mathbb{R}\setminus\{0\}$. As $t\to0$, the $\pi_t$ converge to every character. In the quotient of the Heisenberg group by an infinite cyclic subgroup of its centre, the commutators form a compact group, and only the $\pi_t$ with $t$ in a discrete set remain ({prf:ref}`ex-cba-heisenberg`).

The proof compares irreducible representations through their restrictions to $K$. For an irreducible representation $\sigma$ of $G$, the irreducible representations $\tau$ for which $\sigma|_K$ and $\tau|_K$ have a common irreducible subrepresentation form a neighbourhood of $[\sigma]$. It remains to show that $\sigma$ and $\tau$ then have the same dimension. If both dimensions are finite, $\tau$ is equivalent to the product of $\sigma$ with a character of $G$. It has to be excluded that one dimension is finite and the other one is not. For this we use an identity that holds for the operators on a space of finite dimension and fails for the operators on a space of infinite dimension, the vanishing of alternating sums of products.

Unitary representations and duals are as in {prf:ref}`def-fmr-unitary-dual`, and inner products are linear in the first variable. Locally compact groups are Hausdorff. A unitary representation $\pi$ of a locally compact group $G$ is also regarded as a representation of $C^*(G)$, with $\pi(f)=\int_Gf(g)\pi(g)\,dg$ for $f\in L^1(G)$ ({prf:ref}`thm-igf-representations`), and $\widehat G$ carries the topology whose open sets are the unions of the sets $\{[\pi]:\pi(a)\neq0\}$ with $a\in C^*(G)$ ({prf:ref}`def-lim-spectrum`). If $K$ is a subgroup of $G$ and $\sigma$ and $\tau$ are unitary representations of $G$, then $\operatorname{Hom}_K(\sigma,\tau)$ is the space of the bounded operators $T\colon H_\sigma\to H_\tau$ with $T\sigma(k)=\tau(k)T$ for all $k\in K$. A normal subgroup $K$ has an Abelian quotient if and only if it contains the commutator subgroup $[G,G]$.

This entry contains:

- [](#sec-cba-alternating): alternating sums of products of operators, and a criterion for finite dimension ({prf:ref}`thm-cba-criterion`);

- [](#sec-cba-dimension): representations whose restrictions to $K$ have a common part ({prf:ref}`thm-cba-finite-dimensional` and {prf:ref}`thm-cba-equal-dimension`);

- [](#sec-cba-locally-constant): the dimension is locally constant ({prf:ref}`thm-cba-locally-constant`);

- [](#sec-cba-decomposition): the decomposition of the group C*-algebra ({prf:ref}`thm-cba-decomposition` and {prf:ref}`thm-cba-pahor`).

(sec-cba-alternating)=
## Alternating sums of products

:::{prf:definition} Alternating sum of products
:label: def-cba-alternating

Let $A$ be an associative algebra over $\mathbb{C}$ and $N\geq1$. For $x_1,\dots,x_N\in A$ let

$$
S_N(x_1,\dots,x_N)=\sum_\pi\operatorname{sgn}(\pi)\,x_{\pi(1)}x_{\pi(2)}\cdots x_{\pi(N)},
$$

where $\pi$ runs over the permutations of $\{1,\dots,N\}$.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.alternatingProduct`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/AlternatingOperatorProducts.lean#L32-L34); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.alternatingProduct_apply`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/AlternatingOperatorProducts.lean#L37-L41).
:::

The map $S_N$ is linear in each variable. It is alternating: its value is $0$ if two of the $x_i$ are equal, because the permutations $\pi$ and $(i\,j)\pi$ then give opposite summands.

:::{prf:lemma} Finite-dimensional algebras
:label: lem-cba-alternating-finite

If $\dim A<N$, then $S_N(x_1,\dots,x_N)=0$ for all $x_1,\dots,x_N\in A$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.alternatingProduct_eq_zero_of_finrank_lt`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/AlternatingOperatorProducts.lean#L45-L51).
:::

:::{prf:proof}

An alternating multilinear map vanishes on linearly dependent families, and $x_1,\dots,x_N$ are linearly dependent.
:::

:::{prf:lemma} Infinite-dimensional spaces
:label: lem-cba-alternating-infinite

Let $H$ be an infinite-dimensional Hilbert space and $N\geq1$. There are $x_1,\dots,x_N\in B(H)$ with $S_N(x_1,\dots,x_N)\neq0$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.alternatingProduct_shiftUnit_ne_zero`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/AlternatingOperatorProducts.lean#L105-L134).
:::

:::{prf:proof}

Let $e_0,e_1,\dots,e_N$ be orthonormal vectors in $H$ and $x_iv=\langle v,e_i\rangle e_{i-1}$. Then $x_ie_i=e_{i-1}$ and $x_ie_j=0$ for $j\neq i$. If $x_{\pi(1)}\cdots x_{\pi(N)}e_N\neq0$, then $\pi(N)=N$, and since $x_Ne_N=e_{N-1}$, also $\pi(N-1)=N-1$, and so on. So $\pi$ is the identity, and $S_N(x_1,\dots,x_N)e_N=x_1\cdots x_Ne_N=e_0$.
:::

:::{prf:theorem} A criterion for finite dimension
:label: thm-cba-criterion

Let $H\neq0$ be a Hilbert space and $\mathcal{R}\subseteq B(H)$ a set that contains $1$, is closed under products and adjoints, and has no closed invariant subspaces other than $0$ and $H$. If there is an $N\geq1$ such that $S_N(x_1,\dots,x_N)=0$ for all $x_1,\dots,x_N\in\mathcal{R}$, then $H$ is finite dimensional.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.finiteDimensional_of_alternatingProduct`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/AlternatingOperatorProducts.lean#L238-L304).
:::

:::{prf:proof}

Let $\mathcal{A}$ be the linear span of $\mathcal{R}$. It is a $*$-algebra, and its norm closure is a C*-algebra that acts irreducibly on $H$. By {prf:ref}`thm-kte-density`, for every $X\in B(H)$, all $v_1,\dots,v_n\in H$ and every $\varepsilon>0$ there is $s\in\mathcal{A}$ with $\|sv_j-Xv_j\|<\varepsilon$ for $j=1,\dots,n$.

We show by induction on $m$ that $S_N(x_1,\dots,x_N)=0$ if $x_1,\dots,x_m\in B(H)$ are arbitrary and $x_{m+1},\dots,x_N\in\mathcal{R}$. For $m=0$ this is the hypothesis. Let $m\geq1$ and suppose that it holds for $m-1$. By linearity in the variable $x_m$, $S_N(x_1,\dots,x_N)=0$ if $x_m\in\mathcal{A}$. For arbitrary $x_m$ and $\zeta\in H$ we have

$$
S_N(x_1,\dots,x_N)\zeta=\sum_\pi\operatorname{sgn}(\pi)\,a_\pi x_mb_\pi\zeta,
$$

where $a_\pi$ and $b_\pi$ are products of the other operators. If $s\in\mathcal{A}$ is close to $x_m$ on the finitely many vectors $b_\pi\zeta$, then the right-hand side is close to the same sum with $s$ in the place of $x_m$, which is $0$. So $S_N(x_1,\dots,x_N)\zeta=0$.

For $m=N$ this shows that $S_N$ vanishes on $B(H)$, and by {prf:ref}`lem-cba-alternating-infinite` the space $H$ is finite dimensional.
:::

(sec-cba-dimension)=
## Representations with a common part on the subgroup

The results of this section hold for all topological groups. The subgroup $K$ need not be compact.

:::{prf:theorem} Finite dimension
:label: thm-cba-finite-dimensional

Let $G$ be a topological group and $K$ a normal subgroup such that $G/K$ is Abelian. Let $\sigma$ be a finite-dimensional unitary representation of $G$ and $\tau$ an irreducible unitary representation of $G$ with $\operatorname{Hom}_K(\sigma,\tau)\neq0$. Then $\tau$ is finite dimensional.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.finiteDimensional_of_restriction_intertwiner`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/CompactRestrictionDimension.lean#L72-L137).
:::

:::{prf:proof}

Let $0\neq T\in\operatorname{Hom}_K(\sigma,\tau)$ and $N=(\dim H_\sigma)^2+1$. By {prf:ref}`lem-cba-alternating-finite`, $S_N$ vanishes on $B(H_\sigma)$.

Let $h=(h_1,\dots,h_N)\in G^N$ and write $S_N(\tau(h))=S_N(\tau(h_1),\dots,\tau(h_N))$. We first show that $S_N(\tau(h))T=0$. Let $p=h_1\cdots h_N$. For a permutation $\pi$ the element $h_{\pi(1)}\cdots h_{\pi(N)}$ has the same image in the Abelian group $G/K$ as $p$, so it is equal to $pk_\pi$ for some $k_\pi\in K$. For $v\in H_\sigma$ we get

$$
\tau(pk_\pi)Tv=\tau(p)\tau(k_\pi)Tv=\tau(p)T\sigma(k_\pi)v=\tau(p)T\sigma(p)^{-1}\sigma(pk_\pi)v ,
$$

and the operator $R=\tau(p)T\sigma(p)^{-1}$ does not depend on $\pi$. Multiplying by $\operatorname{sgn}(\pi)$ and summing over $\pi$ we find $S_N(\tau(h))Tv=R\,S_N(\sigma(h))v=0$.

Let $W$ be the set of all $\zeta\in H_\tau$ with $S_N(\tau(h))\zeta=0$ for all $h\in G^N$. It is a closed subspace. It is invariant under $\tau(G)$, because

$$
S_N\bigl(\tau(h_1),\dots,\tau(h_N)\bigr)\tau(g)=\tau(g)\,S_N\bigl(\tau(g^{-1}h_1g),\dots,\tau(g^{-1}h_Ng)\bigr)\qquad(g\in G).
$$

It contains the range of $T$, so $W\neq0$, and $W=H_\tau$ since $\tau$ is irreducible. Thus $S_N$ vanishes on the set $\tau(G)$, which contains $1$, is closed under products and adjoints, and has no closed invariant subspaces other than $0$ and $H_\tau$. By {prf:ref}`thm-cba-criterion` the space $H_\tau$ is finite dimensional.
:::

:::{prf:theorem} Equal dimensions
:label: thm-cba-equal-dimension

Let $G$ be a topological group and $K$ a closed normal subgroup such that $G/K$ is Abelian. If $\sigma$ and $\tau$ are irreducible unitary representations of $G$ with $\operatorname{Hom}_K(\sigma,\tau)\neq0$, then $\dim\sigma=\dim\tau$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.hilbertDimension_eq_of_restriction_intertwiner`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/CompactRestrictionDimension.lean#L144-L168).
:::

:::{prf:proof}

Let $0\neq T\in\operatorname{Hom}_K(\sigma,\tau)$. Taking adjoints in $T\sigma(k^{-1})=\tau(k^{-1})T$ we see that $T^*\in\operatorname{Hom}_K(\tau,\sigma)$. By {prf:ref}`thm-cba-finite-dimensional`, applied to $T$ and to $T^*$, either both representations are finite dimensional or none of them is. In the second case both dimensions are $\infty$. In the first case, since $K$ is closed and contains $[G,G]$, it contains $\overline{[G,G]}$. By {prf:ref}`prop-akm-twist-exists` there are a character $\chi$ of $G$ and a nonzero operator $S\colon H_\sigma\to H_\tau$ that intertwines $\sigma\otimes\chi$ and $\tau$. Since $\sigma\otimes\chi$ is irreducible ({prf:ref}`def-akm-twist`), $S$ is a multiple of a unitary operator by {prf:ref}`cor-cpd-intertwiners`, and $\dim\sigma=\dim\tau$.
:::

(sec-cba-locally-constant)=
## The dimension is locally constant

:::{prf:proposition} Representations with a common part
:label: prop-cba-neighbourhood

Let $K$ be a compact subgroup of a locally compact group $G$ and $\sigma$ a unitary representation of $G$ on a nonzero space. There is an element $a\in C^*(G)$ with $\sigma(a)\neq0$ such that $\operatorname{Hom}_K(\sigma,\tau)\neq0$ for every unitary representation $\tau$ of $G$ with $\tau(a)\neq0$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_element_restriction_intertwiner`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/CompactRestrictionDimension.lean#L181-L278).
:::

:::{prf:proof}

By {prf:ref}`lem-igf-approximate-unit` there are $f\in L^1(G)$ and $\zeta\in H_\sigma$ with $\eta=\sigma(f)\zeta\neq0$. For $k\in K$ let $(L_kf)(x)=f(k^{-1}x)$. The map $k\mapsto L_kf$ from $K$ to $L^1(G)$ is continuous ({prf:ref}`prop-igf-left-translation`). We integrate with respect to the normalised Haar measure of $K$ and put

$$
a=\int_K\langle\eta,\sigma(k)\eta\rangle\,L_kf\,dk\in C^*(G).
$$

Let $\tau$ be a unitary representation of $G$ and $w\in H_\tau$. As $\tau(L_kf)=\tau(k)\tau(f)$,

$$
\tau(a)w=\int_K\langle\eta,\sigma(k)\eta\rangle\,\tau(k)\tau(f)w\,dk .
$$

By {prf:ref}`lem-cpd-average`, applied to the restrictions of $\sigma$ and $\tau$ to $K$, the formula

$$
Tv=\int_K\langle v,\sigma(k)\eta\rangle\,\tau(k)\tau(f)w\,dk\qquad(v\in H_\sigma)
$$

defines an operator $T\in\operatorname{Hom}_K(\sigma,\tau)$, and $T\eta=\tau(a)w$. So $\operatorname{Hom}_K(\sigma,\tau)\neq0$ if $\tau(a)\neq0$. For $\tau=\sigma$ and $w=\zeta$ we have $\tau(f)w=\eta$, and the lemma gives $\langle\sigma(a)\zeta,\eta\rangle=\int_K|\langle\eta,\sigma(k)\eta\rangle|^2\,dk>0$, so $\sigma(a)\neq0$.
:::

:::{prf:theorem} The dimension is locally constant, Corollary 4 of {cite}`Pahor1993`
:label: thm-cba-locally-constant

Let $G$ be a locally compact group with a compact normal subgroup $K$ such that $G/K$ is Abelian. For every $d\in\{1,2,\dots,\infty\}$ the set $\widehat G_d$ of the classes of the irreducible unitary representations of $G$ of dimension $d$ is open in $\widehat G$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.isOpen_groupDimension_fiber`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/CompactRestrictionDimension.lean#L283-L293).
:::

:::{prf:proof}

Let $[\sigma]\in\widehat G_d$, and let $a$ be as in {prf:ref}`prop-cba-neighbourhood`. The set $\{[\tau]\in\widehat G:\tau(a)\neq0\}$ is open and contains $[\sigma]$. By {prf:ref}`thm-cba-equal-dimension` it is contained in $\widehat G_d$.
:::

Pahor states the result for second countable groups of type I. The proof given here does not use these conditions.

(sec-cba-decomposition)=
## Decomposition of the group C*-algebra

:::{prf:theorem} Algebras with locally constant dimension
:label: thm-cba-decomposition

Let $A$ be a C*-algebra of type I such that for every $d\in\{1,2,\dots,\infty\}$ the set $U_d$ of the classes of the irreducible representations of $A$ of dimension $d$ is open in $\widehat A$. Then $A$ is isomorphic to the $c_0$-direct sum of the ideals $I_{U_d}$. Each of these ideals is of type I, and all its irreducible representations have dimension $d$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.nonempty_homogeneousC0Decomposition`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/LocallyConstantDimension.lean#L51-L97).
:::

:::{prf:proof}

Let $I_d=I_{U_d}$ be the closed ideal of the elements $a\in A$ with $\pi(a)=0$ for all $[\pi]\in\widehat A\setminus U_d$. If $\pi$ is an irreducible representation with $[\pi]\in U_e$, then $\pi$ vanishes on $I_d$ for all $d\neq e$. By {prf:ref}`thm-prm-norm-attained` the norm of an element $a\in A$ is the supremum of the numbers $\|\pi(a)\|$ over all $[\pi]\in\widehat A$. So $I_dI_e=0$ for $d\neq e$, and if $a_d\in I_d$ and only finitely many $a_d$ are different from $0$, then

$$
\Bigl\|\sum_da_d\Bigr\|=\sup_e\sup_{[\pi]\in U_e}\|\pi(a_e)\|=\max_e\|a_e\| .
$$

Hence $(a_d)_d\mapsto\sum_da_d$ extends to an isometric $*$-homomorphism $\Phi$ from the $c_0$-direct sum of the $I_d$ to $A$. Its range $J$ is the closure of $\sum_dI_d$, a closed ideal. Suppose that $J\neq A$. By {prf:ref}`thm-prm-norm-attained` there is an irreducible representation $\pi$ of $A$ that vanishes on $J$. If $d$ is its dimension, then $[\pi]\in U_d$, and $\pi(I_d)\neq0$ by {prf:ref}`thm-prm-ideals-open-sets`(b), a contradiction. So $\Phi$ is an isomorphism.

By {prf:ref}`thm-her-dual` every irreducible representation of $I_d$ is equivalent to the restriction to $I_d$ of an irreducible representation $\pi$ of $A$ with $[\pi]\in U_d$, acting on the closed span of $\pi(I_d)H_\pi$. This subspace is invariant under $\pi(A)$ and not $0$, so it is $H_\pi$, and the dimension is $d$. The inverse of $\Phi$ followed by the projection to the summand $I_d$ is a surjective $*$-homomorphism $A\to I_d$. The composition of an irreducible representation of $I_d$ with it is an irreducible representation of $A$ with the same image. So $I_d$ is of type I.
:::

The hypothesis that $A$ is of type I is used only to show that the ideals are of type I.

:::{prf:theorem} Pahor's theorem, Corollary 4 of {cite}`Pahor1993`
:label: thm-cba-pahor

Let $H$ be a second countable locally compact group of type I with a compact normal subgroup $K$ such that $H/K$ is Abelian. Then $\widehat H$ is the disjoint union of the open sets $\widehat H_d$, $d\in\{1,2,\dots,\infty\}$, and $C^*(H)$ is isomorphic to a $c_0$-direct sum of C*-algebras $A_d$ of type I such that all irreducible representations of $A_d$ have dimension $d$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.pahor_full_c0_source`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/PahorTheorem.lean#L32-L47); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.pahorHomogeneousDimensionRealization_of_pahor`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers/PahorTheorem.lean#L92-L99).
:::

:::{prf:proof}

The first assertion is {prf:ref}`thm-cba-locally-constant`. The irreducible representations of $H$ and of $C^*(H)$ correspond to each other and act on the same spaces ({prf:ref}`thm-igf-representations`). So the second assertion follows from {prf:ref}`thm-cba-decomposition` with $A=C^*(H)$.
:::

:::{prf:example} Heisenberg groups
:label: ex-cba-heisenberg

Let $\Gamma$ be the Heisenberg group, that is, $\mathbb{R}^3$ with the multiplication

$$
(x,y,z)(x',y',z')=(x+x',\,y+y',\,z+z'+xy').
$$

Its centre and its commutator subgroup are both equal to $\{(0,0,z):z\in\mathbb{R}\}$. For $t\in\mathbb{R}\setminus\{0\}$ the formula

$$
(\pi_t(x,y,z)f)(u)=e^{2\pi it(z+yu)}f(u+x)\qquad(f\in L^2(\mathbb{R}))
$$

defines an irreducible unitary representation of $\Gamma$. By the Stone–von Neumann theorem, every irreducible unitary representation of $\Gamma$ that is not a character is equivalent to exactly one of the $\pi_t$. So the dimension takes the values $1$ and $\infty$ on $\widehat\Gamma$. It is not locally constant. Indeed, for $t>0$ let $f_t$ be the unit vector $f_t(u)=(2t)^{1/4}e^{-\pi tu^2}$ of $L^2(\mathbb{R})$. For $t\to0$ the norms $\|\pi_t(x,y,z)f_t-f_t\|$ tend to $0$ uniformly for $(x,y,z)$ in a compact set, as one sees by substituting $u=t^{-1/2}v$. By {prf:ref}`thm-wkc-coefficients` the trivial character is weakly contained in $\{\pi_t:0<t<\varepsilon\}$ for every $\varepsilon>0$, and the set of the characters is not open.

Now let $H=\Gamma/Z$ with $Z=\{(0,0,n):n\in\mathbb{Z}\}$. The image $K$ of the centre of $\Gamma$ in $H$ is a compact group isomorphic to $\mathbb{R}/\mathbb{Z}$, and $H/K$ is isomorphic to $\mathbb{R}^2$. The irreducible representations of $H$ are the characters of $\mathbb{R}^2$ and the $\pi_n$ with $n\in\mathbb{Z}\setminus\{0\}$. The image of $C^*(H)$ under $\pi_n$ is the algebra $\mathcal{K}$ of the compact operators on $L^2(\mathbb{R})$. Here $\widehat H_1$ is homeomorphic to $\mathbb{R}^2$, $\widehat H_\infty=\{[\pi_n]:n\neq0\}$ is discrete, and the decomposition of {prf:ref}`thm-cba-pahor` is

$$
C^*(H)\cong C_0(\mathbb{R}^2)\oplus\bigoplus_{n\in\mathbb{Z}\setminus\{0\}}\mathcal{K} .
$$
:::

% formalisation-note
Every theorem, proposition and lemma of this entry is formalised in Lean in the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/PedersenFellMooreRanks/Helpers) (commit `7d13ce2`, Lean 4.33.0 with Mathlib), in the files `AlternatingOperatorProducts`, `CompactRestrictionDimension`, `LocallyConstantDimension` and `PahorTheorem` of `Papers/PedersenFellMooreRanks/Helpers`. The code contains no `sorry`, and the results of this entry depend on no axioms other than `propext`, `Classical.choice` and `Quot.sound`. In the formalisation the isomorphism between $A$ and the $c_0$-direct sum of ideals is taken from the formalisation of the paper on liminary C*-algebras, which treats orthogonal families of closed ideals whose open sets cover the spectrum. The formal statement of {prf:ref}`thm-cba-decomposition` gives the summands without naming them as the ideals $I_{U_d}$. The index set in the formalisation also contains $d=0$, for which the summand is $0$. Groups and Hilbert spaces belong to the same universe. {prf:ref}`ex-cba-heisenberg` is not formalised. Until December 2026 the formalisation of the paper on Moore groups assumed {prf:ref}`thm-cba-pahor` as an axiom.
