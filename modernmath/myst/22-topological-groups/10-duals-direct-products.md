---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-pdp-direct-products)=
# Unitary representations of direct products

If $\pi$ and $\sigma$ are irreducible unitary representations of two groups $G$ and $L$, then $(\pi\otimes\sigma)(g,l)=\pi(g)\otimes\sigma(l)$ is an irreducible unitary representation of $G\times L$. For finite groups, and more generally for compact groups, all irreducible unitary representations of $G\times L$ have this form. For locally compact groups this can fail. If $\Gamma$ is a discrete group in which every conjugacy class other than $\{1\}$ is infinite, then left and right translations together give an irreducible representation of $\Gamma\times\Gamma$ on $\ell^2(\Gamma)$, and it is not a tensor product ({prf:ref}`ex-pdp-icc`).

This entry proves that the irreducible representations of $G\times L$ are the tensor products $\pi\otimes\sigma$, and that the unitary dual of $G\times L$ is the topological product of the unitary duals of $G$ and $L$, if one of the two groups is a Moore group, or is second countable and of type I. The second factor is an arbitrary locally compact group. The result is due to Choi (Remark 2.14 and Proposition A.1 of {cite}`Choi2023`), who states it when one of the groups is of type I. It rests on the description of the group C*-algebra of $G\times L$ as a maximal tensor product (Remark A.3 of {cite}`Choi2023`), which holds for all locally compact groups and is also proved here.

The type I condition enters through projections. If $R$ is an irreducible representation of $G\times L$, the restriction of $R$ to $G$ is a representation of $C^*(G)$ whose image is prime. Under the condition on $G$ this image contains a projection $p\neq0$ such that $pTp$ is a multiple of $p$ for every $T$ in the image. The group $L$ acts on the range of $p$, and this is the representation $\sigma$.

Unitary representations and duals are as in {prf:ref}`def-fmr-unitary-dual`, and inner products are linear in the first variable. Locally compact groups are Hausdorff, and $C_c(G)$ is the space of the continuous complex functions on $G$ with compact support. A unitary representation $\pi$ of a locally compact group $G$ is also regarded as a representation of $C^*(G)$, and the image of $f\in L^1(G)$ in $C^*(G)$ is again denoted by $f$, so that $\pi(f)=\int_Gf(g)\pi(g)\,dg$ ({prf:ref}`thm-igf-representations`). The unitary dual $\widehat G$ carries the topology of the spectrum of $C^*(G)$: its open sets are the unions of sets of the form $\{[\pi]:\pi(a)\neq0\}$ with $a\in C^*(G)$ ({prf:ref}`def-lim-spectrum`, {prf:ref}`thm-prm-ideals-open-sets`). For a unitary representation $R$ of $G\times L$ we write

$$
R_G(g)=R(g,1),\qquad R_L(l)=R(1,l)\qquad(g\in G,\ l\in L)
$$

for the restrictions to the two factors. They commute with each other, and by {prf:ref}`cor-igf-intertwiners` the operators $R_G(a)$ and $R_L(b)$ with $a\in C^*(G)$ and $b\in C^*(L)$ commute as well.

This entry contains:

- [](#sec-pdp-haar): Haar measure on a product ({prf:ref}`lem-pdp-fubini`);

- [](#sec-pdp-tensor): the maximal tensor product of C*-algebras and its irreducible representations;

- [](#sec-pdp-group-algebra): the group C*-algebra of a product ({prf:ref}`thm-pdp-group-algebra`);

- [](#sec-pdp-representations): tensor products of irreducible representations ({prf:ref}`thm-pdp-tensor-irreducible`);

- [](#sec-pdp-projections): minimal projections in prime images ({prf:ref}`thm-pdp-minimal-projection`);

- [](#sec-pdp-dual): the dual of a product ({prf:ref}`thm-pdp-factorisation` and {prf:ref}`thm-pdp-dual`).

(sec-pdp-haar)=
## Haar measure on a product

The product of two Haar measures is a Haar measure if the groups are second countable. In general the product measure need not be defined on all Borel sets of $G\times L$. Iterated integrals of continuous functions with compact support are enough for our purposes.

:::{prf:lemma} Iterated integrals
:label: lem-pdp-fubini

Let $G$ and $L$ be locally compact groups with left Haar measures. For every left Haar measure on $G\times L$ there is a number $c>0$ such that

$$
\int_G\int_L\varphi(g,l)\,dl\,dg=c\int_{G\times L}\varphi(x)\,dx\qquad(\varphi\in C_c(G\times L)).
$$

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarProduct.exists_iterated_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/HaarProductIntegral.lean#L181-L200).
:::

:::{prf:proof}

Let $\varphi\in C_c(G\times L)$, and let $K\subseteq G$ and $M\subseteq L$ be the projections of its support. They are compact, and $\varphi$ vanishes outside $K\times M$. So the inner integral is a continuous function of $g$ that vanishes outside $K$, and the iterated integral $I(\varphi)$ is defined. The functional $I$ is linear and positive. It is invariant under left translation by $(a,b)\in G\times L$: the translation by $b$ does not change the inner integral, and the translation by $a$ does not change the outer one. If $f\in C_c(G)$ and $h\in C_c(L)$ are nonnegative and not zero, then $I$ takes the positive value $\int_Gf\int_Lh$ at the function $f(g)h(l)$. By the Riesz representation theorem $I$ is the integral with respect to a left Haar measure on $G\times L$, and the uniqueness of Haar measure gives $c$.
:::

We choose the Haar measure of $G\times L$ so that $c=1$. For functions $f$ on $G$ and $h$ on $L$ let $(f\times h)(g,l)=f(g)h(l)$.

:::{prf:lemma} Approximation by products
:label: lem-pdp-product-functions

Let $X$ and $Y$ be locally compact Hausdorff spaces and $F\in C_c(X\times Y)$. There is a compact set $K\subseteq X\times Y$ such that for every $\varepsilon>0$ there are finitely many $f_i\in C_c(X)$ and $h_i\in C_c(Y)$ for which $F-\sum_if_i\times h_i$ vanishes outside $K$ and has absolute value at most $\varepsilon$ everywhere.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_sum_products_near`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/ProductGroupAlgebra.lean#L132-L217).
:::

:::{prf:proof}

Let $S\subseteq X$ and $M\subseteq Y$ be the projections of the support of $F$, let $S'$ be a compact neighbourhood of $S$, and $K=S'\times M$. Let $\varepsilon>0$. As $M$ is compact and $F(x,\cdot)$ vanishes outside $M$, every $x\in X$ has an open neighbourhood $U_x$ such that $|F(x',y)-F(x,y)|<\varepsilon$ for all $x'\in U_x$ and $y\in Y$. The compact set $S$ is covered by the interiors of $U_{x_1}\cap S',\dots,U_{x_n}\cap S'$ for suitable $x_i\in S$. Choose continuous functions $f_i\geq0$ with compact supports in these interiors such that $\sum_if_i=1$ on $S$ and $\sum_if_i\leq1$ everywhere, and put $h_i(y)=F(x_i,y)$. Then

$$
F(x,y)-\sum_if_i(x)h_i(y)=\sum_if_i(x)\bigl(F(x,y)-F(x_i,y)\bigr),
$$

because $F(x,y)=0$ for $x\notin S$. If $f_i(x)\neq0$, then $x\in U_{x_i}$, so the right-hand side has absolute value at most $\varepsilon$. The left-hand side vanishes outside $K$.
:::

(sec-pdp-tensor)=
## Maximal tensor products

Representations of $G$ and $L$ on the same space with commuting operators are the same as representations of $G\times L$. The corresponding construction for C*-algebras is the maximal tensor product (II.9.2 of {cite}`Blackadar2006`). Two $*$-homomorphisms $\varphi\colon A\to D$ and $\psi\colon B\to D$ have *commuting ranges* if $\varphi(a)\psi(b)=\psi(b)\varphi(a)$ for all $a\in A$ and $b\in B$.

:::{prf:theorem} Maximal tensor product, II.9.2 of {cite}`Blackadar2006`
:label: thm-pdp-maximal-tensor

Let $A$ and $B$ be C*-algebras. There are a C*-algebra $A\otimes_{\max}B$ and a bilinear map $(a,b)\mapsto a\otimes b$ from $A\times B$ to $A\otimes_{\max}B$ with the following properties.

- (a) $(a\otimes b)(a'\otimes b')=aa'\otimes bb'$ and $(a\otimes b)^*=a^*\otimes b^*$ for all $a,a'\in A$ and $b,b'\in B$, and the elements $a\otimes b$ span a dense subspace.

- (b) If $\varphi\colon A\to D$ and $\psi\colon B\to D$ are $*$-homomorphisms into a C*-algebra $D$ with commuting ranges, there is a unique $*$-homomorphism $\varphi\times\psi\colon A\otimes_{\max}B\to D$ with $(\varphi\times\psi)(a\otimes b)=\varphi(a)\psi(b)$ for all $a\in A$ and $b\in B$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.maximalCStarTensorProductData`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/MaximalCStarTensorProduct.lean#L47-L56); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.maximalCStarTensorProduct_universal`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/MaximalCStarTensorProduct.lean#L83-L90).
:::

:::{prf:proof}

Let $A\odot B$ be the algebraic tensor product, a $*$-algebra with the operations in (a). For $\varphi$ and $\psi$ as in (b), $a\otimes b\mapsto\varphi(a)\psi(b)$ extends to a $*$-homomorphism $\varphi\odot\psi\colon A\odot B\to D$. For $z\in A\odot B$ let $\|z\|_{\max}$ be the supremum of the numbers $\|(\varphi\odot\psi)(z)\|$ over all such $\varphi$, $\psi$ and $D$. If $z=\sum_ia_i\otimes b_i$, then $\|z\|_{\max}\leq\sum_i\|a_i\|\,\|b_i\|$, since $*$-homomorphisms of C*-algebras do not increase norms. So $\|\cdot\|_{\max}$ is a C*-seminorm. Let $A\otimes_{\max}B$ be the completion of $A\odot B$ with respect to it. Property (a) is clear, and so is the uniqueness in (b). The homomorphism $\varphi\odot\psi$ does not increase the seminorm, so it extends to $A\otimes_{\max}B$.
:::

The proof shows that $\|a\otimes b\|\leq\|a\|\,\|b\|$. The next statement is a converse of (b).

:::{prf:proposition} Representations of the maximal tensor product
:label: prop-pdp-factors

Let $\tau$ be an irreducible representation of $A\otimes_{\max}B$ on a Hilbert space $H$. There are nondegenerate representations $\varphi$ of $A$ and $\psi$ of $B$ on $H$ with commuting ranges such that $\tau(a\otimes b)=\varphi(a)\psi(b)$ for all $a\in A$ and $b\in B$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_commuting_factors`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/MaximalTensorFactorization.lean#L272-L288).
:::

:::{prf:proof}

The proof uses only that $\tau$ is nondegenerate. Then the vectors $\tau(a'\otimes b')\xi$ span a dense subspace $H_0$ of $H$. Let $(v_j)$ be an approximate unit of $B$ that consists of positive elements of norm at most $1$, and $a\in A$. For $\zeta=\tau(a'\otimes b')\xi$ we have

$$
\tau(a\otimes v_j)\zeta=\tau(aa'\otimes v_jb')\xi\to\tau(aa'\otimes b')\xi .
$$

As $\|\tau(a\otimes v_j)\|\leq\|a\|$ for all $j$, the operators $\tau(a\otimes v_j)$ converge strongly on $H$. The limit $\varphi(a)$ satisfies $\|\varphi(a)\|\leq\|a\|$ and

$$
\varphi(a)\tau(a'\otimes b')=\tau(aa'\otimes b').
$$

So $\varphi$ is linear and multiplicative, as one sees by evaluating on $H_0$. It preserves adjoints because $\langle\tau(a\otimes v_j)\zeta,\zeta'\rangle=\langle\zeta,\tau(a^*\otimes v_j)\zeta'\rangle$. In the same way there is a representation $\psi$ of $B$ with $\psi(b)\tau(a'\otimes b')=\tau(a'\otimes bb')$. Now $\varphi(a)\psi(b)$, $\psi(b)\varphi(a)$ and $\tau(a\otimes b)$ all map $\tau(a'\otimes b')\xi$ to $\tau(aa'\otimes bb')\xi$, so they are equal. The range of $\tau(a\otimes b)$ is contained in those of $\varphi(a)$ and $\psi(b)$, so $\varphi$ and $\psi$ are nondegenerate.
:::

(sec-pdp-group-algebra)=
## The group C*-algebra of a product

:::{prf:lemma} Products of functions
:label: lem-pdp-elementary

Let $R$ be a unitary representation of $G\times L$. Then $R_G(f)R_L(h)=R(f\times h)$ for all $f\in C_c(G)$ and $h\in C_c(L)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_integratedForm_mul`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/ProductGroupAlgebra.lean#L267-L310).
:::

:::{prf:proof}

Let $\xi,\eta\in H_R$. Since $R(g,1)R(1,l)=R(g,l)$,

$$
\langle R_G(f)R_L(h)\xi,\eta\rangle=\int_G\int_Lf(g)h(l)\langle R(g,l)\xi,\eta\rangle\,dl\,dg=\langle R(f\times h)\xi,\eta\rangle
$$

by {prf:ref}`lem-pdp-fubini`, applied to the function $(g,l)\mapsto f(g)h(l)\langle R(g,l)\xi,\eta\rangle$.
:::

:::{prf:lemma} Commuting representations
:label: lem-pdp-commuting

Let $\varphi$ and $\psi$ be nondegenerate representations of $C^*(G)$ and $C^*(L)$ on the same Hilbert space, with commuting ranges. There is a unitary representation $R$ of $G\times L$ on this space with $R_G(a)=\varphi(a)$ and $R_L(b)=\psi(b)$ for all $a\in C^*(G)$ and $b\in C^*(L)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_product_of_commuting`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/ProductGroupAlgebra.lean#L377-L415).
:::

:::{prf:proof}

By {prf:ref}`thm-igf-representations`, $\varphi$ and $\psi$ are the integrated forms of unitary representations $\pi$ of $G$ and $\sigma$ of $L$. Each $\psi(b)$ commutes with all $\varphi(a)$, and hence with all $\pi(g)$ by {prf:ref}`cor-igf-intertwiners`. So each $\pi(g)$ commutes with all $\psi(b)$, and hence with all $\sigma(l)$. Therefore $R(g,l)=\pi(g)\sigma(l)$ is a homomorphism into the unitary group. It is strongly continuous because

$$
\|\pi(g)\sigma(l)\xi-\pi(g_0)\sigma(l_0)\xi\|\leq\|\sigma(l)\xi-\sigma(l_0)\xi\|+\|\pi(g)\sigma(l_0)\xi-\pi(g_0)\sigma(l_0)\xi\| .
$$

Its restrictions to $G$ and $L$ are $\pi$ and $\sigma$.
:::

:::{prf:theorem} Group C*-algebra of a product, Remark A.3 of {cite}`Choi2023`
:label: thm-pdp-group-algebra

Let $G$ and $L$ be locally compact groups. There is a $*$-isomorphism $J\colon C^*(G)\otimes_{\max}C^*(L)\to C^*(G\times L)$ such that

$$
R(J(a\otimes b))=R_G(a)R_L(b)\qquad(a\in C^*(G),\ b\in C^*(L))
$$

for every unitary representation $R$ of $G\times L$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_productGroupAlgebra_equiv`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/ProductGroupAlgebra.lean#L434-L525).
:::

:::{prf:proof}

Let $(R^{(i)})$ be a family that contains one member of every class of irreducible unitary representations of $G\times L$, and let $D$ be the C*-algebra of the bounded families $(T_i)$ of operators $T_i\in B(H_{R^{(i)}})$. The $*$-homomorphism $\iota\colon C^*(G\times L)\to D$, $\iota(x)=(R^{(i)}(x))_i$, is injective by {prf:ref}`thm-prm-ideals-open-sets`(a), hence isometric. The $*$-homomorphisms $a\mapsto(R^{(i)}_G(a))_i$ and $b\mapsto(R^{(i)}_L(b))_i$ into $D$ have commuting ranges. Let $\Phi\colon C^*(G)\otimes_{\max}C^*(L)\to D$ be the $*$-homomorphism that {prf:ref}`thm-pdp-maximal-tensor` attaches to them. By {prf:ref}`lem-pdp-elementary`, $\Phi(f\otimes h)=\iota(f\times h)$ for $f\in C_c(G)$ and $h\in C_c(L)$. As $C_c(G)$ is dense in $C^*(G)$ and $C_c(L)$ in $C^*(L)$, the elements $f\otimes h$ span a dense subspace, and so $\Phi$ takes values in the closed subspace $\iota(C^*(G\times L))$. We put $J=\iota^{-1}\circ\Phi$. Then $J(f\otimes h)=f\times h$. For a unitary representation $R$ of $G\times L$ both sides of the formula are continuous in $a$ and $b$, and they agree for $a=f$ and $b=h$ by {prf:ref}`lem-pdp-elementary`. So they agree for all $a$ and $b$.

The homomorphism $J$ is injective. For suppose that $J(z)=0$ and $z\neq0$. By {prf:ref}`thm-prm-ideals-open-sets`(a) there is an irreducible representation $\tau$ of $C^*(G)\otimes_{\max}C^*(L)$ with $\tau(z)\neq0$. By {prf:ref}`prop-pdp-factors` and {prf:ref}`lem-pdp-commuting` there is a unitary representation $R$ of $G\times L$ with $\tau(a\otimes b)=R_G(a)R_L(b)=R(J(a\otimes b))$ for all $a$ and $b$. So $\tau=R\circ J$ and $\tau(z)=0$, a contradiction.

So $J$ is isometric and its range is closed. The range contains the functions $f\times h$. By {prf:ref}`lem-pdp-product-functions` every $F\in C_c(G\times L)$ is a limit in $L^1(G\times L)$ of finite sums of such functions, because uniform convergence of functions that vanish outside a fixed compact set implies convergence in $L^1$. So the range contains the dense subspace $C_c(G\times L)$, and $J$ is surjective.
:::

From now on we identify $C^*(G\times L)$ with $C^*(G)\otimes_{\max}C^*(L)$ by means of $J$. So $a\otimes b$ is an element of $C^*(G\times L)$, and $R(a\otimes b)=R_G(a)R_L(b)$.

(sec-pdp-representations)=
## Tensor products of representations

:::{prf:definition} Tensor product
:label: def-pdp-tensor

Let $\pi$ and $\sigma$ be unitary representations of $G$ and $L$. The representation $\pi\otimes\sigma$ of $G\times L$ on the Hilbert space tensor product $H_\pi\otimes H_\sigma$ is given by $(\pi\otimes\sigma)(g,l)=\pi(g)\otimes\sigma(l)$.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.tensorGroupRepresentation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/ProductRepresentations.lean#L277-L284).
:::

It is a unitary representation. The restrictions to the factors are $g\mapsto\pi(g)\otimes1$ and $l\mapsto1\otimes\sigma(l)$.

:::{prf:proposition} Integrated form
:label: prop-pdp-tensor-value

Let $\pi$ and $\sigma$ be unitary representations of $G$ and $L$. Then $(\pi\otimes\sigma)(a\otimes b)=\pi(a)\otimes\sigma(b)$ for all $a\in C^*(G)$ and $b\in C^*(L)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.choi_productGroupAlgebra_exists`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/ProductGroupAlgebraTensor.lean#L122-L145); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.leftForm_mul_rightForm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/ProductGroupAlgebraTensor.lean#L104-L114).
:::

:::{prf:proof}

For $\eta\in H_\sigma$ the operator $\xi\mapsto\xi\otimes\eta$ intertwines $\pi$ and the restriction of $\pi\otimes\sigma$ to $G$. So $(\pi\otimes\sigma)_G(a)(\xi\otimes\eta)=\pi(a)\xi\otimes\eta$ by {prf:ref}`cor-igf-intertwiners`. Similarly $(\pi\otimes\sigma)_L(b)(\xi\otimes\eta)=\xi\otimes\sigma(b)\eta$. The product of the two operators is $\pi(a)\otimes\sigma(b)$.
:::

:::{prf:theorem} Tensor products of irreducible representations
:label: thm-pdp-tensor-irreducible

Let $\pi$ and $\pi'$ be unitary representations of $G$, and $\sigma$ and $\sigma'$ unitary representations of $L$.

- (a) The representation $\pi\otimes\sigma$ is irreducible if and only if $\pi$ and $\sigma$ are irreducible.

- (b) If the four representations are irreducible, then $\pi\otimes\sigma$ and $\pi'\otimes\sigma'$ are equivalent if and only if $\pi$ is equivalent to $\pi'$ and $\sigma$ is equivalent to $\sigma'$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.tensorGroupRepresentation_isIrreducible`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/TensorIrreducible.lean#L340-L363); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.isIrreducible_of_tensor`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/TensorIrreducible.lean#L367-L393); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.tensorGroupRepresentation_equivalent`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/TensorIrreducible.lean#L397-L432); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.equivalent_of_tensor_equivalent`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/TensorIrreducible.lean#L436-L467).
:::

:::{prf:proof}

(a) Let $\pi$ and $\sigma$ be irreducible, and let $P$ be the orthogonal projection onto a closed invariant subspace of $H_\pi\otimes H_\sigma$. It commutes with $\pi\otimes\sigma$. For $\eta,\eta'\in H_\sigma$ let $A$ be the operator on $H_\pi$ with $\langle A\xi,\xi'\rangle=\langle P(\xi\otimes\eta),\xi'\otimes\eta'\rangle$. It commutes with $\pi$, so it is a scalar by Schur's lemma. Therefore

$$
\langle P(\xi\otimes\eta),\xi'\otimes\eta'\rangle=c(\eta,\eta')\langle\xi,\xi'\rangle\qquad(\xi,\xi'\in H_\pi,\ \eta,\eta'\in H_\sigma)
$$

for some numbers $c(\eta,\eta')$. By the same argument for $\sigma$ the left-hand side is also equal to $d(\xi,\xi')\langle\eta,\eta'\rangle$. For $\xi=\xi'=\xi_0$ with $\|\xi_0\|=1$ we get $c(\eta,\eta')=d(\xi_0,\xi_0)\langle\eta,\eta'\rangle$. So $P$ is the scalar $d(\xi_0,\xi_0)$, and as a projection it is $0$ or $1$. Conversely, let $\pi\otimes\sigma$ be irreducible. Then $H_\pi$ and $H_\sigma$ are not zero. If $V$ is a closed invariant subspace of $H_\pi$, then $V\otimes H_\sigma$ is a closed invariant subspace of $H_\pi\otimes H_\sigma$, so it is $0$ or the whole space, and $V$ is $0$ or $H_\pi$. The argument for $\sigma$ is the same.

(b) If $U\colon H_\pi\to H_{\pi'}$ and $W\colon H_\sigma\to H_{\sigma'}$ are unitary equivalences, then so is $U\otimes W$. Conversely, let $U\colon H_\pi\otimes H_\sigma\to H_{\pi'}\otimes H_{\sigma'}$ be a unitary equivalence. There are $\xi,\eta,\xi',\eta'$ with $\langle U(\xi\otimes\eta),\xi'\otimes\eta'\rangle\neq0$. Let $B\colon H_\pi\to H_{\pi'}$ be the bounded operator with $\langle B\zeta,\zeta'\rangle=\langle U(\zeta\otimes\eta),\zeta'\otimes\eta'\rangle$. It is not zero, and since $U$ intertwines $\pi\otimes\sigma$ and $\pi'\otimes\sigma'$ at the elements $(g,1)$ we have $B\pi(g)=\pi'(g)B$. So $\pi$ and $\pi'$ are equivalent by {prf:ref}`cor-cpd-intertwiners`. In the same way $\sigma$ and $\sigma'$ are equivalent.
:::

The next proposition recognises tensor products. Its proof uses the following remark. Let $(x_i)_{i\in I}$ and $(y_i)_{i\in I}$ be families in Hilbert spaces $X$ and $Y$ with $\langle x_i,x_j\rangle=\langle y_i,y_j\rangle$ for all $i,j$, and suppose that the $x_i$ span a dense subspace of $X$. Then $\|\sum_it_ix_i\|=\|\sum_it_iy_i\|$ for all finite sums, and so there is a unique linear isometry $T\colon X\to Y$ with $T(x_i)=y_i$ for all $i$.

:::{prf:proposition} Recognition of tensor products
:label: prop-pdp-recognition

Let $R$ be an irreducible unitary representation of $G\times L$ on $H$ and $p\neq0$ a projection on $H$ that commutes with $R(1,l)$ for all $l\in L$. Suppose that $p\,R(g,1)\,p$ is a scalar multiple of $p$ for every $g\in G$. Then $R$ is equivalent to $\pi\otimes\sigma$ for some irreducible unitary representations $\pi$ of $G$ and $\sigma$ of $L$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_tensor_equivalent_of_projection`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/TensorIrreducible.lean#L543-L641).
:::

:::{prf:proof}

Let $p\,R(g,1)\,p=w(g)p$. The space $pH$ is invariant under $R(1,l)$ for all $l$. Let $\sigma$ be the representation of $L$ on $pH$ given by $\sigma(l)k=R(1,l)k$. Choose a unit vector $e\in pH$, and let $\pi$ be the representation of $G$ on the closed linear span $H_\pi$ of the vectors $R(g,1)e$ that is given by $\pi(g)\xi=R(g,1)\xi$. For $g,g'\in G$ and $k,k'\in pH$,

$$
\langle R(g,1)k,R(g',1)k'\rangle=\langle p\,R(g'^{-1}g,1)\,p\,k,k'\rangle=w(g'^{-1}g)\langle k,k'\rangle .
$$

For $k=k'=e$ this says that $w(g'^{-1}g)=\langle\pi(g)e,\pi(g')e\rangle$. Hence

$$
\langle R(g,1)k,R(g',1)k'\rangle=\langle\pi(g)e\otimes k,\pi(g')e\otimes k'\rangle .
$$

The vectors $\pi(g)e\otimes k$ span a dense subspace of $H_\pi\otimes pH$. So there is a linear isometry $T\colon H_\pi\otimes pH\to H$ with $T(\pi(g)e\otimes k)=R(g,1)k$. For $(g',l)\in G\times L$,

$$
T\bigl(\pi(g')\pi(g)e\otimes\sigma(l)k\bigr)=R(g'g,1)R(1,l)k=R(g',l)R(g,1)k,
$$

so $T$ intertwines $\pi\otimes\sigma$ and $R$. The range of $T$ is closed, invariant and not zero, so it is $H$. Therefore $R$ is equivalent to $\pi\otimes\sigma$, and $\pi$ and $\sigma$ are irreducible by {prf:ref}`thm-pdp-tensor-irreducible`(a).
:::

(sec-pdp-projections)=
## Minimal projections

In this section $A$ is a C*-algebra and $\varphi\colon A\to B(H)$ a nonzero $*$-homomorphism. We say that $\varphi$ has *prime image* if for all $a,b\in A$ with $\varphi(a)\varphi(x)\varphi(b)=0$ for all $x\in A$ one has $\varphi(a)=0$ or $\varphi(b)=0$. The representations $R_G$, for $R$ irreducible, have this property ({prf:ref}`lem-pdp-prime`). Let

$$
C_\varphi=\{[\tau]\in\widehat A:\tau(a)=0\text{ for all }a\in A\text{ with }\varphi(a)=0\}.
$$

:::{prf:lemma} The hull of the kernel
:label: lem-pdp-hull

The set $C_\varphi$ is closed in $\widehat A$ and is a Baire space, and $\varphi(a)=0$ if and only if $\tau(a)=0$ for all $[\tau]\in C_\varphi$. If $\varphi$ has prime image, any two nonempty relatively open subsets of $C_\varphi$ have a common point.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.isClosed_kernelHull`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/MinimalProjection.lean#L70-L77); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.algebraDual_baireSpace`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/MinimalProjection.lean#L34-L38); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.apply_eq_zero_iff_kernelHull`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/MinimalProjection.lean#L47-L59); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.isPreirreducible_kernelHull`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/MinimalProjection.lean#L96-L114).
:::

:::{prf:proof}

The kernel $I$ of $\varphi$ is a closed ideal. The first statement about $\varphi(a)$ is {prf:ref}`thm-prm-ideals-open-sets`(a). The set $C_\varphi$ is the complement of the open set of $\widehat A$ that belongs to $I$, and it is homeomorphic to the spectrum of the C*-algebra $A/I$, a Baire space by {prf:ref}`thm-prm-baire`. A nonempty relatively open subset of $C_\varphi$ contains a nonempty set of the form $\{[\tau]\in C_\varphi:\tau(a)\neq0\}$. Let two sets of this form be given by $a$ and $b$. Then $\varphi(a)\neq0$ and $\varphi(b)\neq0$, and if $\varphi$ has prime image, $\varphi(axb)\neq0$ for some $x\in A$. So $\tau(axb)\neq0$ for some $[\tau]\in C_\varphi$, and this $[\tau]$ belongs to both sets.
:::

:::{prf:lemma} Prime images of separable algebras
:label: lem-pdp-prime-primitive

If $A$ is separable and $\varphi$ has prime image, there is an irreducible representation of $A$ with the same kernel as $\varphi$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_irreducible_kernel_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/MinimalProjection.lean#L118-L150).
:::

:::{prf:proof}

By {prf:ref}`thm-prm-topology` the space $\operatorname{Prim}(A)$ has a countable base. So has $\widehat A$, since its open sets are the preimages of the open sets of $\operatorname{Prim}(A)$. Let $V_1,V_2,\dots$ be the members of the base that meet $C_\varphi$. By {prf:ref}`lem-pdp-hull` the sets $V_n\cap C_\varphi$ are open and dense in the Baire space $C_\varphi$, so there is a point $[\tau]\in C_\varphi$ that belongs to all of them. If $\varphi(a)\neq0$, the open set $\{\tau':\tau'(a)\neq0\}$ meets $C_\varphi$, so it contains one of the sets $V_n$, and hence $\tau(a)\neq0$. If $\varphi(a)=0$, then $\tau(a)=0$ because $[\tau]\in C_\varphi$.
:::

:::{prf:theorem} Minimal projections
:label: thm-pdp-minimal-projection

Let $\varphi$ be a nonzero $*$-homomorphism from a C*-algebra $A$ to $B(H)$ with prime image. Suppose that

- (a) every irreducible representation of $A$ is finite dimensional, or

- (b) $A$ is separable and of type I.

Then $\varphi(A)$ contains a projection $p\neq0$ such that $pTp$ is a scalar multiple of $p$ for every $T\in\varphi(A)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_minimalProjection_of_finite`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/MinimalProjection.lean#L379-L529); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_minimalProjection_of_separable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/MinimalProjection.lean#L155-L192).
:::

:::{prf:proof}

Suppose (b), and let $\tau$ be an irreducible representation of $A$ with the same kernel as $\varphi$ ({prf:ref}`lem-pdp-prime-primitive`). Let $q$ be the projection onto the line spanned by a unit vector $\xi\in H_\tau$. As $A$ is of type I, $q=\tau(a)$ for some $a\in A$. For $b\in A$ we have $q\tau(b)q=\langle\tau(b)\xi,\xi\rangle q$. Since $\tau(A)$ and $\varphi(A)$ are both isomorphic to the quotient of $A$ by the common kernel, $p=\varphi(a)$ has the required properties.

Suppose (a). Call self-adjoint elements $T_0,\dots,T_n$ of $\varphi(A)$ *orthogonal* if $T_iT_j=0$ for $i\neq j$. We first show that there is $n$ such that every orthogonal family $T_0,\dots,T_n$ contains the element $0$. For $n\in\mathbb{N}$ let $F_n$ be the set of the $[\tau]\in C_\varphi$ such that for all $x_0,\dots,x_n\in A$ for which $\varphi(x_0),\dots,\varphi(x_n)$ is an orthogonal family of self-adjoint elements, $\tau(x_i)=0$ for some $i$. It is closed, as an intersection of finite unions of closed sets. If $[\tau]\in C_\varphi$ and $\varphi(x_0),\dots,\varphi(x_n)$ is such a family, then $\tau(x_i)^*\tau(x_j)=0$ for $i\neq j$, so the ranges of the operators $\tau(x_i)$ are orthogonal to each other. If none of them is $0$, then $\dim H_\tau\geq n+1$. So $[\tau]\in F_n$ for $n=\dim H_\tau$, and $C_\varphi=\bigcup_nF_n$. As $C_\varphi$ is a nonempty Baire space, some $F_n$ contains a nonempty relatively open subset $V$ of $C_\varphi$. Let $\varphi(x_0),\dots,\varphi(x_n)$ be an orthogonal family. If none of its members were $0$, the sets $\{[\tau]\in C_\varphi:\tau(x_i)\neq0\}$ would be nonempty, and by {prf:ref}`lem-pdp-hull` they would have a common point with $V$. This contradicts $V\subseteq F_n$.

So there is an orthogonal family $T_1,\dots,T_m$ of nonzero elements of the largest possible size $m$, and $m\geq1$ because $\varphi(a^*a)\neq0$ for some $a$. Let $D$ be the C*-algebra of the elements $y\in\varphi(A)$ with $yT_i=T_iy=0$ for $2\leq i\leq m$. It contains $T_1$, and by the choice of $m$ it does not contain two nonzero self-adjoint elements with product $0$. Let $y\in D$ be self-adjoint. If the spectrum of $y$ contained two different nonzero numbers, the functional calculus would give continuous functions $f$ and $h$ with $f(0)=h(0)=0$ and $fh=0$ such that $f(y)$ and $h(y)$ are nonzero elements of $D$ with product $0$. So the spectrum of $y$ contains at most one nonzero number $s$, and then $y^2=sy$. For $y=T_1$ this gives a projection $p=s^{-1}T_1\neq0$ in $D$.

Let $b\in\varphi(A)$ be self-adjoint and $d=pbp$. This is a self-adjoint element of $D$ with $pd=dp=d$. Suppose that $d$ is not a multiple of $p$. Then the spectrum of $d$ in the C*-algebra $pDp$ with unit $p$ contains two different numbers $r_1$ and $r_2$. For a real number $r$ with $r_1+r\neq0$ and $r_2+r\neq0$ the self-adjoint element $d+rp$ of $D$ has the two different nonzero numbers $r_1+r$ and $r_2+r$ in its spectrum, a contradiction. So $pbp$ is a multiple of $p$ for self-adjoint $b$, and therefore for every $b\in\varphi(A)$.
:::

(sec-pdp-dual)=
## The dual of a product

:::{prf:lemma} Restrictions of irreducible representations
:label: lem-pdp-prime

Let $R$ be an irreducible unitary representation of $G\times L$ on $H$. The representation $R_G$ of $C^*(G)$ has prime image.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.leftForm_prime`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/ProductDualFactorization.lean#L103-L142).
:::

:::{prf:proof}

Let $a,b\in C^*(G)$ with $R_G(a)R_G(x)R_G(b)=0$ for all $x\in C^*(G)$, and let $V$ be the closed subspace of the vectors $\zeta\in H$ with $R_G(a)R_G(x)\zeta=0$ for all $x$. It is invariant under $R_G(C^*(G))$, hence under $R(g,1)$ for $g\in G$ ({prf:ref}`cor-igf-intertwiners`). It is invariant under $R(1,l)$ for $l\in L$, because these operators commute with $R_G(a)$ and $R_G(x)$. So $V=0$ or $V=H$. The range of $R_G(b)$ is contained in $V$. If $V=0$, then $R_G(b)=0$. If $V=H$, then $R_G(a)R_G(x)=0$ for all $x$, and $R_G(a)=0$ because $R_G$ is nondegenerate.
:::

:::{prf:theorem} Factorisation, Proposition A.1 of {cite}`Choi2023`
:label: thm-pdp-factorisation

Let $G$ and $L$ be locally compact groups, one of which is a Moore group, or is second countable and of type I. Every irreducible unitary representation of $G\times L$ is equivalent to $\pi\otimes\sigma$ for some irreducible unitary representations $\pi$ of $G$ and $\sigma$ of $L$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_tensor_equivalent`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/ProductDualFactorization.lean#L250-L260).
:::

:::{prf:proof}

By symmetry we may assume that $G$ is the group with the additional property. If $G$ is a Moore group, all irreducible representations of $C^*(G)$ are finite dimensional. If $G$ is second countable, $C^*(G)$ is separable. So {prf:ref}`lem-pdp-prime` and {prf:ref}`thm-pdp-minimal-projection` give $a\in C^*(G)$ such that $p=R_G(a)$ is a nonzero projection and $pR_G(b)p\in\mathbb{C}p$ for all $b\in C^*(G)$. The projection $p$ commutes with $R(1,l)$ for $l\in L$. Let $g\in G$. By {prf:ref}`prop-igf-left-translation`, $R(g,1)R_G(f)=R_G(L_gf)$ for $f\in L^1(G)$, so $p\,R(g,1)R_G(f)\,p\in\mathbb{C}p$. As $\mathbb{C}p$ is closed and $L^1(G)$ is dense in $C^*(G)$, we have $p\,R(g,1)R_G(b)\,p\in\mathbb{C}p$ for all $b\in C^*(G)$. For $b=a$ this says that $p\,R(g,1)\,p\in\mathbb{C}p$. Now {prf:ref}`prop-pdp-recognition` applies.
:::

For the topology we need to know how a representation $\pi'$ close to $\pi$ in $\widehat G$ is related to $\pi$. Every vector state of $\pi$ can be approximated by vector states of $\pi'$.

:::{prf:proposition} Vector states of nearby representations
:label: prop-pdp-states

Let $\pi$ be an irreducible unitary representation of $G$, $\xi\in H_\pi$ a unit vector, $F$ a finite subset of $C^*(G)$ and $\varepsilon>0$. The classes $[\pi']\in\widehat G$ for which there is a unit vector $\xi'\in H_{\pi'}$ with

$$
|\langle\pi'(a)\xi',\xi'\rangle-\langle\pi(a)\xi,\xi\rangle|<\varepsilon\qquad(a\in F)
$$

form a neighbourhood of $[\pi]$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.image_mem_nhds_of_mem_pointedNhds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/ProductDualTopology.lean#L102-L134).
:::

:::{prf:proof}

By {prf:ref}`thm-kte-excision` there is $b\in C^*(G)$ with $\pi(b^*b)\neq0$ such that the inequalities hold for every representation $\pi'$ and every unit vector $\xi'$ in the range of $\pi'(b^*b)$. The set of the $[\pi']$ with $\pi'(b^*b)\neq0$ is an open set that contains $[\pi]$, and for its members there is such a vector.
:::

:::{prf:theorem} The dual of a product, Remark 2.14 and Proposition A.1 of {cite}`Choi2023`
:label: thm-pdp-dual

Let $G$ and $L$ be locally compact groups, one of which is a Moore group, or is second countable and of type I. The map $([\pi],[\sigma])\mapsto[\pi\otimes\sigma]$ is a homeomorphism from $\widehat G\times\widehat L$ onto $\widehat{G\times L}$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.choi_productDual_exists`](https://github.com/eulogica/PaperFormalizerToolkit/blob/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers/ProductDualTopology.lean#L487-L498).
:::

:::{prf:proof}

The map is well defined and injective by {prf:ref}`thm-pdp-tensor-irreducible`, and surjective by {prf:ref}`thm-pdp-factorisation`.

*The inverse is continuous.* Let $a\in C^*(G)$. By {prf:ref}`prop-pdp-tensor-value`, $(\pi\otimes\sigma)(a\otimes b)=\pi(a)\otimes\sigma(b)$, which is different from $0$ if and only if $\pi(a)\neq0$ and $\sigma(b)\neq0$. For every $\sigma$ there is $b\in C^*(L)$ with $\sigma(b)\neq0$. So the set of the classes $[\pi\otimes\sigma]$ with $\pi(a)\neq0$ is the union over $b\in C^*(L)$ of the open sets $\{[R]:R(a\otimes b)\neq0\}$, and hence it is open. The argument for $L$ is the same.

*The map is continuous.* Let $x\in C^*(G\times L)$ and $(\pi\otimes\sigma)(x)\neq0$. We have to find neighbourhoods of $[\pi]$ and $[\sigma]$ such that $(\pi'\otimes\sigma')(x)\neq0$ for all $[\pi']$ and $[\sigma']$ in them. There are unit vectors $\xi\in H_\pi$ and $\eta\in H_\sigma$ with $(\pi\otimes\sigma)(x)(\xi\otimes\eta)\neq0$. Let $y=x^*x$ and

$$
4\delta=\langle(\pi\otimes\sigma)(y)(\xi\otimes\eta),\xi\otimes\eta\rangle=\|(\pi\otimes\sigma)(x)(\xi\otimes\eta)\|^2>0 .
$$

There are $a_1,\dots,a_n\in C^*(G)$ and $b_1,\dots,b_n\in C^*(L)$ with $\|y-\sum_ia_i\otimes b_i\|<\delta$. For representations $\pi'$ and $\sigma'$ and unit vectors $\xi'$ and $\eta'$, {prf:ref}`prop-pdp-tensor-value` gives

$$
\Bigl\langle(\pi'\otimes\sigma')\Bigl(\sum_ia_i\otimes b_i\Bigr)(\xi'\otimes\eta'),\xi'\otimes\eta'\Bigr\rangle=\sum_i\langle\pi'(a_i)\xi',\xi'\rangle\langle\sigma'(b_i)\eta',\eta'\rangle .
$$

By {prf:ref}`prop-pdp-states`, for $[\pi']$ in a neighbourhood of $[\pi]$ and $[\sigma']$ in a neighbourhood of $[\sigma]$ there are unit vectors $\xi'$ and $\eta'$ for which this sum differs by less than $\delta$ from the corresponding sum for $\pi$, $\sigma$, $\xi$ and $\eta$. Then the real part of $\langle(\pi'\otimes\sigma')(y)(\xi'\otimes\eta'),\xi'\otimes\eta'\rangle$ is greater than $4\delta-3\delta>0$, and so $(\pi'\otimes\sigma')(x)\neq0$.
:::

Choi states {prf:ref}`thm-pdp-factorisation` and {prf:ref}`thm-pdp-dual` under the condition that one of the groups is of type I, without a condition of countability. The proof above uses separability only in {prf:ref}`lem-pdp-prime-primitive`. Moore groups need not be second countable, and for them part (a) of {prf:ref}`thm-pdp-minimal-projection` replaces that lemma. For the dual of a product of two Moore groups, which is needed in [](#sec-fmr-products-examples), this is sufficient.

:::{prf:example}
:label: ex-pdp-icc

Let $\Gamma$ be an infinite discrete group in which every conjugacy class other than $\{1\}$ is infinite, for example a free group on two generators. Let $R$ be the representation of $\Gamma\times\Gamma$ on $\ell^2(\Gamma)$ with $R(g,l)\delta_h=\delta_{ghl^{-1}}$, where $(\delta_h)_{h\in\Gamma}$ is the standard basis. It is irreducible: if a bounded operator $T$ commutes with $R$, then $T\delta_1$ is invariant under the operators $R(g,g)$. So it is a square-summable function that is constant on conjugacy classes, and therefore $T\delta_1=c\,\delta_1$ for some $c\in\mathbb{C}$. Then $T\delta_g=T R(g,1)\delta_1=c\,\delta_g$ for all $g$, and $T=c$.

The representation $R$ is not equivalent to a tensor product $\pi\otimes\sigma$. Suppose that it is. Let $\zeta$ be the vector of $H_\pi\otimes H_\sigma$ that corresponds to $\delta_1$, and $\omega(T)=\langle(T\otimes1)\zeta,\zeta\rangle$ for $T\in B(H_\pi)$. Then $\omega(1)=1$, and $\omega(\pi(g))=\langle R(g,1)\delta_1,\delta_1\rangle$ is $0$ for $g\neq1$. So $\omega(\pi(g)\pi(h))=\omega(\pi(h)\pi(g))$ for all $g,h\in\Gamma$. The operators $\pi(g)$ span a strongly dense subalgebra of $B(H_\pi)$, since $\pi$ is irreducible, and $\omega$ is strongly continuous on bounded sets. By Kaplansky's density theorem $\omega(ST)=\omega(TS)$ for all $S,T\in B(H_\pi)$. In particular $\omega$ takes the same value on all projections of rank one. If $H_\pi$ is infinite dimensional, this value is $0$, because the sum of $n$ orthogonal projections of rank one has value at most $1$ for every $n$; then $\omega$ vanishes on all projections of finite rank, and by continuity $\omega(1)=0$, a contradiction. If $H_\pi$ is finite dimensional, then the operators $\pi(g)$ are linearly independent, because $\omega(\pi(h)^*\pi(g))=0$ for $g\neq h$ and $\omega(\pi(g)^*\pi(g))=1$. This is impossible, since $\Gamma$ is infinite. So by {prf:ref}`thm-pdp-factorisation` the countable group $\Gamma$ is not of type I.
:::

% formalisation-note
Every theorem, proposition and lemma of this entry is formalised in Lean in the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/458859ded86ec3c0997042062505920b947dcf1e/Papers/PedersenFellMooreRanks/Helpers) (commit `458859d`, Lean 4.33.0 with Mathlib), in the files `HaarProductIntegral`, `MaximalCStarTensorProduct`, `MaximalTensorFactorization`, `ProductGroupAlgebra`, `ProductGroupAlgebraTensor`, `TensorIrreducible`, `MinimalProjection`, `ProductDualFactorization` and `ProductDualTopology` of `Papers/PedersenFellMooreRanks/Helpers`. The code contains no `sorry`, and the results of this entry depend on no axioms other than `propext`, `Classical.choice` and `Quot.sound`. The construction of the maximal tensor product for unital algebras is taken from external files that the toolkit includes. The formalisation constructs the maximal tensor product of nonunital algebras $A$ and $B$ as the closed span of the elements $a\otimes b$ in the maximal tensor product of their unitisations, and it proves {prf:ref}`prop-pdp-factors` by extending $\tau$ from this ideal to the whole algebra; the proof given here is more direct. The Haar measure of $G\times L$ is not normalised in the formalisation, so the constant $c$ of {prf:ref}`lem-pdp-fubini` appears in {prf:ref}`lem-pdp-elementary`. In {prf:ref}`thm-pdp-minimal-projection`, instead of two spectral values of $d$ the formalisation compares the equations $(d+rp)^2=s(d+rp)$ for $r=0,1,2$. The groups in the formalisation belong to the same universe, and the unitary dual consists of the classes of the irreducible representations on Hilbert spaces in that universe. {prf:ref}`ex-pdp-icc` is not formalised. Until December 2026 the formalisation of the paper on Moore groups assumed {prf:ref}`thm-pdp-group-algebra` and {prf:ref}`thm-pdp-dual` as axioms.
