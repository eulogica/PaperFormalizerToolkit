---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-rcp-reduced-crossed-products)=
# Reduced crossed products: exactness, nuclearity and simplicity

An action of a discrete group $\Gamma$ on a C*-algebra $A$ gives rise to the reduced crossed product $A\rtimes_r\Gamma$, an algebra of operators on square-summable functions on $\Gamma$. For $A=\mathbb{C}$ it is the reduced group C*-algebra $C^*_r(\Gamma)$. Properties of $\Gamma$ and of the action are reflected in the algebra, and this entry proves some classical results of this kind.

Kirchberg and Wassermann showed that the functor $A\mapsto A\rtimes_r\Gamma$ preserves short exact sequences if and only if tensoring with $C^*_r(\Gamma)$ does {cite}`KirchbergWassermann1999MathAnn`. Such groups are called exact. Guentner, Higson and Weinberger proved that countable linear groups are exact {cite}`GuentnerHigsonWeinberger2005`; we treat discrete subgroups of $\mathrm{GL}_n(\mathbb{R})$, such as $\mathrm{SL}_n(\mathbb{Z})$, with kernels of positive type, which are known to characterise exactness by a theorem of Ozawa {cite}`Ozawa2000`. Lance showed that $C^*_r(\Gamma)$ is nuclear only if $\Gamma$ is amenable {cite}`Lance1973`, and his argument also applies to crossed products by actions that preserve a probability measure. Finally, crossed products of compact spaces by free minimal actions are simple, by a theorem of Archbold and Spielberg {cite}`ArchboldSpielberg1994`.

Two elementary tools are used all the time: the norm of an operator on functions on $\Gamma$ is the supremum of the norms of its finite submatrices ({prf:ref}`thm-rcp-finite-sections`), and multiplication of the entries of a matrix by those of a kernel of positive type is contractive ({prf:ref}`lem-rcp-schur`).

This entry contains:

- [](#sec-rcp-sections): reduced crossed products and finite sections ({prf:ref}`thm-rcp-finite-sections`);

- [](#sec-rcp-exact): exact groups and exact C*-algebras ({prf:ref}`thm-rcp-kirchberg-wassermann` and {prf:ref}`thm-rcp-exact-crossed-products`);

- [](#sec-rcp-kernels): kernels of positive type and discrete linear groups ({prf:ref}`thm-rcp-kernels-exact` and {prf:ref}`thm-rcp-linear-groups`);

- [](#sec-rcp-nuclear): amenability and nuclearity ({prf:ref}`thm-rcp-day`, {prf:ref}`thm-rcp-invariant-states` and {prf:ref}`thm-rcp-lance`);

- [](#sec-rcp-simple): simplicity for free minimal actions ({prf:ref}`thm-rcp-simplicity`).

(sec-rcp-sections)=
## Finite sections

:::{prf:definition} Reduced crossed product
:label: def-rcp-reduced-crossed-product

Let $\alpha$ be an action of a discrete group $\Gamma$ on a C*-algebra $A$ by automorphisms, and represent $A$ faithfully on a Hilbert space $H$. For $a\in A$ and $g\in\Gamma$ define operators on $\ell^2(\Gamma,H)$ by

$$
(aF)(s)=\alpha_s^{-1}(a)F(s),\qquad(u_gF)(s)=F(g^{-1}s).
$$

Then $u_gau_g^*=\alpha_g(a)$. The *reduced crossed product* $A\rtimes_r\Gamma$ is the norm closure of the $*$-algebra of all finite sums $\sum_ga_gu_g$ with $a_g\in A$. For $A=\mathbb{C}$ we write $\lambda_g$ for $u_g$; the operators $\lambda_g$ form the *left regular representation*, and $C^*_r(\Gamma)=\mathbb{C}\rtimes_r\Gamma$ is the *reduced group C*-algebra*.

Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.FaithfulRegularSystem`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/FaithfulRegularSystem.lean#L29-L39); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.FaithfulRegularSystem.Algebra`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/FaithfulRegularSystem.lean#L47-L48); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.ReducedRegularGroupAlgebra`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/ReducedRegularGroupAlgebra.lean#L31-L31).
:::

Operators on $\ell^2(\Gamma,H)$ have matrices $(T_{s,t})_{s,t\in\Gamma}$ with entries in $B(H)$. The entries of $\sum_ga_gu_g$ are $\alpha_s^{-1}(a_{st^{-1}})$.

:::{prf:theorem} Norms of finite sections
:label: thm-rcp-finite-sections

- (a) For a finite sum $x=\sum_ga_gu_g$ in $A\rtimes_r\Gamma$,
$$
\|x\|=\sup_K\bigl\|\bigl(\alpha_s^{-1}(a_{st^{-1}})\bigr)_{s,t\in K}\bigr\|,
$$

where $K$ runs over the finite subsets of $\Gamma$ and the norm is that of the C*-algebra of $K\times K$ matrices over $A$. In particular the norm does not depend on the faithful representation of $A$.

- (b) An equivariant $*$-homomorphism $\varphi\colon A\to B$ induces a $*$-homomorphism $\varphi\rtimes\Gamma\colon A\rtimes_r\Gamma\to B\rtimes_r\Gamma$ with $\sum_ga_gu_g\mapsto\sum_g\varphi(a_g)u_g$. It is injective if $\varphi$ is injective, and surjective if $\varphi$ is surjective.

- (c) For $g\in\Gamma$ there is a contraction $E_g\colon A\rtimes_r\Gamma\to A$ with $E_g\bigl(\sum_ha_hu_h\bigr)=a_g$, and these contractions satisfy $E_g\circ(\varphi\rtimes\Gamma)=\varphi\circ E_g$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.norm_regularHilbertFiniteOperator_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/RegularFiniteSections.lean#L98-L108); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.norm_coefficientSection_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/RegularFiniteSections.lean#L111-L118); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.norm_regularHilbertFiniteOperator_mapRange_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/RegularFiniteSections.lean#L138-L147); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.norm_regularHilbertFiniteOperator_mapRange`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/RegularFiniteSections.lean#L150-L162); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.FaithfulRegularSystem.Equivariant.injective_map`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/RegularDiscreteGroupExactness.lean#L66-L73); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.FaithfulRegularSystem.surjective_map`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/RegularDiscreteGroupExactness.lean#L76-L83); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.FaithfulRegularSystem.coefficient`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/KernelExactness.lean#L48-L49); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.FaithfulRegularSystem.norm_apply_le_norm_finite`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/KernelExactness.lean#L35-L45); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.FaithfulRegularSystem.coefficient_map`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/KernelExactness.lean#L228-L237).
:::

:::{prf:proof}

(a) The matrix over $K$ is the compression of $x$ to the functions supported in $K$, so its norm is at most $\|x\|$. Conversely, $\langle xF,G\rangle$ for finitely supported $F$ and $G$ is computed in the matrix over a set $K$ that contains both supports.

(b) The homomorphism of matrix algebras induced by $\varphi$ is contractive, and isometric if $\varphi$ is injective. By (a) the map on finite sums is contractive, or isometric. The range of a $*$-homomorphism of C*-algebras is closed.

(c) The entry of $x$ at $(g,1)$ is $\alpha_g^{-1}(a_g)$ for a finite sum $x$. So $\|a_g\|\leq\|x\|$, and $E_g$ extends to the closure. The equation for $\varphi$ holds for finite sums, hence for all $x$. Note that by continuity every $x\in A\rtimes_r\Gamma$ has the entry $\alpha_s^{-1}(E_{st^{-1}}(x))$ at $(s,t)$.
:::

(sec-rcp-exact)=
## Exact C*-algebras and exact groups

:::{prf:definition} Exactness
:label: def-rcp-exact

A C*-algebra $A$ is *exact* if for every short exact sequence $0\to I\to D\to Q\to0$ of C*-algebras the sequence $0\to A\otimes_{\min}I\to A\otimes_{\min}D\to A\otimes_{\min}Q\to0$ is exact. A discrete group $\Gamma$ is *exact* if for every equivariant short exact sequence $0\to I\to D\to Q\to0$ of C*-algebras with actions of $\Gamma$ the sequence $0\to I\rtimes_r\Gamma\to D\rtimes_r\Gamma\to Q\rtimes_r\Gamma\to0$ is exact.

Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.CStarExact`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/SpatialTensorExactness.lean#L66-L72); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.RegularDiscreteGroupExact`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/RegularDiscreteGroupExactness.lean#L28-L37).
:::

Nuclear C*-algebras are exact ({prf:ref}`thm-tnn-exactness`). In both sequences the first map is always injective and the second always surjective, and the range of the first is contained in the kernel of the second. So the question is whether this inclusion is an equality.

:::{prf:lemma} Exactness and bounded lifts
:label: lem-rcp-bounded-lifts

Let $A$ be a C*-algebra and $0\to I\to D\to Q\to0$ a short exact sequence of C*-algebras. The sequence $0\to A\otimes_{\min}I\to A\otimes_{\min}D\to A\otimes_{\min}Q\to0$ is exact if and only if there is a constant $C$ such that every $y\in A\odot Q$ is the image of some $x\in A\odot D$ with $\|x\|_{\min}\leq C\|y\|_{\min}$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.minimalCStarTensorMap_shortExact_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/ExactnessLifting.lean#L33-L71).
:::

:::{prf:proof}

Let the condition hold and let $x\in A\otimes_{\min}D$ be in the kernel. Choose $x_n\in A\odot D$ with $x_n\to x$. The images of the $x_n$ tend to $0$, so they are the images of elements $x_n'\in A\odot D$ with $x_n'\to0$. Then $x_n-x_n'\in A\odot I$ and $x_n-x_n'\to x$.

Let the sequence be exact. By the open mapping theorem there is a constant $C$ such that every $y\in A\odot Q$ with $y\neq0$ is the image of some $\hat x\in A\otimes_{\min}D$ with $\|\hat x\|<C\|y\|_{\min}$. Let $x_0\in A\odot D$ be a preimage of $y$. Then $\hat x-x_0$ is in the kernel, so it is a limit of elements $w\in A\odot I$, and $x=x_0+w$ satisfies $\|x\|_{\min}<C\|y\|_{\min}$ if $w$ is close to $\hat x-x_0$.
:::

:::{prf:theorem} Kirchberg–Wassermann, Theorem 5.2 of {cite}`KirchbergWassermann1999MathAnn`
:label: thm-rcp-kirchberg-wassermann

A discrete group $\Gamma$ is exact if and only if the C*-algebra $C^*_r(\Gamma)$ is exact.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.kirchbergWassermann1999_theorem_5_2_exact_regular_action_sequences`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/RegularDiscreteGroupExactness.lean#L93-L128); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.reducedRegularGroupAlgebra_exact`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/LinearGroupExactness.lean#L83-L87).
:::

:::{prf:proof}

If $\Gamma$ is exact, then $C^*_r(\Gamma)=\mathbb{C}\rtimes_r\Gamma$ is exact by {prf:ref}`thm-rcp-exact-crossed-products` below. Conversely, let $C^*_r(\Gamma)$ be exact, let $0\to I\to D\xrightarrow{q}Q\to0$ be an equivariant exact sequence, $W=D\rtimes_r\Gamma$, and let $J\subseteq W$ be the image of $I\rtimes_r\Gamma$, which is a closed ideal.

*Comultiplications.* Let $L\subseteq D$ be an invariant closed ideal and $J'\subseteq W$ a closed ideal that contains $L$. Then

$$
\Bigl\|\sum_g\lambda_g\otimes[a_gu_g]\Bigr\|_{\min}\leq\Bigl\|\sum_g[a_g]u_g\Bigr\|,
$$

where the first norm is that of $C^*_r(\Gamma)\otimes_{\min}(W/J')$ and the second that of $(D/L)\rtimes_r\Gamma$. For the first norm is the supremum of the norms of the matrices $([a_{st^{-1}}u_{st^{-1}}])_{s,t\in K}$ over $W/J'$, as in {prf:ref}`thm-rcp-finite-sections`(a). The map

$$
(c_{s,t})_{s,t\in K}\longmapsto\bigl(\alpha_s(c_{s,t})u_{st^{-1}}\bigr)_{s,t\in K}
$$

is a $*$-homomorphism from the $K\times K$ matrices over $D$ to those over $W$, and it induces a $*$-homomorphism from the matrices over $D/L$ to those over $W/J'$, which is contractive. Apply it to $c_{s,t}=\alpha_s^{-1}(a_{st^{-1}})$.

With $L=0$ and $J'=0$ we obtain a $*$-homomorphism $\delta\colon W\to C^*_r(\Gamma)\otimes_{\min}W$ with $\delta(au_g)=\lambda_g\otimes au_g$. With $L=I$ and $J'=J$ we obtain

$$
\|(\mathrm{id}\otimes p)(\delta(x))\|\leq\|(q\rtimes\Gamma)(x)\|\qquad(x\in W),
$$

where $p\colon W\to W/J$ is the quotient map.

*The diagonal.* Let $W$ act on $\ell^2(\Gamma,H)$ and let $S\colon\ell^2(\Gamma,H)\to\ell^2(\Gamma)\otimes\ell^2(\Gamma,H)$ be the isometry with $S(\delta_t\otimes\xi)=\delta_t\otimes\delta_t\otimes\xi$. Then $\Delta(T)=S^*TS$ satisfies $\Delta(\lambda_g\otimes au_h)=au_g$ if $g=h$, and $\Delta(\lambda_g\otimes au_h)=0$ otherwise. So $\Delta$ is a contraction of $C^*_r(\Gamma)\otimes_{\min}W$ to $W$. It satisfies $\Delta(\delta(x))=x$ for $x\in W$, and it maps $C^*_r(\Gamma)\otimes_{\min}J$ to $J$.

Let $x\in W$ with $(q\rtimes\Gamma)(x)=0$. Then $\delta(x)$ is in the kernel of $\mathrm{id}\otimes p$. As $C^*_r(\Gamma)$ is exact, $\delta(x)\in C^*_r(\Gamma)\otimes_{\min}J$, and $x=\Delta(\delta(x))\in J$.
:::

:::{prf:theorem} Crossed products by exact groups, Corollary 5.3 of {cite}`AraExelKatsura2013`
:label: thm-rcp-exact-crossed-products

If an exact discrete group $\Gamma$ acts on an exact C*-algebra $A$, then $A\rtimes_r\Gamma$ is exact.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.FaithfulRegularSystem.cstarExact_algebra`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/RegularCrossedExactness.lean#L284-L287).
:::

:::{prf:proof}

Let $D$ be a C*-algebra. Represent $A$ and $D$ faithfully on $H$ and $K$. On $\ell^2(\Gamma,H)\otimes K=\ell^2(\Gamma,H\otimes K)$ the operator $au_g\otimes d$ is equal to $(a\otimes d)u_g$. So $(A\rtimes_r\Gamma)\otimes_{\min}D=(A\otimes_{\min}D)\rtimes_r\Gamma$, for the action $\alpha\otimes\mathrm{id}$, and this identification is natural in $D$. For an exact sequence $0\to I\to D\to Q\to0$ the sequence of the algebras $A\otimes_{\min}I$, $A\otimes_{\min}D$ and $A\otimes_{\min}Q$ is exact because $A$ is exact, and the sequence of their crossed products is exact because $\Gamma$ is exact.
:::

(sec-rcp-kernels)=
## Kernels of positive type and linear groups

A real function $k$ on $X\times X$ is a *kernel of positive type* on the set $X$ if all matrices $(k(x_i,x_j))_{i,j}$ with $x_1,\dots,x_n\in X$ are positive semidefinite. If moreover $k(x,x)=1$ for all $x$, then $|k(x,y)|\leq1$ for all $x$ and $y$.

:::{prf:lemma} Schur multiplication
:label: lem-rcp-schur

Let $k$ be a real positive semidefinite $n\times n$ matrix with $k_{ss}=1$ for all $s$, and let $M=(M_{st})$ be an $n\times n$ matrix of operators on a Hilbert space. Then $\|(k_{st}M_{st})\|\leq\|M\|$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.norm_schurMul_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Foundations/Operator/SchurMultiplier.lean#L26-L85).
:::

:::{prf:proof}

Write $k=B^{\mathsf{T}}B$ with a real $n\times n$ matrix $B$, and let $D_l$ be the diagonal matrix with entries $B_{l1},\dots,B_{ln}$. Then $(k_{st}M_{st})=\sum_lD_lMD_l$ and $\sum_lD_l^2=1$. For vectors $F$ and $G$,

$$
\Bigl|\Bigl\langle\sum_lD_lMD_lF,G\Bigr\rangle\Bigr|\leq\|M\|\sum_l\|D_lF\|\,\|D_lG\|\leq\|M\|\Bigl(\sum_l\|D_lF\|^2\Bigr)^{1/2}\Bigl(\sum_l\|D_lG\|^2\Bigr)^{1/2}=\|M\|\,\|F\|\,\|G\| .
$$
:::

:::{prf:definition} Finite kernels
:label: def-rcp-finite-kernels

A discrete group $\Gamma$ *has finite kernels* if for every finite set $E\subseteq\Gamma$ and every $\varepsilon>0$ there are a kernel $k$ of positive type on $\Gamma$ and a finite set $F\subseteq\Gamma$ such that, for all $s\in\Gamma$, $k(s,s)=1$, $k(s,g^{-1}s)\geq1-\varepsilon$ for $g\in E$, and $k(s,g^{-1}s)=0$ for $g\notin F$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.HasFiniteKernels`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Foundations/Operator/LocalKernels.lean#L302-L305).
:::

:::{prf:theorem} Finite kernels and exactness
:label: thm-rcp-kernels-exact

Discrete groups with finite kernels are exact.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.regularDiscreteGroupExact_of_hasFiniteKernels`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/KernelExactness.lean#L319-L345).
:::

:::{prf:proof}

Let $k$, $E$, $F$ and $\varepsilon$ be as in {prf:ref}`def-rcp-finite-kernels`, and let $\Gamma$ act on $D$. By {prf:ref}`lem-rcp-schur`, applied to finite sections, multiplication of the matrix entries by $k(s,t)$ is a linear contraction $\theta$ from $D\rtimes_r\Gamma$ to the operators on $\ell^2(\Gamma,H)$. Let $D_g$ be the diagonal operator with entries $k(s,g^{-1}s)$. For $x\in D\rtimes_r\Gamma$,

$$
\theta(x)=\sum_{g\in F}D_gE_g(x)u_g .
$$

Indeed both sides are continuous in $x$ and agree for finite sums. If $x$ is a finite sum with coefficients supported in $E$, then $\|\theta(x)-x\|\leq\varepsilon\sum_g\|E_g(x)\|$. Since the maps $\theta$ are contractions, for every $x\in D\rtimes_r\Gamma$ and $\eta>0$ there is such a $\theta$ with $\|\theta(x)-x\|<\eta$.

Let $0\to I\to D\to Q\to0$ be equivariant and exact, and let $x\in D\rtimes_r\Gamma$ be in the kernel of the map to $Q\rtimes_r\Gamma$. Then $E_g(x)\in I$ for all $g$ by {prf:ref}`thm-rcp-finite-sections`(c). Let $(e_i)$ be an approximate unit of $I$. The translates $\alpha_g(e_i)$ form approximate units too, so $E_g(x)u_ge_i=E_g(x)\alpha_g(e_i)u_g\to E_g(x)u_g$. As $F$ is finite, $\theta(x)e_i\to\theta(x)$. Consequently

$$
\limsup_i\|x-xe_i\|\leq2\|x-\theta(x)\|<2\eta .
$$

Thus $xe_i\to x$. The elements $xe_i$ belong to the closed ideal $I\rtimes_r\Gamma$ of $D\rtimes_r\Gamma$, and so does $x$.
:::

For $g\in\mathrm{GL}_n(\mathbb{R})$ let $|g|$ be the sum of the absolute values of the entries of $g$ and $g^{-1}$. If $|g|\leq r$ and $|h|\leq s$, then $|gh|$ is bounded in terms of $r$, $s$ and $n$. A subset of $\mathrm{GL}_n(\mathbb{R})$ is called bounded if $|\cdot|$ is bounded on it. Let us say that $N\subseteq\mathrm{GL}_n(\mathbb{R})$ *has local kernels* if for all $r$ and $\varepsilon>0$ there are $R$ and a kernel $k$ of positive type on $N$ with $k(p,p)=1$, $k(p,q)\geq1-\varepsilon$ if $|p^{-1}q|\leq r$, and $k(p,q)=0$ if $|p^{-1}q|>R$.

:::{prf:lemma} Extensions by $\mathbb{R}$
:label: lem-rcp-fibration

Let $N$ be a subgroup of $\mathrm{GL}_n(\mathbb{R})$ and $t\colon N\to\mathbb{R}$ a homomorphism that is bounded on bounded sets. Suppose that there is a homomorphism $\sigma\colon\mathbb{R}\to N$ with $t(\sigma(x))=x$ that maps bounded sets to bounded sets. If $\ker t$ has local kernels, then $N$ has local kernels.

Formalised in the PaperFormalizer toolkit, in a more general form, as [`Toolkit.Foundations.Operator.HasLocalKernels.of_fibration`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Foundations/Operator/LocalKernels.lean#L179-L263).
:::

:::{prf:proof}

For $p\in N$ and $i\in\mathbb{Z}$ let $p_i=\sigma(-i)\,p\,\sigma(i-t(p))\in\ker t$. Then

$$
p_i^{-1}q_i=\sigma(t(p)-i)\,p^{-1}q\,\sigma(i-t(q)).
$$

For $L\geq1$ let $W(p)$ be the set of the $L$ consecutive integers $i$ that begin with the integral part of $t(p)$. If $k'$ is a kernel of positive type on $\ker t$ with $k'(p,p)=1$, then

$$
k(p,q)=\frac1L\sum_{i\in W(p)\cap W(q)}k'(p_i,q_i)
$$

is a kernel of positive type on $N$ with $k(p,p)=1$. Let $r$ and $\varepsilon$ be given. If $|p^{-1}q|\leq r$, then $|t(p)-t(q)|\leq c$ for a constant $c$, and $W(p)\cap W(q)$ has at least $L-c-1$ elements. Choose $L$ with $(c+1)/L\leq\varepsilon/2$. The elements $p_i^{-1}q_i$ with $|p^{-1}q|\leq r$ and $i\in W(p)\cap W(q)$ form a bounded set, and $k'$ can be chosen to be at least $1-\varepsilon/2$ at the corresponding pairs. Then $k(p,q)\geq1-\varepsilon$ if $|p^{-1}q|\leq r$. If $k(p,q)\neq0$, then $k'(p_i,q_i)\neq0$ for some $i\in W(p)\cap W(q)$, so $p_i^{-1}q_i$ is in a bounded set, and so is $p^{-1}q=\sigma(i-t(p))\,p_i^{-1}q_i\,\sigma(t(q)-i)$.
:::

:::{prf:theorem} Discrete linear groups
:label: thm-rcp-linear-groups

Let $\Gamma$ be a subgroup of $\mathrm{GL}_n(\mathbb{R})$ with only finitely many elements in each bounded set. Then $\Gamma$ has finite kernels. In particular the groups $\mathrm{SL}_n(\mathbb{Z})$ are exact, and their reduced group C*-algebras are exact.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.hasLocalKernels_generalLinearGroup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Foundations/Operator/LinearGroupKernels.lean#L392-L410); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.HasLocalKernels.hasFiniteKernels`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Foundations/Operator/LocalKernels.lean#L325-L342); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.hasFiniteKernels_specialLinearGroup_int`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Foundations/Operator/LinearGroupKernels.lean#L413-L431); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.specialLinearGroup_int_regularExact`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/LinearGroupExactness.lean#L92-L95); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.guentnerHigsonWeinberger2005_theorem_6_specialLinearGroup_int`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/LinearGroupExactness.lean#L101-L104).
:::

:::{prf:proof}

Let $P$ be the group of upper triangular matrices with positive diagonal entries. The maps $p\mapsto\log p_{ii}$ are homomorphisms to $\mathbb{R}$, and the diagonal matrices give sections as in {prf:ref}`lem-rcp-fibration`, each of which is in the kernels of the other homomorphisms. The intersection of the kernels is the group $U_1$ of unipotent matrices in $P$. For $d\geq1$ let $U_d$ be the group of all $u\in U_1$ whose entries on the first $d-1$ diagonals above the main diagonal are zero. The maps $u\mapsto u_{i,i+d}$ are homomorphisms on $U_d$, with sections $x\mapsto1+xe_{i,i+d}$, and the intersection of their kernels is $U_{d+1}$. Since $U_n$ is trivial, finitely many applications of {prf:ref}`lem-rcp-fibration` show that $P$ has local kernels.

By the Gram–Schmidt process every $g\in\mathrm{GL}_n(\mathbb{R})$ can be written as $g=p(g)o(g)$ with $p(g)\in P$ and $o(g)$ orthogonal. The orthogonal group is bounded and $p(g)^{-1}p(h)=o(g)\,g^{-1}h\,o(h)^{-1}$, so $p(g)^{-1}p(h)$ stays bounded if and only if $g^{-1}h$ does. Therefore the kernels $(g,h)\mapsto k(p(g),p(h))$, with $k$ as above for $P$, show that $\mathrm{GL}_n(\mathbb{R})$ has local kernels. If $k$ is one of them, then $(s,t)\mapsto k(s^{-1},t^{-1})$ is a kernel on $\Gamma$ whose behaviour at $(s,g^{-1}s)$ is governed by $|s\cdot s^{-1}g|=|g|$. Since $\{g\in\Gamma:|g|\leq R\}$ is finite, $\Gamma$ has finite kernels. {prf:ref}`thm-rcp-kernels-exact` and {prf:ref}`thm-rcp-kirchberg-wassermann` give the rest.
:::

(sec-rcp-nuclear)=
## Amenability and nuclearity

A discrete group $\Gamma$ is *amenable* if there is a left invariant mean on $\ell^\infty(\Gamma)$, that is, a positive linear functional $m$ with $m(1)=1$ and $m(f(g^{-1}\,\cdot))=m(f)$ for $g\in\Gamma$. We say that $\ell^2(\Gamma)$ has *almost invariant vectors* if for every finite set $S\subseteq\Gamma$ and $\varepsilon>0$ there is a unit vector $\xi$ with $\|\lambda_g\xi-\xi\|<\varepsilon$ for $g\in S$.

:::{prf:theorem} Day {cite}`Day1957`; amenable groups with property (T) (Theorem 1.1.6 of {cite}`BekkaHarpeValette2008`)
:label: thm-rcp-day

Let $\Gamma$ be a discrete group.

- (a) $\Gamma$ is amenable if and only if $\ell^2(\Gamma)$ has almost invariant vectors.

- (b) If $\Gamma$ is amenable and has property (T), then $\Gamma$ is finite.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.exists_almost_invariant_unit_vector`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Foundations/Operator/AmenablePropertyT.lean#L169-L207); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.exists_invariant_mean`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Foundations/Operator/InvariantMean.lean#L109-L160); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.bhv2008_theorem_1_1_6_amenable_propertyT_finite`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/PublishedDiscreteAmenability.lean#L32-L39).
:::

:::{prf:proof}

(a) Let $m$ be a left invariant mean, $S$ finite and $\varepsilon>0$. We claim that there is a finitely supported probability $p$ on $\Gamma$ with $\|\lambda_gp-p\|_1<\varepsilon$ for all $g\in S$, where $(\lambda_gp)(x)=p(g^{-1}x)$. If not, then $0$ is not in the closure of the convex set of the vectors $(\lambda_gp-p)_{g\in S}$ in the sum of copies of $\ell^1(\Gamma)$. By the Hahn–Banach theorem there are $c>0$ and real functions $\varphi_g\in\ell^\infty(\Gamma)$ with $\sum_{g\in S}\langle\varphi_g,\lambda_gp-p\rangle\geq c$ for all $p$. For the point masses this says that

$$
\sum_{g\in S}\bigl(\varphi_g(gx)-\varphi_g(x)\bigr)\geq c\qquad(x\in\Gamma).
$$

The mean of the left-hand side is $0$, a contradiction. Given such a $p$, let $\xi=p^{1/2}$. Since $|\sqrt a-\sqrt b|^2\leq|a-b|$ for $a,b\geq0$, we get $\|\lambda_g\xi-\xi\|^2\leq\|\lambda_gp-p\|_1<\varepsilon$.

Conversely, let $(\xi_i)$ be a net of unit vectors with $\|\lambda_g\xi_i-\xi_i\|\to0$ for all $g$. Every weak* limit point $m$ of the functionals $f\mapsto\sum_tf(t)|\xi_i(t)|^2$ is a mean, and it is left invariant because $\||\lambda_g\xi_i|^2-|\xi_i|^2\|_1\leq2\|\lambda_g\xi_i-\xi_i\|$.

(b) By (a) and property (T) there is a nonzero invariant vector in $\ell^2(\Gamma)$. It is a constant function, so $\Gamma$ is finite.
:::

:::{prf:lemma} Contractions absorbed by the regular representation
:label: lem-rcp-absorption

Let $S\subseteq\Gamma$ be finite.

- (a) If $v_s$, for $s\in S$, are contractions on a Hilbert space $K$, then $\bigl\|\sum_{s\in S}\lambda_s\otimes v_s\bigr\|\leq\bigl\|\sum_{s\in S}\lambda_s\bigr\|$.

- (b) If $1\in S$ and $\bigl\|\sum_{s\in S}\lambda_s\bigr\|=|S|$, then for every $\varepsilon>0$ there is a unit vector $\xi\in\ell^2(\Gamma)$ with $\|\lambda_s\xi-\xi\|<\varepsilon$ for $s\in S$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.spatialSeminorm_sum_regular_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Foundations/Operator/RegularAbsorption.lean#L96-L139); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.exists_almost_invariant_of_card_le_norm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Foundations/Operator/RegularAbsorption.lean#L144-L196).
:::

:::{prf:proof}

(a) Let $F\in\ell^2(\Gamma,K)$, $T=\sum_s\lambda_s\otimes v_s$ and $f(t)=\|F(t)\|$. Then $\|(TF)(t)\|=\bigl\|\sum_sv_sF(s^{-1}t)\bigr\|\leq\sum_sf(s^{-1}t)$, so $\|TF\|\leq\bigl\|\sum_s\lambda_sf\bigr\|$, and $\|f\|=\|F\|$.

(b) Choose unit vectors $\xi$ for which $\bigl\|\sum_s\lambda_s\xi\bigr\|^2$ is close to $|S|^2$. Its expansion $\sum_{s,t}\operatorname{Re}\langle\lambda_s\xi,\lambda_t\xi\rangle$ has $|S|^2$ terms that are at most $1$, so every term is close to $1$. For $t=1$ this shows that $\|\lambda_s\xi-\xi\|^2=2-2\operatorname{Re}\langle\lambda_s\xi,\xi\rangle$ is small.
:::

:::{prf:theorem} Invariant states on nuclear algebras, after Lance, {cite}`Lance1973`
:label: thm-rcp-invariant-states

Let $B$ be a unital nuclear C*-algebra, $\iota\colon C^*_r(\Gamma)\to B$ a unital $*$-homomorphism and $\varphi$ a state of $B$ with $\varphi(\iota(\lambda_g)b\,\iota(\lambda_g)^*)=\varphi(b)$ for $g\in\Gamma$ and $b\in B$. Then $\Gamma$ is amenable.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.exists_almost_invariant_of_nuclear`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Staging/CStarTensorNorms/NonNuclear.lean#L122-L217); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.exists_invariant_mean`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Foundations/Operator/InvariantMean.lean#L109-L160).
:::

:::{prf:proof}

Let $u_g=\iota(\lambda_g)$ and let $\pi$ be the representation of $B$ on $K$ with cyclic unit vector $\Omega$ that belongs to $\varphi$. Because of

$$
\|\pi(bu_g^*)\Omega\|^2=\varphi(u_gb^*bu_g^*)=\varphi(b^*b)=\|\pi(b)\Omega\|^2
$$

there are unitaries $v_g$ on $K$ with $v_g\pi(b)\Omega=\pi(bu_g^*)\Omega$. They commute with $\pi(B)$, and $\pi(u_g)v_g\Omega=\Omega$. Let $D\subseteq\pi(B)'$ be the C*-algebra generated by the $v_g$. The formula $M(b\otimes d)=\pi(b)d$ defines a $*$-homomorphism $M\colon B\odot D\to B(K)$, and $\max\{\|z\|_{\min},\|M(z)\|\}$ is a C*-norm on $B\odot D$. As $B$ is nuclear, $\|M(z)\|\leq\|z\|_{\min}$. For finite $S\subseteq\Gamma$ we conclude that

$$
|S|=\Bigl\|\sum_{s\in S}\pi(u_s)v_s\Omega\Bigr\|\leq\Bigl\|\sum_{s\in S}u_s\otimes v_s\Bigr\|_{\min}\leq\Bigl\|\sum_{s\in S}\lambda_s\otimes v_s\Bigr\|_{\min}\leq\Bigl\|\sum_{s\in S}\lambda_s\Bigr\|
$$

by {prf:ref}`thm-tnn-functorial` and {prf:ref}`lem-rcp-absorption`(a). So $\ell^2(\Gamma)$ has almost invariant vectors by {prf:ref}`lem-rcp-absorption`(b), and $\Gamma$ is amenable by {prf:ref}`thm-rcp-day`(a).
:::

:::{prf:theorem} Averaging over an invariant measure, Exercise 4.1.4 of {cite}`BrownOzawa2008`
:label: thm-rcp-averaging

Let $\Gamma$ act by homeomorphisms on a compact Hausdorff space $X$ and preserve a Borel probability measure $\mu$ on $X$. There is a completely positive contraction $r\colon C(X)\rtimes_r\Gamma\to C^*_r(\Gamma)$ with $r\bigl(\sum_gf_gu_g\bigr)=\sum_g\bigl(\int f_g\,d\mu\bigr)\lambda_g$. It is the identity on $C^*_r(\Gamma)\subseteq C(X)\rtimes_r\Gamma$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.brownOzawa2008_exercise_4_1_4_invariantProbabilityExpectation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/PublishedHaarRetraction.lean#L37-L48).
:::

:::{prf:proof}

Let $C(X)$ act on $L^2(X,\mu)$ by multiplication. This representation need not be faithful, but by {prf:ref}`thm-rcp-finite-sections`(a) and the contractivity of $*$-homomorphisms of matrix algebras the formulas of {prf:ref}`def-rcp-reduced-crossed-product` give a representation $\pi$ of $C(X)\rtimes_r\Gamma$ on $\ell^2(\Gamma,L^2(X,\mu))$. Let $V\colon\ell^2(\Gamma)\to\ell^2(\Gamma,L^2(X,\mu))$ be the isometry $V\delta_t=\delta_t\otimes1$. As $\mu$ is invariant, $V^*\pi(fu_g)V\delta_t=\bigl(\int\alpha_{gt}^{-1}(f)\,d\mu\bigr)\delta_{gt}=\bigl(\int f\,d\mu\bigr)\lambda_g\delta_t$. So $r(x)=V^*\pi(x)V$ has the required properties.
:::

:::{prf:theorem} Nuclearity implies amenability, Theorem 4.2 of {cite}`Lance1973`
:label: thm-rcp-lance

Let $\Gamma$ be a discrete group.

- (a) If $C^*_r(\Gamma)$ is nuclear, then $\Gamma$ is amenable.

- (b) Let $\Gamma$ act by homeomorphisms on a compact Hausdorff space $X$ and preserve a Borel probability measure. If $C(X)\rtimes_r\Gamma$ is nuclear, then $\Gamma$ is amenable.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.lance1973_theorem_4_2_amenable_of_reduced_nuclear`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/PublishedReducedGroupNuclearity.lean#L170-L179); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.not_hasUniqueCStarTensorNorm_of_expectation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/PublishedReducedGroupNuclearity.lean#L262-L274); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.brownOzawa2008_exercise_4_1_4_invariantProbabilityExpectation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/PublishedHaarRetraction.lean#L37-L48).
:::

:::{prf:proof}

(a) The vector state $\tau(x)=\langle x\delta_1,\delta_1\rangle$ of $C^*_r(\Gamma)$ satisfies $\tau(\lambda_gx\lambda_g^*)=\tau(x)$, because this holds for $x=\lambda_h$. Apply {prf:ref}`thm-rcp-invariant-states` to $B=C^*_r(\Gamma)$ and the identity map.

(b) Let $r$ be the map of {prf:ref}`thm-rcp-averaging` and $\iota$ the inclusion of $C^*_r(\Gamma)$ in $B=C(X)\rtimes_r\Gamma$. As $\mu$ is invariant, $r(u_gxu_g^*)=\lambda_gr(x)\lambda_g^*$, which one checks for $x=fu_h$. So the state $\tau\circ r$ of $B$ is invariant under conjugation by the $u_g$.
:::

Conversely, reduced crossed products of nuclear C*-algebras by amenable groups are nuclear. We do not need this fact.

(sec-rcp-simple)=
## Simplicity

:::{prf:theorem} Archbold–Spielberg, Corollary to Theorem 1 of {cite}`ArchboldSpielberg1994`
:label: thm-rcp-simplicity

Let a countable group $\Gamma$ act by homeomorphisms on a nonempty compact Hausdorff space $X$. If the action is free and all orbits are dense, then $C(X)\rtimes_r\Gamma$ has no closed two-sided ideals except $0$ and itself.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.archboldSpielberg1994_corollary_theorem_1_simple_reducedPointCrossedProduct`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/ReducedPointCrossedSimplicity.lean#L289-L304).
:::

:::{prf:proof}

Let $I$ be a proper closed ideal of $B=C(X)\rtimes_r\Gamma$. The closed ideal $I\cap C(X)$ of $C(X)$ is invariant under $\Gamma$, so the set of common zeros of its elements is closed and invariant. It is not empty, because $1\notin I$, so it is $X$ and $I\cap C(X)=0$. Hence $C(X)\to B/I$ is injective, thus isometric, and $\|f\|\leq\|f-y\|$ for $f\in C(X)$ and $y\in I$.

Let $a\in I$, $x\in X$ and $\varepsilon>0$, and choose a finite sum $b=\sum_gf_gu_g$ with $\|a-b\|<\varepsilon$. Since $gx\neq x$ for $g\neq1$, there is a neighbourhood $V$ of $x$ with $gV\cap V=\emptyset$ for all $g\neq1$ with $f_g\neq0$. Let $h\in C(X)$ have support in $V$, $0\leq h\leq1$ and $h(x)=1$. For $g\neq1$ we have $hf_gu_gh=hf_g\alpha_g(h)u_g=0$ if $f_g\neq0$. So $hbh=h^2f_1=h^2E_1(b)$ and

$$
\|h^2E_1(a)-hah\|\leq\|h^2E_1(a-b)\|+\|h(b-a)h\|\leq2\varepsilon .
$$

As $hah\in I$, it follows that $|E_1(a)(x)|\leq\|h^2E_1(a)\|\leq2\varepsilon$. Thus $E_1(a)=0$ for every $a\in I$. In particular $E_1(a^*a)=0$ for $a\in I$. Then all diagonal entries $\alpha_s^{-1}(E_1(a^*a))$ of the matrix of $a^*a$ vanish, so $\|a(\delta_s\otimes\xi)\|^2=0$ for all $s$ and $\xi$, and $a=0$.
:::

These theorems are used in [](#sec-dsp-dixmier-problem-spectra) for the action of $\mathrm{SL}_3(\mathbb{Z})$ on its dyadic completion. The action is free with dense orbits, it preserves the Haar measure, and the group is infinite and has property (T). So the reduced crossed product is simple, exact and not nuclear.

% formalisation-note
Every theorem and lemma of this entry is proved in Lean in the PaperFormalizer toolkit ([commit `909e982`](https://github.com/eulogica/PaperFormalizerToolkit/tree/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate), Lean 4.33.0 with Mathlib), in the files `FiniteSections`, `LocalKernels`, `LinearGroupKernels`, `SchurMultiplier`, `RegularAbsorption`, `InvariantMean` and `AmenablePropertyT` of `Toolkit/Foundations/Operator`, in `Toolkit/Staging/CStarTensorNorms/NonNuclear` and in the folder `Papers/DixmierSpectra260926319v2/Certificate`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In Lean inner products are linear in the second variable. Exactness of a C*-algebra or a group refers there to the exact sequences of a universe, and {prf:ref}`thm-rcp-linear-groups` is stated for groups with a homomorphism to $\mathrm{GL}_n(\mathbb{R})$ that has only finitely many values of bounded size, counted with multiplicity. The proofs replace axioms of an earlier version of the formalisation of {cite}`LupiniDixmierSpectra2026`, where the results are quoted in {prf:ref}`thm-dsp-exactness-inputs`, {prf:ref}`thm-dsp-nonnuclearity-inputs` and {prf:ref}`thm-dsp-archbold-spielberg`.
