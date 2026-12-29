---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-igf-integrated-forms)=
# Integrated forms and the full group C*-algebra

Can the unitary representations of a locally compact group be studied as representations of a single C*-algebra? For a finite group $G$ the answer is elementary: a unitary representation $\pi$ extends linearly to the group algebra by $\sum_gc_gg\mapsto\sum_gc_g\pi(g)$, and $\pi$ is recovered from the extension by evaluation at the group elements. For a general locally compact group the sum becomes an integral against Haar measure, the group elements no longer belong to the algebra $L^1(G)$, and a representation of the algebra has to be disintegrated in order to recover the group.

This entry proves that the correspondence holds for every locally compact group: nondegenerate representations of the full group C*-algebra $C^*(G)$ are the same as unitary representations of $G$, with the same intertwining operators and the same invariant subspaces (II.10.2 of {cite}`Blackadar2006`). The organising idea is that convolution on $L^1(G)$ is itself an integrated form, that of left translation. No countability assumption is made on $G$, so that Fubini's theorem is used only for continuous functions with compact support.

Throughout, $G$ is a locally compact Hausdorff group with a fixed left Haar measure, written $dx$, which is a regular Borel measure, and $L^1(G)$ is the space of integrable complex functions modulo null functions, with norm $\|f\|_1=\int_G|f(x)|\,dx$. We write $C_c(G)$ for the space of continuous functions with compact support; it is dense in $L^1(G)$. Inner products are linear in the first variable.

This entry contains:

- [](#sec-igf-representations): integrated forms, convolution, and the pointwise formula for convolution ({prf:ref}`thm-igf-convolution-formula`);

- [](#sec-igf-involution): the behaviour of Haar measure under inversion and the involution of $L^1(G)$ ({prf:ref}`thm-igf-involution`);

- [](#sec-igf-disintegration): approximate units and the disintegration of representations of $L^1(G)$ ({prf:ref}`thm-igf-disintegration`);

- [](#sec-igf-c-star): the universal property of $C^*(G)$ ({prf:ref}`thm-igf-universal-property`) and the correspondence of representations ({prf:ref}`thm-igf-representations`).

(sec-igf-representations)=
## Integrated forms and convolution

Integrated forms make sense for representations by contractions of a Banach space, and left translation on $L^1(G)$ is one of these. Treating both at once gives the algebra structure of $L^1(G)$ and its representations by a single computation.

:::{prf:definition} Representations by contractions
:label: def-igf-contractive-representation

A *representation of $G$ by contractions* on a complex Banach space $E$ is a homomorphism $\rho$ from $G$ to the invertible bounded operators on $E$ such that $\|\rho(x)\xi\|\leq\|\xi\|$ for $x\in G$ and $\xi\in E$ and the orbit map $x\mapsto\rho(x)\xi$ is continuous for every $\xi\in E$. A unitary representation of $G$ is a representation by contractions on a Hilbert space.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.IsContractiveRepresentation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarConvolution.lean#L47-L51).
:::

:::{prf:proposition} Integrated forms
:label: prop-igf-integrated-form

Let $\rho$ be a representation of $G$ by contractions on a Banach space $E$. For $f\in L^1(G)$ the formula

$$
\rho(f)\xi=\int_Gf(y)\rho(y)\xi\,dy\qquad(\xi\in E)
$$

defines a bounded operator $\rho(f)$ on $E$, and $f\mapsto\rho(f)$ is linear with $\|\rho(f)\|\leq\|f\|_1$. The map $\rho\colon L^1(G)\to B(E)$ is the *integrated form* of $\rho$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.IsContractiveRepresentation.integratedForm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarConvolution.lean#L69-L103); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.IsContractiveRepresentation.integratedForm_apply`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarConvolution.lean#L105-L108); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.IsContractiveRepresentation.norm_integratedForm_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarConvolution.lean#L110-L114).
:::

:::{prf:proof}

The function $y\mapsto\rho(y)\xi$ is continuous and bounded by $\|\xi\|$. An integrable function vanishes, up to a null set, outside a $\sigma$-compact set, on which a continuous function has separable range, so $y\mapsto f(y)\rho(y)\xi$ is strongly measurable; its norm is at most $|f(y)|\,\|\xi\|$, so it is integrable and $\|\rho(f)\xi\|\leq\|f\|_1\|\xi\|$. Linearity in $f$ and in $\xi$ is linearity of the integral.
:::

:::{prf:proposition} Left translation
:label: prop-igf-left-translation

For $y\in G$ and $f\in L^1(G)$ let $(L_yf)(x)=f(y^{-1}x)$. Then $L$ is a representation of $G$ by isometries of $L^1(G)$, in particular by contractions, and for every representation $\rho$ of $G$ by contractions,

$$
\rho(L_yg)=\rho(y)\rho(g)\qquad(y\in G,\ g\in L^1(G)).
$$

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.leftTranslation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarConvolution.lean#L124-L127); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.isContractiveRepresentation_leftTranslation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarConvolution.lean#L136-L160); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.IsContractiveRepresentation.integratedForm_leftTranslation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarConvolution.lean#L170-L181).
:::

:::{prf:proof}

Left invariance of the measure shows that $L_y$ is a well-defined isometry, and $L_{yz}=L_yL_z$ is clear. If $g\in C_c(G)$, then $g$ is uniformly continuous and, for $y$ in a compact neighbourhood of a point $y_0$, the functions $L_yg$ vanish outside a fixed compact set, so $y\mapsto L_yg$ is continuous for the norm of $L^1(G)$. Since $C_c(G)$ is dense and every $L_y$ is isometric, all orbit maps are uniform limits of continuous maps, hence continuous. Finally, by left invariance,

$$
\rho(L_yg)\xi=\int_Gg(y^{-1}x)\rho(x)\xi\,dx=\int_Gg(x)\rho(yx)\xi\,dx=\rho(y)\rho(g)\xi.
$$
:::

:::{prf:definition} Convolution
:label: def-igf-convolution

The *convolution* of $f,g\in L^1(G)$ is the element

$$
f*g=L(f)g=\int_Gf(y)\,L_yg\,dy
$$

of $L^1(G)$, the integral being that of a function with values in the Banach space $L^1(G)$. In other words, convolution is the integrated form of left translation.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.convolution`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarConvolution.lean#L187-L188); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.convolution_apply`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarConvolution.lean#L191-L192).
:::

:::{prf:theorem} The convolution algebra
:label: thm-igf-convolution-algebra

Convolution is bilinear and associative and satisfies $\|f*g\|_1\leq\|f\|_1\|g\|_1$, so $L^1(G)$ is a Banach algebra. The integrated form of every representation $\rho$ of $G$ by contractions is multiplicative: $\rho(f*g)=\rho(f)\rho(g)$ for $f,g\in L^1(G)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.norm_convolution_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarConvolution.lean#L195-L197); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.IsContractiveRepresentation.integratedForm_convolution`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarConvolution.lean#L201-L216); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.convolution_assoc`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarConvolution.lean#L219-L222).
:::

:::{prf:proof}

Bilinearity and the norm inequality are {prf:ref}`prop-igf-integrated-form` for $\rho=L$. Fix $\xi\in E$. The map $h\mapsto\rho(h)\xi$ from $L^1(G)$ to $E$ is linear and bounded, so it can be taken inside the integral that defines $f*g$, and {prf:ref}`prop-igf-left-translation` gives

$$
\rho(f*g)\xi=\int_Gf(y)\rho(L_yg)\xi\,dy=\int_Gf(y)\rho(y)\rho(g)\xi\,dy=\rho(f)\rho(g)\xi.
$$

For $\rho=L$ this reads $(f*g)*h=f*(g*h)$.
:::

:::{prf:lemma} Continuous functions with compact support
:label: lem-igf-convolution-compact-support

Let $\varphi,\psi\in C_c(G)$. Then $\varphi*\psi$ is represented by the function $x\mapsto\int_G\varphi(y)\psi(y^{-1}x)\,dy$, which belongs to $C_c(G)$, and

$$
\int_G\int_G|\varphi(y)\psi(y^{-1}x)|\,dy\,dx=\|\varphi\|_1\|\psi\|_1.
$$

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.convolution_ae_of_compactSupport`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarConvolutionFormula.lean#L139-L183); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.lintegral_convolution_of_compactSupport`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarConvolutionFormula.lean#L187-L222).
:::

:::{prf:proof}

Let $K$ and $M$ be the supports of $\varphi$ and $\psi$. The function $(y,x)\mapsto\varphi(y)\psi(y^{-1}x)$ is continuous and vanishes outside the compact set $K\times KM$. Hence $\theta(x)=\int_G\varphi(y)\psi(y^{-1}x)\,dy$ is a continuous function vanishing outside $KM$, and Fubini's theorem applies to this function and to its products with continuous functions of $x$. It gives the displayed formula, since $\int_G|\psi(y^{-1}x)|\,dx=\|\psi\|_1$ for every $y$. For $\chi\in C_c(G)$ the functional $h\mapsto\int_G\chi h$ is bounded on $L^1(G)$, so

$$
\int_G\chi\cdot(\varphi*\psi)=\int_G\varphi(y)\int_G\chi(x)\psi(y^{-1}x)\,dx\,dy=\int_G\chi(x)\theta(x)\,dx.
$$

An integrable function $h$ with $\int_G\chi h=0$ for all $\chi\in C_c(G)$ is null: for a Borel set $S$ of finite measure there are $\chi_n\in C_c(G)$ with $|\chi_n|\leq1$ converging almost everywhere to the characteristic function of $S$, so $\int_Sh=0$ by dominated convergence. Applied to $h=\varphi*\psi-\theta$ this proves the first claim.
:::

The pointwise formula for general integrable functions needs one property of Haar measure under inversion, proved in {prf:ref}`lem-igf-inversion` below.

:::{prf:theorem} Pointwise formula for convolution
:label: thm-igf-convolution-formula

Let $f$ and $g$ be integrable functions on $G$. For almost every $x\in G$ the function $y\mapsto f(y)g(y^{-1}x)$ is integrable, and

$$
(f*g)(x)=\int_Gf(y)g(y^{-1}x)\,dy
$$

for almost every $x\in G$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.ae_integrable_convolution`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarConvolutionFormula.lean#L275-L284); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.convolution_ae`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarConvolutionFormula.lean#L399-L411).
:::

:::{prf:proof}

Choose $\varphi_n,\psi_n\in C_c(G)$ with $\|f-\varphi_n\|_1\leq2^{-n}$ and $\|g-\psi_n\|_1\leq2^{-n}$; then $\varphi_n\to f$ and $\psi_n\to g$ almost everywhere, because the norms of the differences are summable. Put $F_n(y,x)=\varphi_n(y)\psi_n(y^{-1}x)$. Writing

$$
F_{n+1}-F_n=(\varphi_{n+1}-\varphi_n)(y)\,\psi_{n+1}(y^{-1}x)+\varphi_n(y)\,(\psi_{n+1}-\psi_n)(y^{-1}x)
$$

and applying {prf:ref}`lem-igf-convolution-compact-support` to each term, we obtain

$$
\sum_n\int_G\int_G|F_{n+1}(y,x)-F_n(y,x)|\,dy\,dx<\infty .
$$

Hence for all $x$ outside a null set $\sum_n\int_G|F_{n+1}(y,x)-F_n(y,x)|\,dy<\infty$, and for such $x$ the functions $F_n(\cdot,x)$ converge in $L^1(G)$ and almost everywhere. The limit is $y\mapsto f(y)g(y^{-1}x)$: indeed $\varphi_n(y)\to f(y)$ for almost every $y$, and $\psi_n(y^{-1}x)\to g(y^{-1}x)$ for almost every $y$ because the map $y\mapsto y^{-1}x$ pulls null sets back to null sets, by left invariance and {prf:ref}`lem-igf-inversion`(c). So this function is integrable for almost every $x$, and $(\varphi_n*\psi_n)(x)=\int_GF_n(y,x)\,dy\to\int_Gf(y)g(y^{-1}x)\,dy$ for almost every $x$. On the other hand $\varphi_n*\psi_n\to f*g$ in $L^1(G)$ by {prf:ref}`thm-igf-convolution-algebra`, and a subsequence converges almost everywhere to $f*g$.
:::

(sec-igf-involution)=
## Inversion and the involution

A left Haar measure need not be invariant under right translation or inversion. The defect is a continuous homomorphism from $G$ to the positive reals.

:::{prf:definition} Modular character
:label: def-igf-modular-character

The *modular character* of $G$ is the homomorphism $m\colon G\to(0,\infty)$ with

$$
\int_G\varphi(xg)\,dx=m(g)\int_G\varphi(x)\,dx\qquad(g\in G,\ \varphi\in C_c(G)).
$$

It exists because, for fixed $g$, the left-hand side is the integral of $\varphi$ for a left Haar measure. In the usual notation, $m(g)=\Delta(g)^{-1}$ for the modular function $\Delta$ of $G$.

Related declaration in the PaperFormalizer toolkit: [`Papers.PedersenFellMooreRanks.HaarInversion.integral_mul_right_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarInversion.lean#L31-L38).
:::

:::{prf:lemma} Haar measure under inversion
:label: lem-igf-inversion

- (a) The modular character $m$ is continuous.

- (b) $\int_Gm(x)f(x^{-1})\,dx=\int_Gf(x)\,dx$ for every $f\in C_c(G)$.

- (c) If $N\subseteq G$ is a null set, then so is $N^{-1}$.

- (d) For every integrable $f$ the function $x\mapsto m(x)f(x^{-1})$ is integrable, with the same integral as $f$, and $\int_Gm(x)|f(x^{-1})|\,dx=\|f\|_1$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarInversion.continuous_modularCharacter`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarInversion.lean#L40-L63); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarInversion.integral_modularCharacter_mul_inv`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarInversion.lean#L66-L116); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarInversion.quasiMeasurePreserving_inv`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarInversion.lean#L174-L198); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarInversion.integrable_modularCharacter_smul_inv`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarInversion.lean#L332-L334); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarInversion.lintegral_enorm_modularCharacter_smul_inv`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarInversion.lean#L338-L343); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarInversion.integral_modularCharacter_mul_inv_complex`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarInversion.lean#L368-L379).
:::

:::{prf:proof}

Fix $\psi\in C_c(G)$ with $\psi\geq0$ and $\int_G\psi=1$.

(a) We have $m(g)=\int_G\psi(xg)\,dx$. For $g$ in a compact neighbourhood $T$ of a point, the integrand vanishes for $x$ outside the compact set $\operatorname{supp}(\psi)T^{-1}$, so the integral depends continuously on $g$.

(b) Compute the integral of the continuous compactly supported function $(x,y)\mapsto f(x^{-1})\psi(yx)$ in two ways. Integrating first in $y$ gives $\int_Gf(x^{-1})m(x)\,dx$. Integrating first in $x$ and replacing $x$ by $y^{-1}x$ gives $\int_G\int_Gf(x^{-1}y)\psi(x)\,dx\,dy$, and integrating this first in $y$ gives $\int_Gf\cdot\int_G\psi=\int_Gf$.

(c) Let $W\subseteq G$ be open with $m\leq c$ on $W$, and let $K\subseteq W^{-1}$ be compact. Choose $\varphi\in C_c(G)$ with $0\leq\varphi\leq1$, $\varphi=1$ on $K^{-1}$ and $\varphi=0$ outside $W$. By (b) applied to $f=m\varphi$, for which $m(x)f(x^{-1})=\varphi(x^{-1})$, the measure of $K$ is at most $\int_G\varphi(x^{-1})\,dx=\int_Gm\varphi$, which is at most $c$ times the measure of $W$. By inner regularity, the measure of $W^{-1}$ is at most $c$ times that of $W$. Now let $N$ be null, and let $O_k=\{m<k\}$, an open set. By outer regularity $N\cap O_k$ is contained in open sets $V$ of arbitrarily small measure, and $(N\cap O_k)^{-1}\subseteq(V\cap O_k)^{-1}$ has measure at most $k$ times that of $V$. Hence $(N\cap O_k)^{-1}$ is null for every $k$, and $N^{-1}$ is the union of these sets.

(d) For $\varphi\in C_c(G)$, part (b) applied to $\varphi$ and to $|\varphi|$ gives the claims. For general $f$ choose $\varphi_n\in C_c(G)$ with $\|f-\varphi_n\|_1\leq2^{-n}$. The functions $m(x)\varphi_n(x^{-1})$ form a Cauchy sequence in $L^1(G)$ with summable differences, and by (c) they converge almost everywhere to $m(x)f(x^{-1})$. Hence they converge to it in $L^1(G)$, and the identities pass to the limit.
:::

:::{prf:theorem} The involution of the convolution algebra
:label: thm-igf-involution

For $f\in L^1(G)$ put $f^*(x)=m(x)\overline{f(x^{-1})}$. Then $f\mapsto f^*$ is a conjugate-linear isometric involution of $L^1(G)$ with $(f*g)^*=g^**f^*$, so $L^1(G)$ is a Banach $*$-algebra. If $\pi$ is a unitary representation of $G$, its integrated form satisfies $\pi(f^*)=\pi(f)^*$ for every $f\in L^1(G)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.involution`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarInvolution.lean#L42-L43); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.involution_ae`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarInvolution.lean#L47-L52); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.involution_involution`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarInvolution.lean#L55-L60); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.norm_involution`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarInvolution.lean#L63-L75); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.involution_add`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarInvolution.lean#L78-L83); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.involution_smul`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarInvolution.lean#L86-L92); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.involution_convolution`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarInvolution.lean#L95-L114); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.IsContractiveRepresentation.integratedForm_involution`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarInvolution.lean#L118-L144); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.blackadar_haarL1_group_algebra_exists`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/FullGroupCStarTypes.lean#L202-L222).
:::

:::{prf:proof}

By {prf:ref}`lem-igf-inversion`(c) and (d) the function $f^*$ is well defined up to null sets and $\|f^*\|_1=\|f\|_1$; and $f^{**}=f$ since $m(x)m(x^{-1})=1$. By {prf:ref}`thm-igf-convolution-formula`, for almost every $x$

$$
(g^**f^*)(x)=\int_Gm(y)\overline{g(y^{-1})}\,m(y^{-1}x)\overline{f(x^{-1}y)}\,dy
=m(x)\int_G\overline{g(y^{-1}x^{-1})f(y)}\,dy=(f*g)^*(x),
$$

where the second equality replaces $y$ by $xy$. For a unitary representation $\pi$ and vectors $\xi,\eta$, apply {prf:ref}`lem-igf-inversion`(d) to the integrable function $x\mapsto\overline{f(x)}\langle\pi(x^{-1})\xi,\eta\rangle$:

$$
\langle\pi(f^*)\xi,\eta\rangle=\int_Gm(x)\overline{f(x^{-1})}\langle\pi(x)\xi,\eta\rangle\,dx=\int_G\overline{f(x)}\langle\xi,\pi(x)\eta\rangle\,dx=\langle\xi,\pi(f)\eta\rangle.
$$
:::

(sec-igf-disintegration)=
## Disintegration

Although $L^1(G)$ contains the group elements only when $G$ is discrete, it contains functions concentrated near them. These functions approximate the unit of $G$ in every representation, and their translates approximate the other elements.

:::{prf:lemma} Approximate units
:label: lem-igf-approximate-unit

For every neighbourhood $U$ of the unit of $G$ choose $e_U\in C_c(G)$ with $e_U\geq0$, $\int_Ge_U=1$ and $e_U=0$ outside $U$, and order the neighbourhoods by reverse inclusion. For every representation $\rho$ of $G$ by contractions on $E$ and every $\xi\in E$, $\rho(e_U)\xi\to\xi$. In particular $\rho$ is *nondegenerate*, that is, the vectors $\rho(f)\xi$ with $f\in L^1(G)$ and $\xi\in E$ span a dense subspace of $E$; and $e_U*f\to f$ for every $f\in L^1(G)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.approximateUnit`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarDisintegration.lean#L50-L56); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.IsContractiveRepresentation.tendsto_approximateUnit`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarDisintegration.lean#L95-L128); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.IsContractiveRepresentation.nondegenerate`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarDisintegration.lean#L132-L137); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.tendsto_approximateUnit_convolution`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarDisintegration.lean#L141-L143).
:::

:::{prf:proof}

Since $\int_Ge_U=1$,

$$
\|\rho(e_U)\xi-\xi\|=\Bigl\|\int_Ge_U(y)(\rho(y)\xi-\xi)\,dy\Bigr\|\leq\sup_{y\in U}\|\rho(y)\xi-\xi\|,
$$

which tends to $0$ by continuity of the orbit map at the unit. The last claim is the case $\rho=L$.
:::

:::{prf:theorem} Disintegration
:label: thm-igf-disintegration

Let $E$ be a Banach space and $P\colon L^1(G)\to B(E)$ a multiplicative linear map with $\|P(f)\|\leq\|f\|_1$ for every $f$, such that the vectors $P(f)\xi$ span a dense subspace of $E$. Then $P$ is the integrated form of a unique representation $\rho$ of $G$ by contractions on $E$, and

$$
\rho(x)P(f)=P(L_xf)\qquad(x\in G,\ f\in L^1(G)).
$$

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.exists_translationOperator`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarDisintegration.lean#L214-L240); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.exists_disintegration`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarDisintegration.lean#L245-L295); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.IsContractiveRepresentation.ext_of_integratedForm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarDisintegration.lean#L298-L303).
:::

:::{prf:proof}

Uniqueness and the displayed formula follow from {prf:ref}`prop-igf-left-translation`: the formula determines $\rho(x)$ on the dense span $E_0$ of the vectors $P(f)\xi$.

For existence, fix $x\in G$ and put $T_U=P(L_xe_U)$, an operator of norm at most $1$. Left translation commutes with right multiplication, $L_x(e_U)*f=L_x(e_U*f)$, because $L_x$ can be taken inside the integral defining $e_U*f$. Hence

$$
T_UP(f)\xi=P(L_x(e_U*f))\xi\to P(L_xf)\xi .
$$

So the uniformly bounded operators $T_U$ converge at every vector of $E_0$, therefore at every vector of $E$, to an operator $\rho(x)$ of norm at most $1$ with $\rho(x)P(f)=P(L_xf)$. From $L_1=1$ and $L_{xy}=L_xL_y$ we get $\rho(1)=1$ and $\rho(xy)=\rho(x)\rho(y)$ on $E_0$, hence on $E$. The orbit map of a vector $P(f)\xi$ is $x\mapsto P(L_xf)\xi$, which is continuous by {prf:ref}`prop-igf-left-translation`; by linearity and since the $\rho(x)$ are contractions, all orbit maps are uniform limits of continuous maps. So $\rho$ is a representation by contractions. Finally,

$$
P(f)P(g)\xi=P(f*g)\xi=\int_Gf(y)P(L_yg)\xi\,dy=\int_Gf(y)\rho(y)P(g)\xi\,dy=\rho(f)P(g)\xi,
$$

so $P(f)=\rho(f)$ on $E_0$, hence on $E$.
:::

:::{prf:corollary} Intertwining operators and invariant subspaces
:label: cor-igf-intertwiners

Let $\rho$ and $\sigma$ be representations of $G$ by contractions on Banach spaces $E$ and $F$.

- (a) A bounded operator $T\colon E\to F$ satisfies $T\rho(x)=\sigma(x)T$ for all $x\in G$ if and only if $T\rho(f)=\sigma(f)T$ for all $f\in L^1(G)$.

- (b) A closed subspace $V$ of $E$ is invariant under $\rho(G)$ if and only if it is invariant under $\rho(L^1(G))$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.IsContractiveRepresentation.intertwines_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarDisintegration.lean#L312-L327); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarConvolution.IsContractiveRepresentation.invariant_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/HaarDisintegration.lean#L331-L352).
:::

:::{prf:proof}

The forward implications follow by taking $T$ inside the integral, and because the integral of a function with values in the closed subspace $V$ lies in $V$. For the converse in (a), $T\rho(x)\rho(f)=T\rho(L_xf)=\sigma(L_xf)T=\sigma(x)\sigma(f)T=\sigma(x)T\rho(f)$, and the vectors $\rho(f)\xi$ span a dense subspace. For the converse in (b), if $\xi\in V$ then $\rho(x)\rho(e_U)\xi=\rho(L_xe_U)\xi$ lies in $V$ and converges to $\rho(x)\xi$.
:::

(sec-igf-c-star)=
## The full group C*-algebra

On a Hilbert space a representation by contractions is automatically unitary, which turns disintegration into a statement about unitary representations. Recall from {prf:ref}`def-fmr-group-cstar-algebra` that $C^*(G)$ is the completion of $L^1(G)$ for the norm $\|f\|=\sup_\pi\|\pi(f)\|$, the supremum being over the unitary representations of $G$.

:::{prf:lemma} Representations by contractions of a Hilbert space
:label: lem-igf-contractions-unitary

A representation of $G$ by contractions on a Hilbert space is a unitary representation.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.unitaryOfContractive`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/GroupRepresentationDisintegration.lean#L74-L94).
:::

:::{prf:proof}

For $x\in G$ we have $\|\xi\|=\|\rho(x^{-1})\rho(x)\xi\|\leq\|\rho(x)\xi\|\leq\|\xi\|$, so $\rho(x)$ is an isometry, and it is invertible.
:::

:::{prf:lemma} Domination by unitary representations
:label: lem-igf-domination

Let $P\colon L^1(G)\to B(H)$ be a $*$-homomorphism, possibly degenerate, into the bounded operators on a Hilbert space with $\|P(f)\|\leq\|f\|_1$ for every $f$. There is a unitary representation $\pi$ of $G$ with $\|P(f)\|\leq\|\pi(f)\|$ for every $f\in L^1(G)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_unitary_dominating`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/GroupRepresentationDisintegration.lean#L112-L197).
:::

:::{prf:proof}

Let $H_0$ be the closed span of the vectors $P(f)\xi$. It is invariant under $P$, and $P(f)$ vanishes on $H_0^\perp$, since $\langle P(f)\eta,\xi\rangle=\langle\eta,P(f^*)\xi\rangle=0$ for $\eta\in H_0^\perp$. So $\|P(f)\|$ is the norm of the restriction of $P(f)$ to $H_0$. This restriction is nondegenerate, because $P(e_U)P(f)\xi=P(e_U*f)\xi\to P(f)\xi$. By {prf:ref}`thm-igf-disintegration` and {prf:ref}`lem-igf-contractions-unitary` it is the integrated form of a unitary representation of $G$ on $H_0$.
:::

:::{prf:lemma} Bounded $*$-homomorphisms are contractive
:label: lem-igf-bounded-contractive

Let $D$ be a C*-algebra and $\varphi\colon L^1(G)\to D$ a $*$-homomorphism with $\|\varphi(f)\|\leq C\|f\|_1$ for some constant $C$ and all $f$. Then $\|\varphi(f)\|\leq\|f\|_1$ for all $f$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarUniversal.norm_le_of_bounded`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/GroupRepresentationDisintegration.lean#L221-L256).
:::

:::{prf:proof}

Let $b_0=f^**f$ and $b_{n+1}=b_n*b_n$. These elements are self-adjoint, so $\|\varphi(b_n)\|=\|\varphi(b_0)\|^{2^n}$ by the C*-identity, while $\|b_n\|_1\leq\|b_0\|_1^{2^n}$. Hence $\|\varphi(b_0)\|^{2^n}\leq C\|b_0\|_1^{2^n}$ for every $n$, and taking roots gives $\|\varphi(b_0)\|\leq\|b_0\|_1$. Therefore $\|\varphi(f)\|^2=\|\varphi(b_0)\|\leq\|f^**f\|_1\leq\|f\|_1^2$.
:::

:::{prf:theorem} Universal property, II.10.2.2 of {cite}`Blackadar2006`
:label: thm-igf-universal-property

Let $D$ be a C*-algebra and $\varphi\colon L^1(G)\to D$ a bounded $*$-homomorphism. There is a unique $*$-homomorphism $\Phi\colon C^*(G)\to D$ whose composition with the canonical map $L^1(G)\to C^*(G)$ is $\varphi$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.fullGroupCStar_existsUnique_extension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/FullGroupCStarAnalyticClaims.lean#L88-L102); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.HaarUniversal.norm_le_seminorm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/GroupRepresentationDisintegration.lean#L260-L295).
:::

:::{prf:proof}

The image of $L^1(G)$ in $C^*(G)$ is dense and $*$-homomorphisms between C*-algebras are continuous, which gives uniqueness. For existence it is enough that $\|\varphi(f)\|\leq\|f\|_{C^*(G)}$ for every $f\in L^1(G)$. By {prf:ref}`lem-igf-bounded-contractive`, $\varphi$ is contractive. Given $f$, the Gelfand–Naimark–Segal construction provides a representation $\lambda$ of $D$ on a Hilbert space with $\|\lambda(\varphi(f))\|=\|\varphi(f)\|$. Then $\lambda\circ\varphi$ satisfies the hypothesis of {prf:ref}`lem-igf-domination`, so $\|\varphi(f)\|\leq\|\pi(f)\|\leq\|f\|_{C^*(G)}$ for some unitary representation $\pi$ of $G$.
:::

:::{prf:theorem} Representations of $G$ and of $C^*(G)$, II.10.2.3 and II.10.2.4 of {cite}`Blackadar2006`
:label: thm-igf-representations

- (a) For every unitary representation $\pi$ of $G$ there is a unique representation of $C^*(G)$ on $H_\pi$ that sends the image of $f\in L^1(G)$ to $\pi(f)=\int_Gf(y)\pi(y)\,dy$. It is nondegenerate.

- (b) Every nondegenerate representation of $C^*(G)$ arises in this way from a unique unitary representation of $G$ on the same space.

- (c) The correspondence preserves intertwining operators, hence unitary equivalence, and closed invariant subspaces, hence irreducibility; and $\pi(G)$ and $\pi(C^*(G))$ have the same commutant. In particular it induces a bijection from the unitary dual of $G$ onto the dual of $C^*(G)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.blackadar_integrated_form_extension_exists`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/FullGroupCStarAlgebra.lean#L153-L182); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.integratedForm_unique`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/FullGroupCStarAlgebra.lean#L211-L219); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.blackadar_integrated_form_nondegenerate`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/FullGroupCStarAlgebra.lean#L237-L248); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_group_representation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/FullGroupCStarAlgebra.lean#L324-L358); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.blackadarFullGroupCStarAnalytic_source`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/FullGroupCStarAnalyticClaims.lean#L110-L129); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.centralizer_integratedForm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/FullGroupCStarAnalyticClaims.lean#L59-L73); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.isIrreducible_integrated_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/FullGroupCStarAnalyticClaims.lean#L78-L83); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.integratedForm_intertwines_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/FullGroupCStarAlgebra.lean#L252-L266); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.integratedForm_invariant_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/FullGroupCStarAlgebra.lean#L270-L280); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.blackadar_full_group_representation_classes_equiv_exists`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers/FullGroupCStarAlgebra.lean#L364-L386).
:::

:::{prf:proof}

(a) By {prf:ref}`thm-igf-convolution-algebra` and {prf:ref}`thm-igf-involution` the integrated form of $\pi$ is a contractive $*$-homomorphism from $L^1(G)$ to $B(H_\pi)$, so {prf:ref}`thm-igf-universal-property` applies. It is nondegenerate by {prf:ref}`lem-igf-approximate-unit`.

(b) Let $T$ be a nondegenerate representation of $C^*(G)$ on $H$, and let $P$ be its composition with $L^1(G)\to C^*(G)$. Then $P$ is multiplicative and contractive, and since $L^1(G)$ has dense image, every vector $T(a)\xi$ is a limit of vectors $P(f)\xi$; so $P$ is nondegenerate. By {prf:ref}`thm-igf-disintegration` and {prf:ref}`lem-igf-contractions-unitary`, $P$ is the integrated form of a unique unitary representation $\pi$ of $G$ on $H$, and the representation of $C^*(G)$ attached to $\pi$ agrees with $T$ on a dense subset.

(c) Intertwining operators and closed invariant subspaces are the same for $G$ and for $L^1(G)$ by {prf:ref}`cor-igf-intertwiners`, and for $L^1(G)$ and $C^*(G)$ by density.
:::

:::{prf:remark}
:label: rem-igf-second-countability

Many textbooks assume $G$ second countable, or at least $\sigma$-compact, when they prove {prf:ref}`thm-igf-convolution-formula`, so that Fubini's theorem applies directly to the function $(y,x)\mapsto f(y)g(y^{-1}x)$ on $G\times G$. In general the product of the Borel $\sigma$-algebras is smaller than the Borel $\sigma$-algebra of $G\times G$, and the measure is not $\sigma$-finite. The proofs above avoid both problems by using Fubini's theorem only for continuous functions with compact support.
:::

% formalisation-note
Every result of this entry is proved in Lean in the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/PedersenFellMooreRanks/Helpers) (commit `105b2cf`, Lean 4.33.0 with Mathlib), in the files `HaarConvolution`, `HaarConvolutionFormula`, `HaarInversion`, `HaarInvolution`, `HaarDisintegration`, `GroupRepresentationDisintegration`, `FullGroupCStarAlgebra` and `FullGroupCStarAnalyticClaims` of `Papers/PedersenFellMooreRanks/Helpers`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The definition of the modular character and Haar measure itself are taken from Mathlib. Mathlib's inner products are linear in the second variable, so the coefficient written $\langle\pi(x)\xi,\eta\rangle$ here is $\langle\eta,\pi(x)\xi\rangle$ there. These results replaced four axioms of an earlier version of the formalisation of {cite}`CodenottiLupiniMilizia2026`, which uses them for {prf:ref}`lem-fmr-group-cstar-representations`.
