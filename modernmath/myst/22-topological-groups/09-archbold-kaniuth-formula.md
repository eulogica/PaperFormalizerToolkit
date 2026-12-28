---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-akm-archbold-kaniuth)=
# The Archbold–Kaniuth formula for upper multiplicity

Let a finite group $F$ act faithfully on $\mathbb{Z}^k$, and let $\rho$ be an irreducible representation of $F$, regarded as a representation of $G=\mathbb{Z}^k\rtimes F$. Characters $\chi$ of $\mathbb{Z}^k$ with trivial stabiliser in $F$ induce irreducible representations of $G$ of dimension $|F|$. When $\chi$ tends to the trivial character, these representations tend to the representation of $G$ induced by the trivial character, which is the regular representation of $F$. It contains $\dim(\rho)$ copies of $\rho$. So near $\rho$ there are irreducible representations of $G$ that contain approximately $\dim(\rho)$ copies of $\rho$. The upper multiplicity of $\rho$ ([](#sec-upm-upper-multiplicity)) counts the copies that can occur in this way, and in this example it is $\dim(\rho)$.

Archbold and Kaniuth proved that the same computation works for every Moore group $G$, that is, for every locally compact group whose irreducible unitary representations are finite dimensional (Theorem 2.1 of {cite}`ArchboldKaniuth1999`). The role of $\mathbb{Z}^k$ is played by the subgroup $N=G_{\mathrm{FC}}$ of the elements with relatively compact conjugacy class. If $\pi$ is an irreducible representation of $G$ and $\sigma$ an irreducible subrepresentation of $\pi|_N$, the upper multiplicity of $\pi$ is the multiplicity of $\pi$ in $\operatorname{Ind}\sigma$. This entry gives a proof. Apart from the structure of the subgroup $N$, which comes from a theorem of Robertson ({prf:ref}`thm-fmr-robertson`), the proof uses only the preceding entries on group C*-algebras, compact groups and upper multiplicity.

The lower bound follows the example: $\sigma$ is deformed to $\sigma\otimes\chi$ by characters $\chi$ of $N$, and for a generic $\chi$ close to the trivial character the induced representation is irreducible. That there are enough characters is the content of [](#sec-akm-characters)–[](#sec-akm-generic). For the upper bound one starts with arbitrary irreducible representations of $G$ close to $\pi$. Raikov's theorem and a compactness argument show that their restrictions to $N$ contain twists $\sigma\otimes\chi$, and a limit of projections onto these twists produces operators from $H_\pi$ to $H_\sigma$ that commute with $N$.

Unitary representations are as in {prf:ref}`def-fmr-unitary-dual`, and a unitary representation of a locally compact group $G$ is also regarded as a representation of $C^*(G)$ ({prf:ref}`thm-igf-representations`). For unitary representations $\rho$ and $\rho'$ of $G$, $\operatorname{Hom}_G(\rho,\rho')$ is the space of the bounded operators $T\colon H_\rho\to H_{\rho'}$ with $T\rho(g)=\rho'(g)T$ for all $g\in G$. If $\rho$ is irreducible and both are finite dimensional, its dimension is the multiplicity of $\rho$ in $\rho'$. Locally compact groups are Hausdorff, and $\overline{[N,N]}$ is the closure in $N$ of the commutator subgroup of $N$.

This entry contains:

- [](#sec-akm-characters): a set on which all characters near the trivial character are equal to one is relatively compact ({prf:ref}`thm-akm-characters`);

- [](#sec-akm-twists): twists of a representation by characters;

- [](#sec-akm-generic): characters $\chi$ close to the trivial character for which $\sigma\otimes\chi$ is not equivalent to its conjugates ({prf:ref}`thm-akm-generic-twist`);

- [](#sec-akm-induction): irreducibility and continuity of the representations induced from the twists;

- [](#sec-akm-coefficients): Raikov's theorem ({prf:ref}`thm-akm-raikov`) and representations of compact groups with close coefficients;

- [](#sec-akm-limit): limits of representations whose restrictions contain twists of $\sigma$ ({prf:ref}`thm-akm-limit`);

- [](#sec-akm-commutators): the commutator subgroup of $G_{\mathrm{FC}}$ for a Moore group $G$;

- [](#sec-akm-formula): the formula ({prf:ref}`thm-akm-formula`).

(sec-akm-characters)=
## Characters close to the trivial character

An element $x$ of a locally compact abelian group on which all characters are equal to one is the unit. What can be said if only the characters in a neighbourhood of the trivial character are equal to one at $x$? In $\mathbb{T}^n$ nothing, since its dual is discrete. In $\mathbb{R}^n$ and in $\mathbb{Z}^n$ it still follows that $x$ is the unit. The general statement is that such elements form a relatively compact set. It follows from the fact that the coefficients of the regular representation vanish at infinity.

:::{prf:lemma} Localisation
:label: lem-akm-localisation

Let $X$ be a locally compact Hausdorff space, $\Phi$ a nonzero bounded linear map from $C_0(X)$ to a normed space, and for every $x\in X$ let $U(x)$ be a neighbourhood of $x$. There are $x\in X$ and $f\in C_0(X)$ with $\Phi(f)\neq0$ such that $f$ vanishes outside $U(x)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_localized_ne_zero`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/CharacterAnnihilator.lean#L34-L103).
:::

:::{prf:proof}

Functions with compact support are dense in $C_0(X)$, so $\Phi(f)\neq0$ for some $f$ with compact support. Finitely many of the sets $U(x)$ have interiors that cover the support of $f$. Let $h_1,\dots,h_n$ be continuous functions with compact supports in the interiors of $U(x_1),\dots,U(x_n)$ whose sum is one on the support of $f$. Then $\Phi(f)=\sum_i\Phi(fh_i)$, so $\Phi(fh_i)\neq0$ for some $i$.
:::

Let $\lambda$ be the left regular representation of a locally compact group $G$ on $L^2(G)$, $(\lambda(x)\eta)(y)=\eta(x^{-1}y)$.

:::{prf:lemma} Coefficients of the regular representation
:label: lem-akm-regular-coefficient

Let $G$ be a locally compact group and $\eta\in L^2(G)$ a nonzero function. The set of all $x\in G$ with $|\langle\lambda(x)\eta,\eta\rangle|=\|\eta\|^2$ has compact closure.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.isCompact_closure_regular_coefficient`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/CharacterAnnihilator.lean#L148-L206).
:::

:::{prf:proof}

Let $0<\delta\leq1$ with $4\delta(\|\eta\|+1)\leq\|\eta\|^2$. There is a function $\varphi\in L^2(G)$ that vanishes outside a compact set $Q$ and satisfies $\|\eta-\varphi\|\leq\delta$. If $x\notin QQ^{-1}$, the functions $\lambda(x)\varphi$ and $\varphi$ are never both different from zero, so $\langle\lambda(x)\varphi,\varphi\rangle=0$ and

$$
|\langle\lambda(x)\eta,\eta\rangle|=|\langle\lambda(x)(\eta-\varphi),\eta\rangle+\langle\lambda(x)\varphi,\eta-\varphi\rangle|\leq\delta\|\eta\|+(\|\eta\|+1)\delta<\|\eta\|^2 .
$$

So the set in question is contained in the compact set $QQ^{-1}$.
:::

:::{prf:lemma} The C*-algebra of an abelian group, Sections 4.2 and 7.1 of {cite}`Folland1995`
:label: lem-akm-abelian-algebra

Let $B$ be a locally compact abelian group. The Fourier transform

$$
\widehat f(\chi)=\int_Bf(y)\overline{\chi(y)}\,dy\qquad(f\in L^1(B),\ \chi\in\widehat B)
$$

extends to an isomorphism from $C^*(B)$ onto $C_0(\widehat B)$. For $x\in B$ and $(L_xf)(y)=f(x^{-1}y)$ one has $\widehat{L_xf}(\chi)=\overline{\chi(x)}\widehat f(\chi)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.abelianGroupFourierEquiv`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/AbelianGroupFourier.lean#L298-L303); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.abelianGroupFourier_integrated_eigen`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/AbelianGroupFourier.lean#L310-L337).
:::

:::{prf:proof}

By {prf:ref}`thm-igf-representations` and {prf:ref}`cor-cpd-abelian` the irreducible representations of $C^*(B)$ are, up to equivalence, the maps $f\mapsto\widehat f(\chi)$ with $\chi\in\widehat B$. Together they are injective on $C^*(B)$ by {prf:ref}`thm-prm-ideals-open-sets`(a), hence isometric by {prf:ref}`thm-bgc-star-homomorphism-contractive`. So the Fourier transform extends to an isometric $*$-homomorphism from $C^*(B)$ to the bounded functions on $\widehat B$. The functions $\widehat f$ belong to $C_0(\widehat B)$ (Section 4.2 of {cite}`Folland1995`), they separate the points of $\widehat B$, and no $\chi\in\widehat B$ is a common zero of them. By the Stone–Weierstrass theorem the image is $C_0(\widehat B)$. The last formula is {prf:ref}`prop-igf-left-translation` for the representation $\overline\chi$.
:::

:::{prf:theorem} Characters close to the trivial character
:label: thm-akm-characters

Let $N$ be a locally compact group for which $\overline{[N,N]}$ is compact, for example a locally compact abelian group. Let $W$ be a neighbourhood of the trivial character in $\widehat N$, and $D$ a subset of $N$ with $\chi(x)=1$ for all $\chi\in W$ and $x\in D$. Then $D$ has compact closure.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.isCompact_closure_of_characters_eq_one`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/CharacterAnnihilator.lean#L211-L319); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.isCompact_closure_of_characters_eq_one'`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/GenericTwist.lean#L49-L66).
:::

:::{prf:proof}

First let $N=B$ be abelian. {prf:ref}`lem-akm-abelian-algebra` turns the regular representation $\lambda$ of $C^*(B)$ into a $*$-homomorphism $\Psi$ from $C_0(\widehat B)$ to the bounded operators on $L^2(B)$ with $\Psi(\widehat f)=\lambda(f)$ for $f\in L^1(B)$. It is not zero, by {prf:ref}`lem-igf-approximate-unit`. By {prf:ref}`lem-akm-localisation`, applied to the neighbourhoods $W\chi$ of the characters $\chi$, there are $\chi_0\in\widehat B$ and $k\in C_0(\widehat B)$ with $\Psi(k)\neq0$ such that $k$ vanishes outside $W\chi_0$. Choose $v\in L^2(B)$ such that $\eta=\Psi(k)v$ is not zero.

Let $x\in D$. Then $\chi(x)=\chi_0(x)$ for all $\chi\in W\chi_0$, and therefore $\widehat{L_xf}\,k=\overline{\chi_0(x)}\,\widehat f\,k$ for every $f\in L^1(B)$. Applying $\Psi$ and evaluating at $v$ we obtain

$$
\lambda(x)\lambda(f)\eta=\lambda(L_xf)\eta=\overline{\chi_0(x)}\,\lambda(f)\eta ,
$$

where the first equality is {prf:ref}`prop-igf-left-translation`. When $f$ runs through an approximate unit, $\lambda(f)\eta\to\eta$, so $\lambda(x)\eta=\overline{\chi_0(x)}\eta$ and $|\langle\lambda(x)\eta,\eta\rangle|=\|\eta\|^2$. By {prf:ref}`lem-akm-regular-coefficient` the set $D$ has compact closure.

In general let $K=\overline{[N,N]}$ and let $q\colon N\to N/K$ be the quotient map. The group $N/K$ is locally compact and abelian, and $\chi\mapsto\chi\circ q$ is a continuous homomorphism from its dual to $\widehat N$. So the characters $\chi$ with $\chi\circ q\in W$ form a neighbourhood of the trivial character of $N/K$, and they are equal to one on $q(D)$. By the first part $q(D)$ has compact closure $C$. As $K$ is compact, $q$ is a closed map with compact fibres, so $q^{-1}(C)$ is compact. It contains $D$.
:::

(sec-akm-twists)=
## Twists by characters

:::{prf:definition} Twist
:label: def-akm-twist

Let $\sigma$ be a unitary representation of a topological group $N$ and $\chi$ a character of $N$. The *twist* $\sigma\otimes\chi$ is the unitary representation $h\mapsto\chi(h)\sigma(h)$ on $H_\sigma$. It has the same closed invariant subspaces as $\sigma$, so it is irreducible if and only if $\sigma$ is.

Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.twistUnitary`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/CharacterTwist.lean#L43-L58); Defined in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.twistUnitary_isIrreducible`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/CharacterTwist.lean#L65-L69).
:::

If $\tau$ is equivalent to a twist of $\sigma$, then $\sigma$ and $\tau$ are equivalent on the subgroup $\overline{[N,N]}$, on which all characters are equal to one. The next proposition is a converse.

:::{prf:proposition} Existence of twists
:label: prop-akm-twist-exists

Let $\sigma$ and $\tau$ be finite-dimensional unitary representations of a topological group $N$, and let $T\colon H_\sigma\to H_\tau$ be a nonzero linear map with $T\sigma(k)=\tau(k)T$ for all $k\in\overline{[N,N]}$. There are a character $\chi$ of $N$ and a nonzero $S\in\operatorname{Hom}_N(\sigma\otimes\chi,\tau)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_twist_intertwiner`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/CharacterTwist.lean#L76-L187).
:::

:::{prf:proof}

Let $K=\overline{[N,N]}$, and let $E$ be the space of the linear maps $S\colon H_\sigma\to H_\tau$ with $S\sigma(k)=\tau(k)S$ for all $k\in K$. It is finite dimensional, and it contains $T\neq0$. As $K$ is normal in $N$, the formula $h\cdot S=\tau(h)S\sigma(h)^{-1}$ defines a representation of $N$ on $E$. The subgroup $K$ acts trivially, so this is a representation of the abelian group $N/K$. By {prf:ref}`cor-bgg-abelian-irreducible` it has a common eigenvector $S\neq0$. So there are numbers $\chi(h)$ with $\tau(h)S\sigma(h)^{-1}=\chi(h)S$ for all $h\in N$. The function $\chi$ is multiplicative and continuous, and $|\chi(h)|\leq1$ because $\|\tau(h)S\sigma(h)^{-1}\|\leq\|S\|$. Applying this to $h^{-1}$ we get $|\chi(h)|=1$. So $\chi$ is a character, and $S\chi(h)\sigma(h)=\tau(h)S$.
:::

:::{prf:proposition} Finitely many twists
:label: prop-akm-twists-finite

Let $\sigma$ and $\tau$ be finite-dimensional unitary representations of a topological group $N$. There are only finitely many characters $\chi$ of $N$ with $\operatorname{Hom}_N(\sigma\otimes\chi,\tau)\neq0$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.finite_twist_intertwiners`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/CharacterTwist.lean#L190-L226).
:::

:::{prf:proof}

Let $E$ be the space of all linear maps $H_\sigma\to H_\tau$, and for $h\in N$ let $\alpha(h)$ be the linear map $S\mapsto\tau(h)S\sigma(h)^{-1}$ on $E$. The functions $h\mapsto\ell(\alpha(h))$, where $\ell$ is a linear functional on the space of linear maps of $E$, form a finite-dimensional space of functions on $N$. If $S\in\operatorname{Hom}_N(\sigma\otimes\chi,\tau)$ is not zero, then $\alpha(h)S=\chi(h)S$ for all $h$, and so $\chi$ belongs to this space. Distinct characters are linearly independent, so there are only finitely many of them.
:::

(sec-akm-generic)=
## Generic twists

From now on $G$ is a locally compact group and $N=G_{\mathrm{FC}}$ ({prf:ref}`def-fmr-fc-subgroup`), a normal subgroup of $G$. In this section and in [](#sec-akm-formula) we use the following *finiteness condition* on $G$: the subgroup $N=G_{\mathrm{FC}}$ is open and of finite index, and $\overline{[N,N]}$ is compact. Moore groups satisfy it ([](#sec-akm-commutators)).

For $y\in G$ and a unitary representation $\sigma$ of $N$ let $\sigma^y$ be the representation $h\mapsto\sigma(y^{-1}hy)$ of $N$ on $H_\sigma$. The group $G$ acts on $\widehat N$ in the same way, $\chi^y(h)=\chi(y^{-1}hy)$.

:::{prf:proposition} Elements that fix the characters near the trivial one
:label: prop-akm-fixed-characters

Suppose that $G$ satisfies the finiteness condition. If $y\in G$ and $\chi^y=\chi$ for all $\chi$ in a neighbourhood of the trivial character of $N$, then $y\in N$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.mem_fcSubgroup_of_fixes_characters`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/GenericTwist.lean#L75-L100).
:::

:::{prf:proof}

Let $D=\{y^{-1}hyh^{-1}:h\in N\}$. The characters in the given neighbourhood are equal to one on $D$, so $\overline D$ is compact by {prf:ref}`thm-akm-characters`. Let $r_1,\dots,r_m$ be representatives of the left cosets of $N$. If $x=r_ih$ with $h\in N$, then

$$
xyx^{-1}=r_i\,hyh^{-1}\,r_i^{-1}=r_i\,y\,(y^{-1}hyh^{-1})\,r_i^{-1}\in r_iy\overline Dr_i^{-1}.
$$

So the conjugacy class of $y$ is contained in the compact set $\bigcup_ir_iy\overline Dr_i^{-1}$, and $y\in G_{\mathrm{FC}}=N$.
:::

:::{prf:theorem} Generic twists
:label: thm-akm-generic-twist

Suppose that $G$ satisfies the finiteness condition. Let $\sigma$ be a finite-dimensional unitary representation of $N$, let $y_1,\dots,y_m\in G\setminus N$, and let $W$ be a neighbourhood of the trivial character in $\widehat N$. There is $\chi\in W$ such that $\operatorname{Hom}_N(\sigma\otimes\chi,(\sigma\otimes\chi)^{y_i})=0$ for $i=1,\dots,m$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_generic_twist`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/GenericTwist.lean#L107-L166).
:::

:::{prf:proof}

For each $i$ the map $\theta_i(\chi)=\chi\,\overline{\chi^{y_i}}$ is a continuous homomorphism from $\widehat N$ to itself. If $S\neq0$ belongs to $\operatorname{Hom}_N(\sigma\otimes\chi,(\sigma\otimes\chi)^{y_i})$, then $S\chi(h)\sigma(h)=\chi^{y_i}(h)\sigma^{y_i}(h)S$ for all $h\in N$, and so $S\in\operatorname{Hom}_N(\sigma\otimes\theta_i(\chi),\sigma^{y_i})$. By {prf:ref}`prop-akm-twists-finite`, $\theta_i(\chi)$ then belongs to a finite set $F_i\subseteq\widehat N$ that does not depend on $\chi$. It remains to find $\chi\in W$ with $\theta_i(\chi)\notin F_i$ for all $i$.

Let $\psi\in F_i$. The set $\theta_i^{-1}(\psi)$ is closed. If it had an interior point $\chi_1$, then the characters $\chi$ with $\chi_1\chi\in\theta_i^{-1}(\psi)$ would form a neighbourhood of the trivial character on which $\theta_i$ is trivial, that is, $\chi^{y_i}=\chi$. By {prf:ref}`prop-akm-fixed-characters` this would imply $y_i\in N$, a contradiction. So the complement of $\theta_i^{-1}(\psi)$ is open and dense. The intersection of finitely many open dense sets is dense, and so it meets $W$.
:::

(sec-akm-induction)=
## Representations induced from twists

Let $N$ be a normal open subgroup of finite index of $G$, not necessarily $G_{\mathrm{FC}}$. We choose a representative $s(x)$ of every coset $x\in G/N$. For a unitary representation $\sigma$ of $N$ the induced representation acts on $\ell^2(G/N,H_\sigma)$ by

$$
((\operatorname{Ind}\sigma)(g)\zeta)_x=\sigma(c(g,x))\,\zeta_{g^{-1}x},\qquad c(g,x)=s(x)^{-1}g\,s(g^{-1}x)\in N,
$$

as in {prf:ref}`def-osi-induced`.

:::{prf:proposition} Mackey's criterion
:label: prop-akm-mackey

Let $\sigma$ be a finite-dimensional irreducible unitary representation of $N$. If $\operatorname{Hom}_N(\sigma,\sigma^y)=0$ for the elements $y=s(x')^{-1}s(x)$ with $x\neq x'$ in $G/N$, then $\operatorname{Ind}\sigma$ is irreducible.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.openFiniteIndexHilbertInduction_isIrreducible`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/InducedTwist.lean#L73-L189).
:::

:::{prf:proof}

Let $P$ be the orthogonal projection onto an invariant subspace of $\ell^2(G/N,H_\sigma)$. It commutes with $\operatorname{Ind}\sigma$. We write it as a matrix of operators $P_{x,x'}$ on $H_\sigma$. For $h\in N$ we have $h^{-1}x=x$ and $c(h,x)=s(x)^{-1}hs(x)$, so $(\operatorname{Ind}\sigma)(h)$ acts on the coordinate $x$ by $\sigma(s(x)^{-1}hs(x))$. Therefore

$$
P_{x,x'}\,\sigma(s(x')^{-1}hs(x'))=\sigma(s(x)^{-1}hs(x))\,P_{x,x'}\qquad(h\in N).
$$

Putting $h=s(x')ks(x')^{-1}$ with $k\in N$ we see that $P_{x,x'}\in\operatorname{Hom}_N(\sigma,\sigma^y)$ with $y=s(x')^{-1}s(x)$. So $P_{x,x'}=0$ if $x\neq x'$, and $P_{x,x}=c_x1$ for a number $c_x$, by Schur's lemma ({prf:ref}`thm-cpd-schur`). For $g=s(x)s(x')^{-1}$ we have $g^{-1}x=x'$ and $c(g,x)=1$, so $((\operatorname{Ind}\sigma)(g)\zeta)_x=\zeta_{x'}$. As $P$ commutes with this operator, $c_x=c_{x'}$. So $P$ is a scalar, and hence it is $0$ or $1$.
:::

The representations $\operatorname{Ind}(\sigma\otimes\chi)$, for $\chi\in\widehat N$, act on the same space $\ell^2(G/N,H_\sigma)$.

:::{prf:proposition} Continuity in the twist
:label: prop-akm-induced-continuity

Let $\sigma$ be a finite-dimensional unitary representation of $N$. For every $a\in C^*(G)$,

$$
\|(\operatorname{Ind}(\sigma\otimes\chi))(a)-(\operatorname{Ind}\sigma)(a)\|\to0\qquad\text{as }\chi\to1\text{ in }\widehat N .
$$

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.eventually_norm_inducedTwist_sub_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/InducedTwist.lean#L304-L339).
:::

:::{prf:proof}

Let $\varepsilon>0$. There is a function $f\in L^1(G)$ that vanishes outside a compact set $Q$ and whose image in $C^*(G)$ satisfies $\|a-f\|\leq\varepsilon/4$. The subgroup $N$ is closed, so the elements $c(g,x)$ with $g\in Q$ and $x\in G/N$ belong to the compact subset $C=N\cap\bigcup_{x,x'}s(x)^{-1}Qs(x')$ of $N$. Let $\delta=\varepsilon/(2(\|f\|_1+1))$. By the definition of the topology of $\widehat N$, all $\chi$ close to the trivial character satisfy $|\chi(h)-1|\leq\delta$ for all $h\in C$. For these $\chi$ and for $g\in Q$,

$$
((\operatorname{Ind}(\sigma\otimes\chi))(g)\zeta)_x=\chi(c(g,x))\,((\operatorname{Ind}\sigma)(g)\zeta)_x ,
$$

so that $\|(\operatorname{Ind}(\sigma\otimes\chi))(g)-(\operatorname{Ind}\sigma)(g)\|\leq\delta$. Integrating against $f$ we get $\|(\operatorname{Ind}(\sigma\otimes\chi))(f)-(\operatorname{Ind}\sigma)(f)\|\leq\delta\|f\|_1\leq\varepsilon/2$, and so $\|(\operatorname{Ind}(\sigma\otimes\chi))(a)-(\operatorname{Ind}\sigma)(a)\|\leq2\varepsilon/4+\varepsilon/2=\varepsilon$.
:::

:::{prf:lemma} Frobenius reciprocity
:label: lem-akm-frobenius

Let $\pi$ be a finite-dimensional unitary representation of $G$ and $\sigma$ a finite-dimensional unitary representation of $N$. Then $\dim\operatorname{Hom}_G(\pi,\operatorname{Ind}\sigma)\geq\dim\operatorname{Hom}_N(\pi|_N,\sigma)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.card_le_finrank_intertwinerSpace_induction`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/ArchboldKaniuth.lean#L109-L156).
:::

:::{prf:proof}

For $T\in\operatorname{Hom}_N(\pi|_N,\sigma)$ let $(\Theta_Tw)_x=T\pi(s(x)^{-1})w$ for $w\in H_\pi$ and $x\in G/N$. Since $c(g,x)\,s(g^{-1}x)^{-1}=s(x)^{-1}g$,

$$
((\operatorname{Ind}\sigma)(g)\Theta_Tw)_x=\sigma(c(g,x))\,T\pi(s(g^{-1}x)^{-1})w=T\pi(s(x)^{-1}g)w=(\Theta_T\pi(g)w)_x .
$$

So $\Theta_T\in\operatorname{Hom}_G(\pi,\operatorname{Ind}\sigma)$. The linear map $T\mapsto\Theta_T$ is injective, since $T\pi(s(x)^{-1})=0$ implies $T=0$.
:::

In fact the two dimensions are equal, by the inverse construction; compare {prf:ref}`lem-fmr-frobenius-bound`. Only the inequality is needed here.

(sec-akm-coefficients)=
## Coefficients

If the vector functional of a unit vector $\eta\in H_\tau$ on $C^*(G)$ is close to that of $\xi\in H_\pi$ in the weak* topology, then the coefficients $\langle\tau(g)\eta,\eta\rangle$ and $\langle\pi(g)\xi,\xi\rangle$ are close, uniformly on compact sets. This is Raikov's theorem. We need the version in which $\tau$ is arbitrary and the finite set of elements that test the functionals is independent of $\tau$.

:::{prf:theorem} Raikov, Section 13.5 of {cite}`Dixmier1977`
:label: thm-akm-raikov

Let $G$ be a locally compact group, $\pi$ a unitary representation of $G$, $\xi\in H_\pi$ a unit vector, $Q$ a compact subset of $G$ and $\varepsilon>0$. There are a finite subset $F$ of $C^*(G)$ and $\tau_0>0$ such that every unitary representation $\tau$ of $G$ and every unit vector $\eta\in H_\tau$ with

$$
|\langle\pi(a)\xi,\xi\rangle-\langle\tau(a)\eta,\eta\rangle|<\tau_0\qquad(a\in F)
$$

satisfy $|\langle\pi(g)\xi,\xi\rangle-\langle\tau(g)\eta,\eta\rangle|<\varepsilon$ for all $g\in Q$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.CoefficientApproximation.exists_tests_of_coefficient`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/CoefficientTests.lean#L35-L112).
:::

:::{prf:proof}

Let $\delta=\varepsilon/7$. By {prf:ref}`lem-igf-approximate-unit` there is $f\in L^1(G)$ with $\|\xi-\pi(f)\xi\|<\delta$. The map $g\mapsto L_gf$ is continuous, so the images in $C^*(G)$ of the functions $L_gf$, $g\in Q$, form a compact set. Let $a_1,\dots,a_n$ be finitely many elements of $C^*(G)$ such that every $L_gf$ with $g\in Q$ has distance less than $\delta$ from one of them. Let $F=\{f,f^**f,a_1,\dots,a_n\}$ and $\tau_0=\min(\delta,\delta^2)$.

Let $\tau$ and $\eta$ be as in the statement and $g\in Q$. {prf:ref}`lem-wkc-comparison`(a) gives

$$
|\langle\pi(g)\xi,\xi\rangle-\langle\pi(L_gf)\xi,\xi\rangle|\leq\delta .
$$

Choose $a_i$ with $\|L_gf-a_i\|<\delta$. The functionals $a\mapsto\langle\pi(a)\xi,\xi\rangle$ and $a\mapsto\langle\tau(a)\eta,\eta\rangle$ have norm at most one, and they differ by less than $\delta$ at $a_i$, so

$$
|\langle\pi(L_gf)\xi,\xi\rangle-\langle\tau(L_gf)\eta,\eta\rangle|\leq3\delta .
$$

By {prf:ref}`lem-wkc-comparison`(c), $\|\eta-\tau(f)\eta\|^2=1-2\operatorname{Re}\langle\tau(f)\eta,\eta\rangle+\langle\tau(f^**f)\eta,\eta\rangle$, and the same formula holds for $\pi$ and $\xi$. Since $f$ and $f^**f$ belong to $F$, the two numbers differ by at most $3\delta^2$, so $\|\eta-\tau(f)\eta\|^2\leq4\delta^2$. By {prf:ref}`lem-wkc-comparison`(a) again, $|\langle\tau(g)\eta,\eta\rangle-\langle\tau(L_gf)\eta,\eta\rangle|\leq2\delta$. The sum of the three bounds is $6\delta<\varepsilon$.
:::

For compact groups, uniformly close coefficients force a common subrepresentation.

:::{prf:proposition} Close coefficients on a compact group
:label: prop-akm-compact-overlap

Let $\sigma$ be a unitary representation of a compact group $K$ and $\zeta\in H_\sigma$ a nonzero vector. There is $\delta>0$ such that $\operatorname{Hom}_K(\sigma,\tau)\neq0$ for every unitary representation $\tau$ of $K$ for which there is $\eta\in H_\tau$ with $|\langle\sigma(k)\zeta,\zeta\rangle-\langle\tau(k)\eta,\eta\rangle|<\delta$ for all $k\in K$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_intertwiner_of_coefficient_close`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/CompactOverlap.lean#L25-L63).
:::

:::{prf:proof}

Let $I=\int_K|\langle\zeta,\sigma(k)\zeta\rangle|^2\,dk$, with the normalised Haar measure of $K$. It is positive by {prf:ref}`lem-cpd-average`. Let $\delta=I/(\|\zeta\|^2+1)$. Given $\tau$ and $\eta$, the operator $A\in\operatorname{Hom}_K(\sigma,\tau)$ of {prf:ref}`lem-cpd-average`, $A\xi=\int_K\langle\xi,\sigma(k)\zeta\rangle\tau(k)\eta\,dk$, satisfies

$$
I-\langle A\zeta,\eta\rangle=\int_K\langle\zeta,\sigma(k)\zeta\rangle\bigl(\langle\sigma(k)\zeta,\zeta\rangle-\langle\tau(k)\eta,\eta\rangle\bigr)\,dk .
$$

The absolute value of the right-hand side is at most $\|\zeta\|^2\delta<I$. So $A\neq0$.
:::

(sec-akm-limit)=
## A limit theorem

In this section $G$ is a topological group and $N$ a subgroup of finite index, with representatives $s(x)$ of the cosets $x\in G/N$ as before. If the restriction to $N$ of an irreducible representation $\tau$ of $G$ contains $\sigma$, a suitable projection $H_\tau\to H_\sigma$ and its translates determine the inner product of $H_\tau$ up to a factor that is bounded above and below.

:::{prf:lemma} Projections onto constituents
:label: lem-akm-projection

Let $\tau$ and $\sigma$ be finite-dimensional irreducible unitary representations of $G$ and of $N$ with $\operatorname{Hom}_N(\sigma,\tau|_N)\neq0$. There are $P\in\operatorname{Hom}_N(\tau|_N,\sigma)$ with $\|P\|\leq1$ and a number $c$ with $1\leq c\leq[G:N]$ such that

$$
\sum_{x\in G/N}\langle P\tau(s(x)^{-1})v,P\tau(s(x)^{-1})w\rangle=c\,\langle v,w\rangle\qquad(v,w\in H_\tau).
$$

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_constituent_projection`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/MultiplicityUpperBound.lean#L71-L190).
:::

:::{prf:proof}

Let $S\in\operatorname{Hom}_N(\sigma,\tau|_N)$ be nonzero. The operator $S^*S$ commutes with $\sigma$, so $S^*S=r^21$ with $r>0$ by Schur's lemma. Let $P=r^{-1}S^*$. Then $\|P\|\leq1$, $P$ commutes with the actions of $N$, and $P(r^{-1}S)=1$.

Let $B(v,w)$ be the left-hand side of the formula. For $g\in G$ we have $s(x)^{-1}g=c(g,x)\,s(g^{-1}x)^{-1}$ with $c(g,x)\in N$, so $P\tau(s(x)^{-1})\tau(g)=\sigma(c(g,x))P\tau(s(g^{-1}x)^{-1})$. As $x\mapsto g^{-1}x$ is a permutation of $G/N$, $B(\tau(g)v,\tau(g)w)=B(v,w)$. By Schur's lemma, applied to $\tau$, there is $c$ with $B(v,w)=c\langle v,w\rangle$.

For a unit vector $v$, $c=B(v,v)$ is a sum of $[G:N]$ numbers in $[0,1]$, so $0\leq c\leq[G:N]$. Let $x_0\in G/N$, let $e\in H_\sigma$ be a unit vector, and $v=\tau(s(x_0))r^{-1}Se$, a unit vector. The term of $B(v,v)$ for $x_0$ is $\|Pr^{-1}Se\|^2=1$. So $c\geq1$.
:::

:::{prf:theorem} Limits of representations that contain twists
:label: thm-akm-limit

Let $N$ be a normal subgroup of finite index of a topological group $G$, let $\pi$ and $\sigma$ be finite-dimensional irreducible unitary representations of $G$ and of $N$, $U\in\operatorname{Hom}_N(\sigma,\pi|_N)$ an isometry and $\zeta\in H_\sigma$ a unit vector. Let $I$ be a set with an ultrafilter $\mathcal{U}$, and for every $i\in I$ let $\tau_i$ be a finite-dimensional irreducible unitary representation of $G$ and $v_{i1},\dots,v_{in}\in H_{\tau_i}$ orthonormal vectors. Suppose that

- (a) $\lim_{\mathcal{U}}\langle\tau_i(g)v_{ij},v_{ij}\rangle=\langle\pi(g)U\zeta,U\zeta\rangle$ for all $g\in G$ and $j=1,\dots,n$;

- (b) for $\mathcal{U}$-almost all $i$ there is a character $\chi_i$ of $N$ with $\operatorname{Hom}_N(\sigma\otimes\chi_i,\tau_i|_N)\neq0$.

Then $\dim\operatorname{Hom}_N(\pi|_N,\sigma)\geq n$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.le_finrank_intertwiners_of_tendsto`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/MultiplicityUpperBound.lean#L226-L391).
:::

:::{prf:proof}

We may assume that $n\geq1$. For the indices $i$ as in (b) let $P_i\colon H_{\tau_i}\to H_\sigma$ and $c_i$ be given by {prf:ref}`lem-akm-projection` for $\tau_i$ and $\sigma\otimes\chi_i$.

*Limits.* The vectors $P_i\tau_i(g)v_{ij}$ belong to the unit ball of $H_\sigma$, which is compact, and the numbers $\chi_i(h)$ and $c_i$ belong to the compact sets $\mathbb{T}$ and $[1,[G:N]]$. So the limits

$$
f_j(g)=\lim_{\mathcal{U}}P_i\tau_i(g)v_{ij}\in H_\sigma,\qquad\chi'(h)=\lim_{\mathcal{U}}\chi_i(h)\in\mathbb{T},\qquad c=\lim_{\mathcal{U}}c_i\geq1
$$

exist for $g\in G$, $h\in N$ and $j=1,\dots,n$. Since $P_i\tau_i(h)=\chi_i(h)\sigma(h)P_i$, we have $f_j(hg)=\chi'(h)\sigma(h)f_j(g)$ for $h\in N$ and $g\in G$. The function $\chi'$ need not be continuous. Consider the vectors $F_j(g)=(f_j(s(x)^{-1}g))_{x\in G/N}$ of the Hilbert space $\ell^2(G/N,H_\sigma)$. The formula of {prf:ref}`lem-akm-projection` gives in the limit the *inner product formula*

$$
\langle F_j(g),F_k(g')\rangle=c\,\lim_{\mathcal{U}}\langle\tau_i(g)v_{ij},\tau_i(g')v_{ik}\rangle ,
$$

whenever the limit on the right-hand side exists.

*Operators.* Let $\xi=U\zeta$. By (a) and the inner product formula, $\langle F_j(g),F_j(g')\rangle=c\langle\pi(g)\xi,\pi(g')\xi\rangle$ for all $g,g'\in G$. So if a linear combination of the vectors $\pi(g)\xi$ is zero, the same combination of the vectors $F_j(g)$ is zero. As $\pi$ is irreducible, the vectors $\pi(g)\xi$ span $H_\pi$, and there is a linear map $H_\pi\to\ell^2(G/N,H_\sigma)$ that sends $\pi(g)\xi$ to $F_j(g)$ for all $g$. Its coordinate at a coset $x_0$, composed with $\pi(s(x_0))$, is a linear map $T'_j\colon H_\pi\to H_\sigma$ with

$$
T'_j\pi(g)\xi=f_j(g)\qquad(g\in G).
$$

The behaviour of $f_j$ under $N$ gives $T'_j\pi(h)=\chi'(h)\sigma(h)T'_j$ for $h\in N$. The maps $T'_1,\dots,T'_n$ are linearly independent: if $\sum_jb_jT'_j=0$, then $\sum_jb_jf_j(g)=0$ for all $g$, so $\sum_jb_jF_j(1)=0$. But the vectors $F_j(1)$ are orthogonal with $\|F_j(1)\|^2=c\neq0$, by the inner product formula and the orthonormality of the vectors $v_{ij}$. So all $b_j$ are zero.

*Removal of $\chi'$.* As $T'_1\neq0$, there is $g\in G$ with $T'_1\pi(g)\xi\neq0$. For $h\in N$ let $\kappa(h)=ghg^{-1}\in N$. The operator $R=T'_1\pi(g)U$ on $H_\sigma$ satisfies

$$
R\sigma(h)=T'_1\pi(g)\pi(h)U=T'_1\pi(\kappa(h))\pi(g)U=\chi'(\kappa(h))\,\sigma(\kappa(h))R .
$$

So the kernel of $R$ is invariant under $\sigma$. It does not contain $\zeta$, and hence it is zero, because $\sigma$ is irreducible. So $R$ is invertible. Let $T_j=R^{-1}T'_j\pi(g)$. For $h\in N$,

$$
T_j\pi(h)=R^{-1}T'_j\pi(\kappa(h))\pi(g)=R^{-1}\chi'(\kappa(h))\,\sigma(\kappa(h))T'_j\pi(g)=\sigma(h)T_j .
$$

So $T_1,\dots,T_n$ belong to $\operatorname{Hom}_N(\pi|_N,\sigma)$, and they are linearly independent because the $T'_j$ are.
:::

(sec-akm-commutators)=
## Commutators in Moore groups

It remains to see that Moore groups satisfy the finiteness condition of [](#sec-akm-generic). By {prf:ref}`lem-fmr-fc-subgroup-open` the subgroup $G_{\mathrm{FC}}$ of a Moore group $G$ is open and of finite index. Robertson's theorem says that some subgroup of finite index has a relatively compact commutator subgroup, and we have to pass from this subgroup to $G_{\mathrm{FC}}$.

:::{prf:lemma} Schur
:label: lem-akm-schur

If the centre of a group $\Gamma$ has finite index, then the commutator subgroup $[\Gamma,\Gamma]$ is finite.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Topology.StructuralSupport.finite_commutator_of_center_finiteIndex`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Toolkit/Staging/PedersenFellMooreRanksAThmRobertson/CompactDerivedFiniteExtension.lean#L22-L47).
:::

:::{prf:proof}

Let $Z$ be the centre and $n$ its index. The commutator of two elements depends only on their cosets of $Z$, so $[\Gamma,\Gamma]$ is finitely generated. So is its subgroup $Z\cap[\Gamma,\Gamma]$ of finite index, which is abelian. The transfer homomorphism $\Gamma\to Z$ is $g\mapsto g^n$. Its values are in an abelian group, so $g^n=1$ for $g\in[\Gamma,\Gamma]$. A finitely generated abelian group of finite exponent is finite. So $Z\cap[\Gamma,\Gamma]$ is finite, and $[\Gamma,\Gamma]$ is finite too.
:::

:::{prf:proposition} Commutators and extensions of finite index
:label: prop-akm-commutators-extension

Let $\Gamma$ be a Hausdorff topological group in which every conjugacy class has compact closure, and let $L$ be a closed normal subgroup of finite index such that $\overline{[L,L]}$ is compact. Then $\overline{[\Gamma,\Gamma]}$ is compact.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Topology.StructuralSupport.compact_derived_of_closed_normal_abelian_finiteIndex_fc`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Toolkit/Staging/PedersenFellMooreRanksAThmRobertson/CompactDerivedFiniteExtension.lean#L86-L168); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Topology.StructuralSupport.compact_derived_of_closed_normal_compactDerived_finiteIndex_fc`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Toolkit/Staging/PedersenFellMooreRanksAThmRobertson/CompactDerivedFiniteExtension.lean#L206-L251).
:::

:::{prf:proof}

If $C$ is a compact normal subgroup of $\Gamma$, the quotient map $\Gamma\to\Gamma/C$ is closed and has compact fibres. So preimages of compact sets are compact, and it suffices to prove the claim for $\Gamma/C$. Taking $C=\overline{[L,L]}$, we may assume that $L$ is abelian.

Let $r_1,\dots,r_m$ be representatives of the cosets of $L$, and $[h,r]=hrh^{-1}r^{-1}$. For $h,h'\in L$ the elements $h'$ and $r_ih^{-1}r_i^{-1}$ of the abelian group $L$ commute, and it follows that $h\mapsto[h,r_i]$ is a homomorphism from $L$ to $L$. Its image is contained in $\{gr_ig^{-1}r_i^{-1}:g\in\Gamma\}$, so the closure $K_i$ of the image is a compact subgroup of $L$. The product $K=K_1\cdots K_m$ is a compact subgroup of $L$. It is normal in $\Gamma$: if $gr_ig^{-1}=r_jh'$ with $h'\in L$, then

$$
g[h,r_i]g^{-1}=[ghg^{-1},r_jh']=[ghg^{-1},r_j]\qquad(h\in L),
$$

because $h'$ commutes with $L$. In $\Gamma/K$ the image of $L$ commutes with the images of $r_1,\dots,r_m$ and with itself, so it is contained in the centre, which therefore has finite index. By {prf:ref}`lem-akm-schur` the commutator subgroup of $\Gamma/K$ is finite. So $[\Gamma,\Gamma]$ is contained in finitely many cosets of the compact group $K$.
:::

:::{prf:proposition} Commutators in $G_{\mathrm{FC}}$
:label: prop-akm-moore-commutators

If $G$ is a Moore group, then $\overline{[G_{\mathrm{FC}},G_{\mathrm{FC}}]}$ is compact.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Topology.hasCompactCommutator_relativelyCompactConjugacySubgroup_of_isMoore`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Toolkit/Staging/PedersenFellMooreRanksAThmRobertson/MooreGroups.lean#L415-L446).
:::

:::{prf:proof}

By Robertson's theorem ({prf:ref}`thm-fmr-robertson`) there is a characteristic subgroup $H$ of finite index in $G$ whose commutator subgroup has compact closure. Let $L$ be the closure of $H$, a closed normal subgroup of finite index, and hence an open one. As $[L,L]$ is contained in the closure of $[H,H]$, the group $\overline{[L,L]}$ is compact. If $x\in L$, then $yxy^{-1}=[y,x]x\in\overline{[L,L]}x$ for all $y\in L$. Since $G$ is a union of finitely many cosets $r_iL$, the conjugacy class of $x$ in $G$ is contained in the union of the compact sets $r_i\overline{[L,L]}xr_i^{-1}$. So $L\subseteq G_{\mathrm{FC}}$. In particular $G_{\mathrm{FC}}$ is open, hence closed, and the conjugacy classes of the group $G_{\mathrm{FC}}$ have compact closure in it. {prf:ref}`prop-akm-commutators-extension` applies to $\Gamma=G_{\mathrm{FC}}$ and $L$.
:::

(sec-akm-formula)=
## The formula

:::{prf:lemma} Orthonormal intertwining operators
:label: lem-akm-orthonormal

Let $\pi$ and $\rho$ be finite-dimensional unitary representations of a topological group $G$, $\pi$ irreducible, $m=\dim\operatorname{Hom}_G(\pi,\rho)$ and $\xi\in H_\pi$ a unit vector. There are isometries $T_1,\dots,T_m\in\operatorname{Hom}_G(\pi,\rho)$ such that the vectors $T_1\xi,\dots,T_m\xi$ are orthonormal.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_orthonormal_intertwiners`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/ArchboldKaniuth.lean#L55-L97).
:::

:::{prf:proof}

The vectors $\pi(g)\xi$ span $H_\pi$, so the linear map $T\mapsto T\xi$ from $\operatorname{Hom}_G(\pi,\rho)$ to $H_\rho$ is injective. Let $T_1\xi,\dots,T_m\xi$ be an orthonormal basis of its image. By Schur's lemma $T_j^*T_j$ is a scalar, and the scalar is $\|T_j\xi\|^2=1$.
:::

:::{prf:proposition} Lower bound
:label: prop-akm-lower-bound

Suppose that $G$ satisfies the finiteness condition, and let $\pi$ and $\sigma$ be finite-dimensional irreducible unitary representations of $G$ and of $N$. Then $\dim\operatorname{Hom}_G(\pi,\operatorname{Ind}\sigma)\leq M_U(\pi)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.multiplicity_le_upperMultiplicity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/ArchboldKaniuth.lean#L180-L270).
:::

:::{prf:proof}

Let $\rho=\operatorname{Ind}\sigma$ and $m=\dim\operatorname{Hom}_G(\pi,\rho)$. We may assume that $m\geq1$. Let $\xi\in H_\pi$ be a unit vector, $\varphi=\omega_{\pi,\xi}$, and let $T_1,\dots,T_m$ be as in {prf:ref}`lem-akm-orthonormal`. We verify the condition of {prf:ref}`prop-upm-working-form`(a) for $n=m$. Let $(F,\tau)$ be a test on $C^*(G)$ and $V$ an open neighbourhood of $[\pi]$ in $\widehat{C^*(G)}$. For $\chi\in\widehat N$ let $\rho_\chi=\operatorname{Ind}(\sigma\otimes\chi)$, a representation on the space of $\rho$.

By {prf:ref}`thm-prm-ideals-open-sets`(b) there is a closed ideal $J$ of $C^*(G)$ such that $V$ consists of the classes of the irreducible representations that do not vanish on $J$. Choose $a\in J$ and $w\in H_\pi$ with $\pi(a)w\neq0$. Then $\rho(a)T_1w=T_1\pi(a)w\neq0$. By {prf:ref}`prop-akm-induced-continuity`, for all $\chi$ in a neighbourhood of the trivial character we have $\rho_\chi(a)\neq0$ and $\|\rho_\chi(b)-\rho(b)\|<\tau$ for $b\in F$. By {prf:ref}`thm-akm-generic-twist`, applied to the elements $s(x')^{-1}s(x)$ with $x\neq x'$ in $G/N$, this neighbourhood contains a character $\chi$ such that $\sigma\otimes\chi$ satisfies the hypothesis of Mackey's criterion. So $\rho_\chi$ is irreducible by {prf:ref}`prop-akm-mackey`, and $[\rho_\chi]\in V$ since $\rho_\chi(a)\neq0$. The vectors $T_1\xi,\dots,T_m\xi$ are orthonormal, and for $b\in F$

$$
|\varphi(b)-\omega_{\rho_\chi,T_j\xi}(b)|=|\langle T_j\pi(b)\xi,T_j\xi\rangle-\langle\rho_\chi(b)T_j\xi,T_j\xi\rangle|=|\langle(\rho(b)-\rho_\chi(b))T_j\xi,T_j\xi\rangle|<\tau .
$$

So $M_U(\pi)=M_U(\varphi)\geq m$.
:::

:::{prf:proposition} Upper bound
:label: prop-akm-upper-bound

Let $G$ be a Moore group that satisfies the finiteness condition, $\pi$ an irreducible unitary representation of $G$ and $\sigma$ an irreducible subrepresentation of $\pi|_N$. Then $M_U(\pi)\leq\dim\operatorname{Hom}_G(\pi,\operatorname{Ind}\sigma)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.upperMultiplicity_le_multiplicity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/ArchboldKaniuth.lean#L279-L360).
:::

:::{prf:proof}

Let $U\colon H_\sigma\to H_\pi$ be an isometry in $\operatorname{Hom}_N(\sigma,\pi|_N)$, $\zeta\in H_\sigma$ a unit vector, $\xi=U\zeta$ and $\varphi=\omega_{\pi,\xi}$. By {prf:ref}`thm-upm-independence`, $M_U(\pi)=M_U(\varphi)$. Let $m=\dim\operatorname{Hom}_G(\pi,\operatorname{Ind}\sigma)$ and suppose that $M_U(\varphi)>m$.

Let $I$ be the set of pairs $i=(F,k)$ of a finite subset $F$ of $C^*(G)$ and $k\in\mathbb{N}$, ordered by $(F,k)\leq(F',k')$ if $F\subseteq F'$ and $k\leq k'$. By {prf:ref}`prop-upm-working-form`(b) and {prf:ref}`thm-igf-representations`, for every $i=(F,k)$ there are an irreducible unitary representation $\tau_i$ of $G$ and orthonormal vectors $v_{i0},\dots,v_{im}\in H_{\tau_i}$ with

$$
|\langle\pi(a)\xi,\xi\rangle-\langle\tau_i(a)v_{ij},v_{ij}\rangle|<\frac1{k+1}\qquad(a\in F,\ j=0,\dots,m).
$$

As $G$ is a Moore group, $\tau_i$ is finite dimensional. Let $\mathcal{U}$ be an ultrafilter on $I$ that contains the sets $\{i:i\geq i_0\}$ for all $i_0\in I$. By Raikov's theorem ({prf:ref}`thm-akm-raikov`), for every compact set $Q\subseteq G$ and every $\varepsilon>0$ the inequalities

$$
|\langle\pi(g)\xi,\xi\rangle-\langle\tau_i(g)v_{ij},v_{ij}\rangle|<\varepsilon\qquad(g\in Q,\ j=0,\dots,m)
$$

hold for $\mathcal{U}$-almost all $i$. For one-point sets $Q$ this is condition (a) of {prf:ref}`thm-akm-limit`.

The group $K=\overline{[N,N]}$ is compact. Let $\delta$ be the number of {prf:ref}`prop-akm-compact-overlap` for the representation $\sigma|_K$ and the vector $\zeta$. We have $\langle\pi(k)\xi,\xi\rangle=\langle\sigma(k)\zeta,\zeta\rangle$ for $k\in K$. So the inequalities for $Q=K$ and $\varepsilon=\delta$ show that $\operatorname{Hom}_K(\sigma|_K,\tau_i|_K)\neq0$ for $\mathcal{U}$-almost all $i$. For these $i$, {prf:ref}`prop-akm-twist-exists` gives a character $\chi_i$ of $N$ with $\operatorname{Hom}_N(\sigma\otimes\chi_i,\tau_i|_N)\neq0$. This is condition (b) of {prf:ref}`thm-akm-limit`. The theorem, for the $m+1$ vectors $v_{i0},\dots,v_{im}$, and {prf:ref}`lem-akm-frobenius` give

$$
m+1\leq\dim\operatorname{Hom}_N(\pi|_N,\sigma)\leq\dim\operatorname{Hom}_G(\pi,\operatorname{Ind}\sigma)=m ,
$$

a contradiction.
:::

:::{prf:theorem} Archbold–Kaniuth, Theorem 2.1 of {cite}`ArchboldKaniuth1999`
:label: thm-akm-formula

Let $G$ be a Moore group, $\pi$ an irreducible unitary representation of $G$ and $\sigma$ an irreducible subrepresentation of $\pi|_{G_{\mathrm{FC}}}$. Then the upper multiplicity $M_U(\pi)$ is the multiplicity of $\pi$ in the induced representation $\operatorname{Ind}_{G_{\mathrm{FC}}}^G\sigma$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.archboldKaniuthMultiplicityStatement`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/ArchboldKaniuth.lean#L376-L414); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.archboldKaniuthMultiplicityStatement_hilbert`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers/CitedMultiplicityHilbert.lean#L64-L68).
:::

:::{prf:proof}

The finiteness condition holds by {prf:ref}`lem-fmr-fc-subgroup-open` and {prf:ref}`prop-akm-moore-commutators`. The representations $\pi$ and $\sigma$ are finite dimensional because $G$ is a Moore group. {prf:ref}`prop-akm-lower-bound` and {prf:ref}`prop-akm-upper-bound` give the two inequalities.
:::

By Frobenius reciprocity ({prf:ref}`lem-fmr-frobenius-bound`), $M_U(\pi)$ is also the multiplicity of $\sigma$ in $\pi|_{G_{\mathrm{FC}}}$. In particular $M_U(\pi)\leq\dim(\pi)$. This is the bound that is used in the study of the rank functions of Moore groups ({prf:ref}`prop-fmr-fell-constraint`).

:::{prf:example}
:label: ex-akm-crystallographic

Let $F$ be a finite group that acts faithfully on $\mathbb{Z}^k$, and $G=\mathbb{Z}^k\rtimes F$. This is a Moore group by {prf:ref}`lem-fmr-semidirect-moore`. Elements of $\mathbb{Z}^k$ have finite conjugacy classes. If $f\in F$ is not the unit, then $f\cdot b\neq b$ for some $b\in\mathbb{Z}^k$, and the conjugates of $(a,f)$ by the multiples of $b$ are the elements $(a+n(b-f\cdot b),f)$, $n\in\mathbb{Z}$, which are pairwise different. So $G_{\mathrm{FC}}=\mathbb{Z}^k$. Let $\rho$ be an irreducible representation of $F$, regarded as a representation of $G$. Its restriction to $\mathbb{Z}^k$ is a multiple of the trivial character, so $M_U(\rho)=\dim(\rho)$ by {prf:ref}`thm-akm-formula`, as in the introduction. If on the other hand $\chi$ is a character of $\mathbb{Z}^k$ with trivial stabiliser in $F$, then $\pi=\operatorname{Ind}\chi$ is irreducible, its restriction to $\mathbb{Z}^k$ is the sum of $|F|$ different characters, and $M_U(\pi)=1$.
:::

% formalisation-note
Every theorem, proposition and lemma of this entry is formalised in Lean in the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/4cbfaacc03059f44491469cf17c9873f4bbe3fee/Papers/PedersenFellMooreRanks/Helpers) (commit `4cbfaac`, Lean 4.33.0 with Mathlib), in the files `CharacterAnnihilator`, `CharacterTwist`, `GenericTwist`, `InducedTwist`, `CoefficientTests`, `CompactOverlap`, `MultiplicityUpperBound`, `ArchboldKaniuth` and `CitedMultiplicityHilbert` of `Papers/PedersenFellMooreRanks/Helpers`, and, for [](#sec-akm-commutators), in `CompactDerivedFiniteExtension`, `MooreFCWitness` and `MooreGroups` of `Toolkit/Staging/PedersenFellMooreRanksAThmRobertson`; {prf:ref}`ex-akm-crystallographic` is not formalised. {prf:ref}`prop-akm-moore-commutators` and {prf:ref}`thm-akm-formula` rest on Robertson's theorem ({prf:ref}`thm-fmr-robertson`), which the formalisation assumes, as the axiom `robertsonStatement`, and does not prove. All the other results depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In Lean inner products are linear in the second variable, and induced representations are written with right cosets. In earlier versions of the formalisation of {cite}`CodenottiLupiniMilizia2026` the formula itself was an axiom ({prf:ref}`lem-fmr-archbold-kaniuth`).
