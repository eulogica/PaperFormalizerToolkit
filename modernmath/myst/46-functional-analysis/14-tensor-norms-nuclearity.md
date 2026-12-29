---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-tnn-tensor-norms-nuclearity)=
# C*-norms on tensor products and nuclear C*-algebras

The algebraic tensor product $A\odot D$ of two C*-algebras is a $*$-algebra, and it can be completed to a C*-algebra, sometimes in several ways. Takesaki proved that there is always a least C*-norm, the one that comes from faithful representations of the factors on the tensor product of the Hilbert spaces {cite}`Takesaki1964`. If $A\odot D$ has only one C*-norm, whatever $D$ is, then $A$ is called nuclear. Commutative algebras and limits of matrix algebras are nuclear. Tensor products with a nuclear algebra preserve exact sequences.

The entry proves these theorems. The arguments work with norms on $A\odot D$ itself and avoid completions. The main tool is an elementary observation: if the elements of a C*-algebra $C$ act on a $*$-algebra $R$ by operators that have adjoints with respect to the pairing $(x,y)\mapsto x^*y$, then every C*-seminorm on $R$ is contractive for the action ({prf:ref}`lem-tnn-action`). It implies that C*-norms are cross norms. With excision ({prf:ref}`thm-kte-excision`) it implies Takesaki's theorem, without a detour through pure states of the completion. A second tool is the comparison of C*-seminorms up to constants, or up to polynomial factors ({prf:ref}`lem-tnn-comparison`), which gives a combinatorial proof that commutative algebras are nuclear.

Inner products are linear in the first variable. The algebraic tensor product over $\mathbb{C}$ is written $\odot$.

This entry contains:

- [](#sec-tnn-seminorms): C*-seminorms on $*$-algebras ({prf:ref}`lem-tnn-action` and {prf:ref}`lem-tnn-comparison`, {prf:ref}`thm-tnn-unique-norm`);

- [](#sec-tnn-cross): C*-norms on tensor products are cross norms ({prf:ref}`thm-tnn-cross-norm`);

- [](#sec-tnn-least): the least C*-norm ({prf:ref}`thm-tnn-takesaki` and {prf:ref}`thm-tnn-functorial`);

- [](#sec-tnn-nuclear): nuclear C*-algebras and exact sequences ({prf:ref}`thm-tnn-exactness`);

- [](#sec-tnn-examples): commutative algebras and limits of matrix algebras ({prf:ref}`thm-tnn-commutative` and {prf:ref}`thm-tnn-matrix-limits`).

(sec-tnn-seminorms)=
## C*-seminorms

A *C*-seminorm* on a complex $*$-algebra $R$ is a seminorm $p$ with $p(xy)\leq p(x)p(y)$, $p(x^*)=p(x)$ and $p(x^*x)=p(x)^2$ ({prf:ref}`def-bgc-c-star-seminorm`). It is a *C*-norm* if $p(x)=0$ only for $x=0$. Every $x\in R$ satisfies $p\bigl((x^*x)^{2^k}\bigr)=p(x)^{2^{k+1}}$ for $k\geq0$.

:::{prf:lemma} Adjointable actions
:label: lem-tnn-action

Let $C$ be a unital C*-algebra and let $C$ act on a $*$-algebra $R$ by linear maps, so that $R$ is a unital left module over $C$, with $(cx)^*y=x^*(c^*y)$ for $c\in C$ and $x,y\in R$. Then $p(cx)\leq\|c\|\,p(x)$ for every C*-seminorm $p$ on $R$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsCStarSeminorm.apply_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Foundations/Operator/CStarSeminormAction.lean#L43-L99).
:::

:::{prf:proof}

If $u\in C$ is unitary, then $p(ux)^2=p((ux)^*(ux))=p(x^*x)=p(x)^2$. A self-adjoint element $b$ of norm at most $1$ is the mean of the unitaries $b\pm i(1-b^2)^{1/2}$, so $p(bx)\leq p(x)$, and $p(bx)\leq\|b\|\,p(x)$ for every self-adjoint $b$ by scaling. For $c\in C$ we get

$$
p(cx)^2=p(x^*(c^*cx))\leq p(x)\,p(c^*cx)\leq\|c^*c\|\,p(x)^2 .
$$
:::

:::{prf:theorem} Uniqueness of the C*-norm
:label: thm-tnn-unique-norm

Let $p$ be a C*-seminorm on a C*-algebra $A$. Then $p(a)\leq\|a\|$ for all $a\in A$. If $p$ is a norm, then $p(a)=\|a\|$ for all $a\in A$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsCStarSeminorm.le_norm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Foundations/Operator/CStarSeminormAction.lean#L191-L200); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsCStarSeminorm.eq_norm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Foundations/Operator/CStarSeminormAction.lean#L204-L224).
:::

:::{prf:proof}

The unitisation $\widetilde A$ acts on $A$ by left multiplication, and {prf:ref}`lem-tnn-action` gives $p(a)^2=p(aa^*)\leq\|a\|\,p(a^*)=\|a\|\,p(a)$. Let $p$ be a norm. By the C*-identity it suffices to consider a self-adjoint $a$. Let $0<r<\|a\|$ and put

$$
h=f(a),\quad f(t)=\max\{|t|-r,0\},\qquad k=g(a)\in\widetilde A,\quad g(t)=\frac{t}{\max\{|t|,r\}^2}.
$$

Then $h\neq0$, because $\|a\|$ or $-\|a\|$ is in the spectrum of $a$, $\|k\|\leq r^{-1}$ and $kah=h$, because $g(t)t=1$ for $|t|\geq r$. Thus $p(h)\leq r^{-1}p(ah)\leq r^{-1}p(a)p(h)$ and $p(a)\geq r$.
:::

:::{prf:lemma} Comparison up to constants
:label: lem-tnn-comparison

Let $p$ and $q$ be C*-seminorms on a $*$-algebra $R$.

- (a) Let $S\subseteq R$ be closed under products and adjoints. If there is a constant $C$ with $q\leq Cp$ on $S$, then $q\leq p$ on $S$.

- (b) Let $x\in R$. If there is a constant $C$ with $q\bigl((x^*x)^{2^k}\bigr)\leq C(2^{k+1}+1)\,p\bigl((x^*x)^{2^k}\bigr)$ for all $k\geq0$, then $q(x)\leq p(x)$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsCStarSeminorm.le_of_le_mul`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Staging/CStarTensorNorms/SubspaceNorm.lean#L71-L82); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsCStarSeminorm.le_of_growth`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Staging/CStarTensorNorms/SubspaceNorm.lean#L54-L66).
:::

:::{prf:proof}

In (b), $q(x)^m\leq C(m+1)p(x)^m$ for $m=2^{k+1}$. Take $m$-th roots and let $k\to\infty$. Part (a) follows, because the powers of $x^*x$ belong to $S$ if $x$ does.
:::

(sec-tnn-cross)=
## Cross norms

Let $A$ and $D$ be C*-algebras. The unitisations of $A$ and $D$ act on $A\odot D$ by $c(a\otimes d)=ca\otimes d$ and $c'(a\otimes d)=a\otimes c'd$. Both actions satisfy the hypothesis of {prf:ref}`lem-tnn-action`.

:::{prf:theorem} C*-norms are cross norms
:label: thm-tnn-cross-norm

Let $p$ be a C*-seminorm on $A\odot D$. Then $p(a\otimes d)\leq\|a\|\,\|d\|$ for $a\in A$ and $d\in D$. If $p$ is a norm, then $p(a\otimes d)=\|a\|\,\|d\|$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsCStarSeminorm.tmul_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Foundations/Operator/CStarCrossNorm.lean#L99-L114); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsCStarSeminorm.tmul_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Foundations/Operator/CStarCrossNorm.lean#L118-L177).
:::

:::{prf:proof}

{prf:ref}`lem-tnn-action`, applied to both actions, yields $p(a\otimes d)^2=p((a\otimes d)(a\otimes d)^*)\leq\|a\|\,\|d\|\,p(a\otimes d)$. Let $p$ be a norm. By the C*-identity we may assume that $a$ and $d$ are self-adjoint and not zero. For $0<r<\|a\|$ and $0<s<\|d\|$ choose $h$, $k$ for $a$ and $h'$, $k'$ for $d$ as in the proof of {prf:ref}`thm-tnn-unique-norm`. Then $h\otimes h'\neq0$, and $h\otimes h'$ results from $(a\otimes d)(h\otimes h')$ by the actions of $k$ and $k'$. So $p(h\otimes h')\leq r^{-1}s^{-1}p(a\otimes d)\,p(h\otimes h')$ and $p(a\otimes d)\geq rs$.
:::

A C*-seminorm on $A\odot D$ is therefore determined by its values on $A_0\odot D_0$ for dense subspaces $A_0\subseteq A$ and $D_0\subseteq D$: every element $\sum_ia_i\otimes d_i$ is approximated by such elements uniformly for all C*-seminorms.

(sec-tnn-least)=
## The least C*-norm

Let $\pi$ and $\rho$ be representations of $A$ and $D$ on Hilbert spaces $H$ and $K$. The algebra $A\odot D$ acts on the pre-Hilbert space $H\odot K$ by bounded operators $(\pi\otimes\rho)(a\otimes d)=\pi(a)\otimes\rho(d)$.

:::{prf:definition} Spatial seminorm
:label: def-tnn-spatial

The *spatial seminorm* of $\pi$ and $\rho$ is the C*-seminorm $\|z\|_{\pi,\rho}=\|(\pi\otimes\rho)(z)\|$ on $A\odot D$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.spatialSeminorm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Foundations/Operator/SpatialTensorNorm.lean#L128-L137); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.isCStarSeminorm_spatialSeminorm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Foundations/Operator/SpatialTensorNorm.lean#L144-L151); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.spatialNorm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Foundations/Operator/SpatialTensorNorm.lean#L209-L213).
:::

If $\pi$ and $\rho$ are faithful, then it is a norm. For let $z=\sum_ia_i\otimes d_i$ with linearly independent $d_i$ and $(\pi\otimes\rho)(z)=0$. For $\xi,\xi'\in H$ we get $\sum_i\langle\pi(a_i)\xi,\xi'\rangle\rho(d_i)=0$, so all $\langle\pi(a_i)\xi,\xi'\rangle$ vanish, and $a_i=0$. Faithful representations exist by the theorem of Gelfand and Naimark: the direct sum of the cyclic representations of all states is faithful.

:::{prf:lemma} Domination of the spatial seminorm
:label: lem-tnn-domination

Let $p$ be a C*-seminorm on $A\odot D$. If for every $\zeta\in H\odot K$ there is a constant $C_\zeta$ with $|\langle(\pi\otimes\rho)(z)\zeta,\zeta\rangle|\leq C_\zeta\,p(z)$ for all $z\in A\odot D$, then $\|z\|_{\pi,\rho}\leq p(z)$ for all $z\in A\odot D$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.spatialSeminorm_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Foundations/Operator/SpatialTensorNorm.lean#L235-L286).
:::

:::{prf:proof}

Let $T=(\pi\otimes\rho)(z^*z)$ and $\|\zeta\|=1$. The Cauchy–Schwarz inequality gives $\langle T\zeta,\zeta\rangle^2\leq\|T\zeta\|^2=\langle T^2\zeta,\zeta\rangle$, and by induction

$$
\|(\pi\otimes\rho)(z)\zeta\|^{2^{k+1}}=\langle T\zeta,\zeta\rangle^{2^k}\leq\langle T^{2^k}\zeta,\zeta\rangle\leq C_\zeta\,p\bigl((z^*z)^{2^k}\bigr)=C_\zeta\,p(z)^{2^{k+1}} .
$$

Take roots and let $k\to\infty$.
:::

:::{prf:lemma} Excision in norm
:label: lem-tnn-excision

Let $\rho$ be an irreducible representation of $A$ on $H$, $\xi\in H$ a unit vector and $\varphi(x)=\langle\rho(x)\xi,\xi\rangle$. For every finite set $F\subseteq A$ and $\varepsilon>0$ there is a self-adjoint $e\in A$ with $\|e\|=1$ and $\|exe-\varphi(x)e^2\|\leq\varepsilon$ for all $x\in F$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.exists_norm_excision`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Staging/CStarTensorNorms/NormExcision.lean#L211-L222).
:::

:::{prf:proof}

Choose $b$ as in {prf:ref}`thm-kte-excision` for $F$ and $\varepsilon/2$, and let $e=\|b^*b\|^{-1}b^*b$. Let $\sigma$ be a representation of $A$ and $\eta$ a vector. The vector $w=\sigma(e)\eta$ is in the range of $\sigma(b^*b)$, so $|\langle\sigma(x)w,w\rangle-\varphi(x)\|w\|^2|\leq\frac\varepsilon2\|w\|^2\leq\frac\varepsilon2\|\eta\|^2$ for $x\in F$. In other words $|\langle\sigma(t)\eta,\eta\rangle|\leq\frac\varepsilon2\|\eta\|^2$ for $t=exe-\varphi(x)e^2$. An operator whose numerical radius is at most $\frac\varepsilon2$ has norm at most $\varepsilon$. With $\sigma$ faithful we obtain $\|t\|\leq\varepsilon$.
:::

:::{prf:theorem} Takesaki {{cite}`Takesaki1964`, (Theorem 6.4.18 of {cite}`Murphy1990`)}
:label: thm-tnn-takesaki

Let $p$ be a C*-norm on $A\odot D$, and let $\pi$ and $\rho$ be representations of $A$ and $D$. Then $\|z\|_{\pi,\rho}\leq p(z)$ for all $z\in A\odot D$. Consequently the spatial norm of a pair of faithful representations does not depend on the pair, and it is the least C*-norm on $A\odot D$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.IsCStarTensorNorm.spatialSeminorm_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Staging/CStarTensorNorms/LeastNorm.lean#L419-L423); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.isLeast_spatialNorm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Staging/CStarTensorNorms/LeastNorm.lean#L427-L431); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.murphy1990_theorem_6_4_18_exists_least_cstar_tensor_norm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/PublishedSpatialTensorNorm.lean#L17-L20).
:::

:::{prf:proof}

Let first $\pi$ and $\rho$ be irreducible, $\xi$ and $\eta$ unit vectors, and $\varphi$ and $\psi$ their vector functionals. Let $z=\sum_ia_i\otimes d_i$ and $\varepsilon>0$. By {prf:ref}`lem-tnn-excision` there are self-adjoint elements $e\in A$ and $f\in D$ of norm $1$ with $\|ea_ie-\varphi(a_i)e^2\|\leq\varepsilon$ and $\|fd_if-\psi(d_i)f^2\|\leq\varepsilon$ for all $i$. Since $p$ is a cross norm,

$$
p\Bigl((e\otimes f)z(e\otimes f)-\sum_i\varphi(a_i)\psi(d_i)\,e^2\otimes f^2\Bigr)\leq\varepsilon\sum_i\bigl(\|d_i\|+|\varphi(a_i)|\bigr).
$$

Now $p(e\otimes f)=1=p(e^2\otimes f^2)$ by {prf:ref}`thm-tnn-cross-norm`. Let $\varepsilon\to0$ to obtain $|(\varphi\otimes\psi)(z)|\leq p(z)$.

This inequality holds for all quasi-states $\varphi$ and $\psi$. To see this fix $z$ and a pure state $\psi$. The number $(\varphi\otimes\psi)(z)$ is the value of $\varphi$ at the element $\sum_i\psi(d_i)a_i$ of $A$. By the Krein–Milman theorem the quasi-states are weak* limits of convex combinations of the extreme points of $Q(A)$, which are $0$ and the pure states, and pure states are vector states of irreducible representations ({prf:ref}`thm-prm-pure-states`). So the bound extends to all quasi-states $\varphi$, and in the same way to all $\psi$.

For arbitrary representations $\pi$ and $\rho$ the set of all $(u,v)$ for which $z\mapsto\langle(\pi\otimes\rho)(z)u,v\rangle$ is bounded by a multiple of $p$ contains $(\xi\otimes\eta,\xi\otimes\eta)$ for $\xi\in H$ and $\eta\in K$. By polarisation, first in $\xi$ and then in $\eta$, it contains $(\xi\otimes\eta,\xi'\otimes\eta')$, and hence all pairs $(u,v)$ of vectors in $H\odot K$. {prf:ref}`lem-tnn-domination` applies.
:::

The least C*-norm is written $\|z\|_{\min}$, and the completion of $A\odot D$ for it is the *spatial tensor product* $A\otimes_{\min}D$. It is isomorphic to the norm closure of $(\pi\otimes\rho)(A\odot D)$ on the Hilbert space $H\otimes K$, for faithful $\pi$ and $\rho$.

:::{prf:theorem} Functoriality of the least norm, Theorem 6.5.1 of {cite}`Murphy1990`
:label: thm-tnn-functorial

Let $\varphi\colon A\to A'$ and $\psi\colon D\to D'$ be $*$-homomorphisms. Then $\|(\varphi\otimes\psi)(z)\|_{\min}\leq\|z\|_{\min}$ for $z\in A\odot D$, with equality if $\varphi$ and $\psi$ are injective.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.IsLeastCStarTensorNorm.map_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Staging/CStarTensorNorms/LeastNorm.lean#L535-L549); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.IsLeastCStarTensorNorm.map_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Staging/CStarTensorNorms/Exactness.lean#L66-L70).
:::

:::{prf:proof}

Let $\pi'$ and $\rho'$ be faithful representations of $A'$ and $D'$. The left-hand side is the spatial seminorm of $\pi'\varphi$ and $\rho'\psi$, so it is at most $\|z\|_{\min}$ by {prf:ref}`thm-tnn-takesaki`. If $\varphi$ and $\psi$ are injective, then so is $\varphi\otimes\psi$, and the left-hand side is a C*-norm on $A\odot D$.
:::

(sec-tnn-nuclear)=
## Nuclear C*-algebras and exact sequences

:::{prf:definition} Nuclear C*-algebras
:label: def-tnn-nuclear

A C*-algebra $A$ is *nuclear* if for every C*-algebra $D$ there is only one C*-norm on $A\odot D$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.HasUniqueCStarTensorNorm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Foundations/Operator/NuclearTensorNorm.lean#L34-L36).
:::

Choi, Effros and Kirchberg proved that $A$ is nuclear if and only if the identity map of $A$ is approximated on finite sets by completely positive contractions that factor through matrix algebras, see {prf:ref}`thm-cpa-equivalence`.

:::{prf:lemma} Quotient seminorms
:label: lem-tnn-quotient

Let $I$ be a closed ideal of $D$, $q\colon D\to D/I$ the quotient map and $p$ a C*-seminorm on $A\odot D$. Then

$$
\widehat p(y)=\inf\{p(x):x\in A\odot D,\ (\mathrm{id}\otimes q)(x)=y\}\qquad(y\in A\odot(D/I))
$$

is a C*-seminorm on $A\odot(D/I)$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.isCStarSeminorm_tensorQuotient`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Staging/CStarTensorNorms/QuotientNorm.lean#L231-L319).
:::

:::{prf:proof}

Only $\widehat p(y)^2\leq\widehat p(yy^*)$ needs a proof, the other properties being immediate. The kernel of $\mathrm{id}\otimes q$ is $A\odot I$. Let $x$ be a preimage of $y$ and $\varepsilon>0$. There is $w\in A\odot I$ with $p(xx^*+w)\leq\widehat p(yy^*)+\varepsilon$. For $u\in I$ with $0\leq u\leq1$ let $x_u=(1\otimes(1-u))x$, by which we mean the action of $1-u\in\widetilde D$. It is another preimage of $y$. By {prf:ref}`lem-tnn-action`

$$
\widehat p(y)^2\leq p(x_u)^2=p\bigl((1\otimes(1-u))xx^*(1\otimes(1-u))\bigr)\leq p(xx^*+w)+p\bigl((1\otimes(1-u))w\bigr).
$$

Write $w=\sum_ia_i\otimes c_i$ with $c_i\in I$. The last term is at most $\sum_i\|a_i\|\,\|c_i-uc_i\|$ by {prf:ref}`thm-tnn-cross-norm`, and it is less than $\varepsilon$ for some $u$ in an approximate unit of $I$.
:::

:::{prf:theorem} Nuclear algebras are exact, Theorem 6.5.2 of {cite}`Murphy1990`
:label: thm-tnn-exactness

Let $I$ be a closed ideal of a C*-algebra $D$ with quotient map $q\colon D\to D/I$, and let $A$ be a C*-algebra such that $A\odot(D/I)$ has only one C*-norm; this is the case if $A$ is nuclear. Then the sequence

$$
0\longrightarrow A\otimes_{\min}I\longrightarrow A\otimes_{\min}D\longrightarrow A\otimes_{\min}(D/I)\longrightarrow0
$$

is exact.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.murphy1990_theorem_6_5_2_exact_of_nuclear`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Papers/DixmierSpectra260926319v2/Certificate/PublishedExactnessInputs.lean#L30-L62); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.exists_lift_lt`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Staging/CStarTensorNorms/Exactness.lean#L82-L107); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.completion_shortExact`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Staging/CStarTensorNorms/Exactness.lean#L168-L178).
:::

:::{prf:proof}

The first map is isometric and the second contractive on the algebraic tensor products by {prf:ref}`thm-tnn-functorial`. Let $\widehat p$ be the quotient seminorm of $p=\|\cdot\|_{\min}$ on $A\odot D$. It dominates $\|\cdot\|_{\min}$ on $A\odot(D/I)$, so it is a C*-norm by {prf:ref}`lem-tnn-quotient`, and by assumption it is equal to $\|\cdot\|_{\min}$. Thus every $y\in A\odot(D/I)$ with $\|y\|_{\min}<c$ has a preimage of norm less than $c$.

The second map is surjective, because an element of $A\otimes_{\min}(D/I)$ is the sum of a series $\sum_ny_n$ of algebraic tensors with $\sum_n\|y_n\|_{\min}<\infty$, which can be lifted term by term. Let $x\in A\otimes_{\min}D$ be in its kernel. Choose $x_n\in A\odot D$ with $x_n\to x$. The images $y_n$ of $x_n$ tend to $0$, so they have preimages $x_n'\in A\odot D$ with $x_n'\to0$. Then $x_n-x_n'\in A\odot I$, and $x_n-x_n'\to x$.
:::

(sec-tnn-examples)=
## Examples of nuclear C*-algebras

:::{prf:lemma} Convex combinations with commuting coefficients
:label: lem-tnn-words

Let $A$ be a unital commutative C*-algebra, $g_1,\dots,g_n$ positive elements of $A$ with $\sum_jg_j=1$, $D$ a C*-algebra and $p$ a C*-seminorm on $A\odot D$. If $y_1,\dots,y_n\in D$ have norm at most $M$, then $p\bigl(\sum_jg_j\otimes y_j\bigr)\leq M$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsCStarSeminorm.sum_tmul_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Staging/CStarTensorNorms/Commutative.lean#L190-L224).
:::

:::{prf:proof}

Let $t=\sum_jg_j\otimes y_j$ and $m=2^{k+1}$. The element $(t^*t)^{2^k}$ is a sum over the words $w=(w_1,\dots,w_m)$ in the letters $1,\dots,n$, with summands $g_{w_1}\cdots g_{w_m}\otimes y_w$, where $y_w$ is a product of $m$ of the elements $y_j$ and $y_j^*$, so that $\|y_w\|\leq M^m$. As the $g_j$ commute, the first factor depends only on the numbers $\kappa_j$ of occurrences of the letters $j$ in $w$. Let $W_\kappa$ be the set of words with these numbers. The part of the sum over $W_\kappa$ is $g^\kappa\otimes\sum_{w\in W_\kappa}y_w$ with $g^\kappa=\prod_jg_j^{\kappa_j}$, and by {prf:ref}`thm-tnn-cross-norm` its seminorm is at most

$$
\bigl\||W_\kappa|\,g^\kappa\bigr\|\,M^m\leq M^m,
$$

because $|W_\kappa|\,g^\kappa$ is one of the summands of the multinomial expansion of $\bigl(\sum_jg_j\bigr)^m=1$, all of which are nonnegative functions. There are at most $(m+1)^n$ possible $\kappa$. So $p(t)^m\leq(m+1)^nM^m$. Take $m$-th roots and let $k\to\infty$.
:::

:::{prf:theorem} Takesaki {{cite}`Takesaki1964`, (Theorem 6.4.15 of {cite}`Murphy1990`)}
:label: thm-tnn-commutative

Unital commutative C*-algebras are nuclear.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.hasUniqueCStarTensorNorm_of_comm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Staging/CStarTensorNorms/Commutative.lean#L409-L414).
:::

:::{prf:proof}

Let $A=C(X)$ with $X$ compact, $p$ a C*-norm on $A\odot D$, $z=\sum_ia_i\otimes d_i$ and $\delta>0$. Take a finite open cover of $X$ on whose members every $a_i$ varies by at most $\delta$, points $x_j$ in its members, and a subordinate partition of unity $(g_j)$. Then $\|a_i-\sum_ja_i(x_j)g_j\|\leq\delta$ for every $i$. Let $z_j=\sum_ia_i(x_j)d_i\in D$. By {prf:ref}`thm-tnn-cross-norm` and {prf:ref}`lem-tnn-words`

$$
p(z)\leq p\Bigl(\sum_jg_j\otimes z_j\Bigr)+\delta\sum_i\|d_i\|\leq\max_j\|z_j\|+\delta\sum_i\|d_i\| .
$$

Evaluation at $x_j$ is a $*$-homomorphism $A\to\mathbb{C}$, and $\mathbb{C}\odot D=D$ has only the norm of $D$ as a C*-norm. By {prf:ref}`thm-tnn-functorial`, $\|z_j\|\leq\|z\|_{\min}$. So $p(z)\leq\|z\|_{\min}$, and the converse inequality always holds.
:::

:::{prf:theorem} Limits of matrix algebras, Theorems 6.1.3 and 6.3.11 of {cite}`Murphy1990`
:label: thm-tnn-matrix-limits

Let $A$ be a C*-algebra.

- (a) Suppose that for every finite set $F\subseteq A$ and $\delta>0$ there is a C*-subalgebra $M\subseteq A$, isomorphic to a full matrix algebra, such that every element of $F$ has distance at most $\delta$ from $M$. Then $A$ is nuclear.

- (b) If $A$ is unital and the union of a family of C*-subalgebras that contain the unit of $A$ and are isomorphic to full matrix algebras is dense in $A$, then $0$ and $A$ are the only two-sided ideals of $A$, closed or not.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.hasUniqueCStarTensorNorm_of_matrix_approximation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Staging/CStarTensorNorms/MatrixStages.lean#L139-L194); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.eq_bot_or_eq_top_of_dense_matrix_stages`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Foundations/Operator/MatrixStagesSimple.lean#L105-L124).
:::

:::{prf:proof}

(a) Let $p$ and $q$ be C*-norms on $A\odot D$. If $M\subseteq A$ is isomorphic to the algebra of $n\times n$ matrices, then $M\odot D$ is isomorphic to the algebra of $n\times n$ matrices over $D$, which is a C*-algebra. So $p=q$ on $M\odot D$ by {prf:ref}`thm-tnn-unique-norm`. Let $z=\sum_ia_i\otimes d_i$, let $\delta>0$ and choose $M$ and $m_i\in M$ with $\|a_i-m_i\|\leq\delta$. Since $p$ and $q$ are cross norms, $p(z)$ and $q(z)$ differ from the common value of $p$ and $q$ at $\sum_im_i\otimes d_i$ by at most $\delta\sum_i\|d_i\|$.

(b) Let $I\neq A$ be a two-sided ideal, $M$ one of the subalgebras and $m\in M$. We show that $\|m-y\|\geq\|m\|$ for $y=y^*\in I$. Suppose that $\|m-y\|<\|m\|$. The number $\lambda=\|m\|^2$ is an eigenvalue of the matrix $m^*m$, so there is $e\in M$ with $e\neq0$ and $m^*me=\lambda e$. Put $s=m-y$. Since $\|s^*s\|<\lambda$, the element $\lambda-s^*s$ is invertible. But

$$
(\lambda-s^*s)e=(m^*m-s^*s)e\in I,
$$

so $e\in I$. Then $1\in I$, because the matrix algebra $M$ is simple, a contradiction. Now let $b\in I$. The self-adjoint element $b^*b\in I$ is a limit of elements $m$ of the subalgebras, and $\|m\|\leq\|m-b^*b\|$. Hence $b^*b=0$ and $b=0$.
:::

The algebra of canonical anticommutation relations is a limit of matrix algebras of sizes $2^n$, so it is simple and nuclear. In [](#sec-nex-free-groups-not-exact) we shall see a C*-algebra for which the conclusion of {prf:ref}`thm-tnn-exactness` fails.

% formalisation-note
Every theorem and lemma of this entry is proved in Lean in the PaperFormalizer toolkit ([commit `909e982`](https://github.com/eulogica/PaperFormalizerToolkit/tree/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Staging/CStarTensorNorms), Lean 4.33.0 with Mathlib), in the files `CStarSeminormAction`, `CStarCrossNorm`, `SpatialTensorNorm` and `MatrixStagesSimple` of `Toolkit/Foundations/Operator` and in the folder `Toolkit/Staging/CStarTensorNorms`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In Lean inner products are linear in the second variable, and an exact sequence of C*-algebras is given by an injective and a surjective $*$-homomorphism instead of an ideal. Nuclearity refers there to all C*-algebras $D$ of a universe. Exactness of the completed sequence is proved for a general isometric map and a general map that lifts elements without increase of the norm, and for the least norms in `murphy1990_theorem_6_5_2_exact_of_nuclear`. The proofs replace axioms of an earlier version of the formalisation of {cite}`LupiniDixmierSpectra2026`, where the results are quoted in {prf:ref}`thm-dsp-exactness-inputs`(d) and {prf:ref}`thm-dsp-matrix-limits`.
