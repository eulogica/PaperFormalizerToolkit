---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-gdi-glimm-dichotomy)=
# Glimm's dichotomy for the spectrum

The irreducible representations of a separable C*-algebra $A$ can be classified by countably many Borel conditions if $A$ is of type I, and otherwise no such classification exists. This is a theorem of Glimm {cite}`Glimm1961`. The reason for the second statement is a concrete algebra: every separable C*-algebra that is not of type I has a subquotient isomorphic to the CAR algebra, the limit of the matrix algebras $M_{2^n}(\mathbb{C})$, and the subquotient lies in $A$ in such a way that pure states of the CAR algebra extend uniquely to $A$. Farah observed that the extension is a reduction of the equivalence relations {cite}`Farah2011`. So the representations of $A$ are at least as complicated as those of the CAR algebra, and the latter are not classifiable, since eventual equality of sequences of zeros and ones reduces to their equivalence.

This entry contains complete proofs, starting from Kadison's transitivity theorem and excision. An algebra is of type I if the range of every irreducible representation contains all compact operators, as in {prf:ref}`def-lim-classes`.

This entry contains:

- [](#sec-gdi-steps): the two steps of Glimm's construction ({prf:ref}`lem-gdi-first-step` and {prf:ref}`lem-gdi-second-step`);

- [](#sec-gdi-tower): the tower of approximate matrix units ({prf:ref}`thm-gdi-tower`);

- [](#sec-gdi-subquotient): the CAR algebra as a subquotient ({prf:ref}`thm-gdi-subquotient`);

- [](#sec-gdi-lifting): extensions of pure states from a dominated subquotient ({prf:ref}`thm-gdi-lifting`);

- [](#sec-gdi-car): product states of the CAR algebra ({prf:ref}`thm-gdi-car-nonsmooth`);

- [](#sec-gdi-dichotomy): the dichotomy ({prf:ref}`thm-gdi-dichotomy`).

(sec-gdi-steps)=
## The two steps

:::{prf:definition} Local units
:label: def-gdi-local-units

Let $A$ be a unital C*-algebra. An element $y\in A$ is *under* $c\in A$ if $cy=y=yc$. For a representation $\rho$ of $A$ let $\mathcal{S}(\rho)$ be the set of all self-adjoint $c\in A$ with $\|c\|\leq1$ such that $\rho(y)\neq0$ for some $y$ under $c$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.Under`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/FlatCutoff.lean#L169-L169); Defined in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.Supports`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/FlatCutoff.lean#L206-L206); Defined in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.flat`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/FlatCutoff.lean#L73-L73); Defined in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.cut`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/FlatCutoff.lean#L79-L79).
:::

If $c$ is self-adjoint, then the elements under $c$ form a closed $*$-subalgebra $A_c$ with $A_cAA_c\subseteq A_c$. For $k\geq0$ in $A$ and $r>0$ let $F_r(k)=f(k)$ and $G_r(k)=g(k)$ with

$$
f(t)=\min(t/r,1),\qquad g(t)=\max(t-r,0).
$$

Both functions vanish at $0$, so $F_r(k)$ and $G_r(k)$ are under $c$ if $k$ is.

:::{prf:lemma} Cutoffs
:label: lem-gdi-cutoffs

Let $\rho$ be a representation of a unital C*-algebra $A$ on $H$.

- (a) If $k\geq0$ and $0<r<\|\rho(k)\|$, then $G_r(k)$ is under $F_r(k)$, $\rho(G_r(k))\neq0$ and $F_r(k)\in\mathcal{S}(\rho)$.

- (b) If $c\in\mathcal{S}(\rho)$, then there is $d\in\mathcal{S}(\rho)$ under $c$.

- (c) If $c\in\mathcal{S}(\rho)$, then there is a unit vector $\xi\in H$ with $\rho(c)\xi=\xi$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.supports_flat`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/FlatCutoff.lean#L210-L211); Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.map_cut_ne_zero`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/FlatCutoff.lean#L144-L165); Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.Supports.exists_under`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/Step.lean#L29-L39); Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.Supports.exists_fixed`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/Step.lean#L126-L134).
:::

:::{prf:proof}

(a) We have $fg=g$, and $\rho(G_r(k))=g(\rho(k))\neq0$ because $\|\rho(k)\|$ is in the spectrum of $\rho(k)$. For (b) let $y$ be under $c$ with $\rho(y)\neq0$. The element $k=yy^*$ is under $c$ and $\rho(k)\neq0$. Take $d=F_r(k)$ for some $r<\|\rho(k)\|$. For (c) let $\xi$ be a normalised nonzero vector $\rho(y)x$.
:::

:::{prf:lemma} First step
:label: lem-gdi-first-step

Let $\rho$ be an irreducible representation of a unital C*-algebra $A$ on $H$ such that $\rho(A)$ contains no compact operators except $0$. For every $c\in\mathcal{S}(\rho)$ there are $c'\in\mathcal{S}(\rho)$ and $v\in A$ under $c$ with $\|v\|\leq1$, $v^*vc'=c'$ and $c'v=0$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.exists_first_step`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/Step.lean#L198-L257).
:::

:::{prf:proof}

*An element of square zero.* Let $d\in\mathcal{S}(\rho)$ be under $c$, and let $\xi$ be a unit vector with $\rho(d)\xi=\xi$. There is a self-adjoint $a\in A$ such that $\rho(da)\xi$ is not a multiple of $\xi$. Otherwise $\rho(da)\xi\in\mathbb{C}\xi$ for all $a\in A$, and since $\rho(A)\xi=H$ by {prf:ref}`cor-kte-algebraic`, $\rho(d)$ would be a nonzero operator of rank one. Let $\lambda=\langle\rho(a)\xi,\xi\rangle\in\mathbb{R}$ and $b=dad-\lambda d^2$. Then $b$ is self-adjoint and under $c$, and

$$
\rho(b)\xi=\rho(da)\xi-\lambda\xi\neq0,\qquad\langle\rho(b)\xi,\xi\rangle=0 .
$$

Let $b=b_+-b_-$ with the positive and the negative part. If $\rho(b_-)=0$, then $\rho(b)\geq0$, and $\langle\rho(b)\xi,\xi\rangle=0$ would imply $\rho(b)\xi=0$. So $\rho(b_-)\neq0$, and $\rho(b_+)\neq0$ by the same argument for $-b$. By irreducibility there is $z\in A$ with $\rho(b_-zb_+)\neq0$. The element $x=b_-zb_+$ is under $c$, and $x^2=0$.

*The elements $v$ and $c'$.* Let $k=x^*x$ and $0<r<\|\rho(k)\|$, let $j$ be the value of the function $\max(t,r)^{-1/2}$ at $k$, and let $v=xj$. Then $v^*v=jkj=F_r(k)$, thus $\|v\|\leq1$, and $v$ is under $c$, because $k$ and $j$ commute with $c$. Let $G=G_r(k)$ and $c'=F_s(G)$ with $0<s<\|\rho(G)\|$. By {prf:ref}`lem-gdi-cutoffs`(a) $c'\in\mathcal{S}(\rho)$. We have $c'=Gh=hG$ for some $h\in A$, so $v^*vc'=F_r(k)Gh=c'$. From $kx=0$ we get $Gx=0$ and $c'v=hGxj=0$.
:::

:::{prf:lemma} Second step
:label: lem-gdi-second-step

Let $\rho$ be an irreducible representation of a unital C*-algebra $A$, $c\in\mathcal{S}(\rho)$, $F\subseteq A$ finite and $\varepsilon>0$. There is $c'\in\mathcal{S}(\rho)$ under $c$ such that for every $x\in F$ there is $\lambda\in\mathbb{C}$ with $\|c'xc'-\lambda c'^2\|\leq\varepsilon$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.exists_second_step`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/Step.lean#L262-L382).
:::

:::{prf:proof}

Let $d\in\mathcal{S}(\rho)$ be under $c$, let $\xi$ be a unit vector with $\rho(d)\xi=\xi$, and let $\varphi(x)=\langle\rho(x)\xi,\xi\rangle$. Then $\varphi(dxd)=\varphi(x)$ and $\varphi(d^2)=1$. Let $0<\delta<\frac12$. We claim that there is a self-adjoint contraction $e\in A$ with

$$
\|eye-\varphi(y)e^2\|\leq\delta\quad\text{for }y=d^2\text{ and }y=dxd,\ x\in F,\qquad\text{and}\qquad\|\rho(e^2)\|\geq1 .
$$

By {prf:ref}`thm-kte-excision` there is $q\geq0$ in $A$ with $\rho(q)\neq0$ such that $|\varphi(y)-\langle\sigma(y)w,w\rangle|<\delta/2$ for these $y$, for every representation $\sigma$ of $A$ and every unit vector $w$ in the closure of the range of $\sigma(q)$. Let $e=F_r(q)$ with $0<r<\|\rho(q)\|$ and let $\sigma$ be faithful. For every vector $x$ the vector $\sigma(e)x$ belongs to the closure of the range of $\sigma(q)$, so

$$
|\langle\sigma(eye-\varphi(y)e^2)x,x\rangle|=\bigl|\langle\sigma(y)\sigma(e)x,\sigma(e)x\rangle-\varphi(y)\|\sigma(e)x\|^2\bigr|\leq\tfrac{\delta}{2}\|x\|^2 .
$$

The norm of an operator $T$ is at most twice the supremum of $|\langle Tx,x\rangle|$ over the unit vectors $x$, which proves the first part of the claim. The second part follows from $e^2G_r(q)=G_r(q)$ and $\rho(G_r(q))\neq0$.

Let $k=(ed)^*ed=de^2d$, an element under $c$. Then

$$
\|\rho(k)\|=\|\rho(ed(ed)^*)\|=\|\rho(ed^2e)\|\geq\|\rho(e^2)\|-\delta>\tfrac12 .
$$

So $c'=F_{1/2}(k)$ is in $\mathcal{S}(\rho)$ and under $c$, and $c'=hk=kh$, where $h$ is the value of the function $\max(t,\frac12)^{-1}$ at $k$ and $\|h\|\leq2$. For $x\in F$

$$
kxk-\varphi(x)k^2=de\Bigl(\bigl(e(dxd)e-\varphi(x)e^2\bigr)-\varphi(x)\bigl(ed^2e-e^2\bigr)\Bigr)ed .
$$

Thus $\|c'xc'-\varphi(x)c'^2\|\leq4(1+|\varphi(x)|)\delta$, and this is at most $\varepsilon$ for a suitable $\delta$.
:::

(sec-gdi-tower)=
## The tower

We index the rows and columns of matrices in $M_{2^n}(\mathbb{C})$ by the words $s\in\{0,1\}^n$. The matrix $x\otimes1\in M_{2^{n+1}}(\mathbb{C})$ has the entries $x_{st}$ at $(si,ti)$ for $i\in\{0,1\}$ and $0$ at $(s0,t1)$ and $(s1,t0)$.

:::{prf:definition} Glimm's tower
:label: def-gdi-tower

Let $A$ be a unital C*-algebra, $(a_k)_{k\in\mathbb{N}}$ a sequence in $A$ and $(\varepsilon_n)_{n\in\mathbb{N}}$ a sequence of positive numbers. A *tower* for these data consists of self-adjoint contractions $c_n\neq0$ and contractions $v_n$ in $A$ for $n\in\mathbb{N}$, such that $c_{n+1}$ and $v_n$ are under $c_n$ and the elements $u_s$ for finite words $s$, defined by $u_\emptyset=1$, $u_{s0}=u_s$ and $u_{s1}=u_sv_n$ for $s\in\{0,1\}^n$, satisfy for all $n$ and $s,t\in\{0,1\}^n$

- (i) $c_nu_s^*u_tc_n=\delta_{st}c_n^2$, and

- (ii) for every $k<n$ there is $\lambda\in\mathbb{C}$ with $\|c_nu_s^*a_ku_tc_n-\lambda c_n^2\|\leq\varepsilon_n$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.IsStage`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/Tower.lean#L29-L34); Defined in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.IsTower`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/Tower.lean#L38-L45).
:::

:::{prf:theorem} Existence of towers, after Glimm, {cite}`Glimm1961`
:label: thm-gdi-tower

Let $\rho$ be an irreducible representation of a unital C*-algebra $A$ such that $\rho(A)$ contains no compact operators except $0$. For every $c\in\mathcal{S}(\rho)$, every sequence in $A$ and all positive errors $\varepsilon_n$ there is a tower with $c_0=c$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.exists_isTower`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/Tower.lean#L133-L154).
:::

:::{prf:proof}

We construct $c_n\in\mathcal{S}(\rho)$ and $v_n$ by recursion, beginning with $c_0=c$. Suppose that $c_n$ and $u_s$ for $s\in\{0,1\}^n$ are given and satisfy (i) and (ii). {prf:ref}`lem-gdi-first-step` for $c_n$ gives $v_n$ and an element $c'$. By {prf:ref}`lem-gdi-second-step` there is $c_{n+1}\in\mathcal{S}(\rho)$ under $c'$ that satisfies (ii) for the finitely many elements $u_s^*a_ku_t$ with $k\leq n$ and $s,t\in\{0,1\}^{n+1}$. As $c'$ is under $c_n$, so is $c_{n+1}$.

For (i) let $w_0=1$ and $w_1=v_n$, so that $u_{si}=u_sw_i$. We have $w_ic_{n+1}=c_nw_ic_{n+1}$. By (i) for $n$,

$$
c_{n+1}u_{si}^*u_{tj}c_{n+1}=c_{n+1}w_i^*(c_nu_s^*u_tc_n)w_jc_{n+1}=\delta_{st}\,c_{n+1}w_i^*w_jc_{n+1} .
$$

Since $v_n^*v_nc'=c'$ and $c'v_n=0$, the last product is $c_{n+1}^2$ for $i=j$ and $0$ for $i\neq j$.
:::

(sec-gdi-subquotient)=
## The CAR algebra as a subquotient

The *CAR algebra* $M_{2^\infty}$ is the limit of the algebras $M_{2^n}(\mathbb{C})$ along the embeddings $x\mapsto x\otimes1$. It is a unital C*-algebra with isometric unital $*$-homomorphisms $\iota_n\colon M_{2^n}(\mathbb{C})\to M_{2^\infty}$ that satisfy $\iota_{n+1}(x\otimes1)=\iota_n(x)$, and the union of their ranges is dense.

:::{prf:definition} Dominated subquotients
:label: def-gdi-dominated

Let $A$ and $D$ be unital C*-algebras. A *dominated subquotient* of $A$ isomorphic to $D$ is a C*-subalgebra $B\subseteq A$ that contains the unit of $A$, together with a unital $*$-homomorphism $\pi$ of $B$ onto $D$, such that for all $a\in A$ and $\delta>0$ there are $h,b\in B$ with $h=h^*$, $\|h\|\leq1$, $\pi(h)=1$ and $\|hah-b\|\leq\delta$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.IsDominatedSubquotient`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/StateLift.lean#L29-L33).
:::

:::{prf:lemma} Matrices acting on a tower
:label: lem-gdi-matrices

Consider a tower in $A$. An element $b\in A$ is said to act at the stage $n$ as the matrix $x\in M_{2^n}(\mathbb{C})$ if $bu_tc_n=\sum_sx_{st}u_sc_n$ for all $t\in\{0,1\}^n$. For $k\geq1$ let $L_k(x)=\sum_{s,t}x_{st}u_sc_n^ku_t^*$.

- (a) If $b$ acts at the stage $n$ as $x$, then $\|x\|\leq\|b\|$, and $b$ acts at the stage $n+1$ as $x\otimes1$.

- (b) The element $L_k(x)$ acts at the stage $n+1$ as $x\otimes1$.

- (c) The element $h=L_2(1)$ is a self-adjoint contraction. If $a\in A$ and $\|c_nu_s^*au_tc_n-x_{st}c_n^2\|\leq\varepsilon$ for all $s,t\in\{0,1\}^n$, then $\|hah-L_4(x)\|\leq4^n\varepsilon$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.Acts.norm_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/MatrixUnits.lean#L100-L115); Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.Acts.step`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/MatrixUnits.lean#L186-L194); Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.acts_lift`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/MatrixUnits.lean#L196-L202); Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.norm_lift_one_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/MatrixUnits.lean#L208-L261); Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.norm_compression_sub_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/MatrixUnits.lean#L266-L302).
:::

:::{prf:proof}

(a) By (i) of {prf:ref}`def-gdi-tower`, $\|\sum_tz_tu_tc_n\|=\|z\|\,\|c_n\|$ for every vector $z$ with the euclidean norm. Since $b\sum_tz_tu_tc_n=\sum_s(xz)_su_sc_n$, we get $\|xz\|\leq\|b\|\,\|z\|$. With $w_0=1$ and $w_1=v_n$ as above, $u_{ti}c_{n+1}=u_tc_nw_ic_{n+1}$, which gives $bu_{ti}c_{n+1}=\sum_sx_{st}u_{si}c_{n+1}$.

(b) If $c_nw=w$, then $c_n^ku_r^*u_tw=c_n^{k-1}(c_nu_r^*u_tc_n)w=\delta_{rt}w$, thus $L_k(x)u_tw=\sum_sx_{st}u_sw$. Apply this to $w=w_ic_{n+1}$.

(c) Let $V$ be the row with the entries $u_sc_n$. Then $h=VV^*$, and $V^*V$ is the diagonal matrix with the entries $c_n^2$ by (i). So $\|h\|\leq1$. Moreover

$$
hah=\sum_{s,t}u_sc_n\bigl(c_nu_s^*au_tc_n\bigr)c_nu_t^* .
$$

Each of the $4^n$ terms changes by at most $\varepsilon$ if the bracket is replaced by $x_{st}c_n^2$, and the result is $L_4(x)$.
:::

:::{prf:theorem} The CAR algebra as a subquotient, after Glimm, {cite}`Glimm1961`
:label: thm-gdi-subquotient

Let $A$ be a separable unital C*-algebra and $\rho$ an irreducible representation of $A$ such that $\rho(A)$ contains no compact operators except $0$. For every $c\in\mathcal{S}(\rho)$ there is a dominated subquotient $\pi\colon B\to M_{2^\infty}$ of $A$ with $c^2\in B$ and $\pi(c^2)=1$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.exists_dominatedSubquotient_CAR`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CARSubquotientReduction.lean#L128-L149); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Toolkit.Staging.GlimmTower.exists_subquotient`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/Subquotient.lean#L133-L201).
:::

:::{prf:proof}

Take a tower with $c_0=c$ for a dense sequence $(a_k)$ in $A$ and $\varepsilon_n=8^{-n}$. Let $B_0$ be the set of all $b\in A$ such that, for some $n$ and $x\in M_{2^n}(\mathbb{C})$, $b$ acts at the stage $n$ as $x$ and $b^*$ acts as $x^*$. By {prf:ref}`lem-gdi-matrices`(a) the element $\iota_n(x)$ depends only on $b$. So $B_0$ is a $*$-subalgebra with $1\in B_0$, and $b\mapsto\iota_n(x)$ is a contractive $*$-homomorphism, which extends to a $*$-homomorphism $\pi$ on the closure $B$ of $B_0$. By part (b), and since $L_k(x)^*=L_k(x^*)$, we have $L_k(x)\in B$ and $\pi(L_k(x))=\iota_n(x)$. In particular $\pi(B)$ is dense. It is closed, being the range of a $*$-homomorphism, so $\pi$ is onto.

Let $h_n$ be the element $L_2(1)$ of the stage $n$. Then $\pi(h_n)=1$. For $a\in A$ and $\delta>0$ choose $k$ with $\|a-a_k\|\leq\delta/2$ and $n>k$ with $4^n\varepsilon_n\leq\delta/2$. By (ii) of {prf:ref}`def-gdi-tower` and {prf:ref}`lem-gdi-matrices`(c) there is a matrix $x$ with $\|h_na_kh_n-L_4(x)\|\leq\delta/2$, and $\|h_nah_n-L_4(x)\|\leq\delta$. Finally, $h_0=c^2$.
:::

(sec-gdi-lifting)=
## Extension of pure states

:::{prf:theorem} Extension from a dominated subquotient
:label: thm-gdi-lifting

Let $\pi\colon B\to D$ be a dominated subquotient of a unital C*-algebra $A$. For every state $\varphi$ of $D$ there is exactly one state $\widetilde\varphi$ of $A$ with $\widetilde\varphi(b)=\varphi(\pi(b))$ for $b\in B$.

- (a) The map $\varphi\mapsto\widetilde\varphi$ is continuous for the weak* topologies.

- (b) If $\varphi$ is pure, then $\widetilde\varphi$ is pure.

- (c) Two pure states $\varphi$ and $\psi$ of $D$ have unitarily equivalent Gelfand–Naimark–Segal representations if and only if this is true for $\widetilde\varphi$ and $\widetilde\psi$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.exists_continuous_pureState_lift`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CARSubquotientReduction.lean#L89-L122); Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.IsDominatedSubquotient.exists_lift`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/StateLift.lean#L71-L83); Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.IsDominatedSubquotient.lift_unique`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/StateLift.lean#L62-L68); Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.IsDominatedSubquotient.isPureState_lift`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/StateLift.lean#L113-L147); Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.IsDominatedSubquotient.exists_conj`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/StateLift.lean#L170-L194); Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.GlimmTower.IsDominatedSubquotient.exists_vector`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower/StateLift.lean#L198-L286).
:::

:::{prf:proof}

*Existence, uniqueness and (a).* A norm preserving extension of $\varphi\circ\pi$ to $A$ is a state, because its value at $1$ is $1$. Let $f$ be any state that extends $\varphi\circ\pi$, and $h\in B$ a self-adjoint contraction with $\pi(h)=1$. Then $f((1-h)^2)=\varphi(0)=0$, and $f(a)=f(hah)$ for all $a\in A$ by the Cauchy–Schwarz inequality. If $b\in B$ and $\|hah-b\|\leq\delta$, then

$$
|f(a)-\varphi(\pi(b))|\leq\delta .
$$

Here $b$ depends on $a$ and $\delta$ and not on $\varphi$ or $f$. This shows that $f$ is unique and that $\varphi\mapsto\widetilde\varphi(a)$ is a uniform limit of continuous functions.

(b) Let $\widetilde\varphi=sf_1+tf_2$ with states $f_i$ and $s,t>0$, $s+t=1$. For $b\in\ker\pi$ we have $0\leq sf_1(b^*b)\leq\widetilde\varphi(b^*b)=0$, thus $f_1(b)=0$. So the restrictions of $f_1$ and $f_2$ to $B$ are of the form $\varphi_i\circ\pi$ with states $\varphi_i$ of $D$, and $\varphi=s\varphi_1+t\varphi_2$. As $\varphi$ is pure, $\varphi_1=\varphi_2=\varphi$, and $f_1=f_2=\widetilde\varphi$ by uniqueness.

(c) Pure states $\varphi$ and $\psi$ of a unital C*-algebra are equivalent if and only if there is an element $c$ with $\varphi(d)=\psi(c^*dc)$ for all $d$. Indeed, let $\zeta$ be the cyclic vector for $\psi$ in its representation $\sigma$. If the representations are equivalent, then $\varphi$ is the vector functional of a unit vector in the space of $\sigma$, which has the form $\sigma(c)\zeta$ by {prf:ref}`cor-kte-algebraic`. Conversely, if $\varphi=\psi(c^*\,\cdot\,c)$, then $\varphi$ is the vector functional of $\sigma(c)\zeta$, and {prf:ref}`thm-prm-pure-states`(c) applies.

Let $\varphi=\psi(c^*\,\cdot\,c)$ with $c\in D$, and choose $w\in B$ with $\pi(w)=c$. The positive functional $a\mapsto\widetilde\psi(w^*aw)$ has the value $\psi(c^*c)=1$ at $1$ and extends $\varphi\circ\pi$. So it is equal to $\widetilde\varphi$, and $\widetilde\varphi$ is equivalent to $\widetilde\psi$.

Now let $\widetilde\varphi=\widetilde\psi(c^*\,\cdot\,c)$ with $c\in A$. Let $\widetilde\sigma$ be the representation for $\widetilde\psi$ with the cyclic vector $\zeta$, and $\eta=\widetilde\sigma(c)\zeta$. If $h\in B$ is a self-adjoint contraction with $\pi(h)=1$, then $\widetilde\psi(h)=\widetilde\varphi(h)=1$ and hence $\widetilde\sigma(h)\zeta=\zeta$ and $\widetilde\sigma(h)\eta=\eta$. Choose such $h_n$ and elements $b_n\in B$ with $\|h_nch_n-b_n\|\leq1/n$. Then

$$
\|\eta-\widetilde\sigma(b_n)\zeta\|=\|\widetilde\sigma(h_nch_n-b_n)\zeta\|\leq1/n .
$$

Let $\sigma$ be the representation for $\psi$ and $\zeta'$ its cyclic vector. For $b\in B$ we have $\|\sigma(\pi(b))\zeta'\|^2=\psi(\pi(b^*b))=\|\widetilde\sigma(b)\zeta\|^2$. Therefore $\sigma(\pi(b_n))\zeta'$ is a Cauchy sequence. Its limit $\eta'$ satisfies

$$
\langle\sigma(\pi(b))\eta',\eta'\rangle=\lim_n\widetilde\psi(b_n^*bb_n)=\langle\widetilde\sigma(b)\eta,\eta\rangle=\varphi(\pi(b))\qquad(b\in B).
$$

So $\varphi$ is a vector functional of the irreducible representation $\sigma$, and $\varphi$ and $\psi$ are equivalent.
:::

(sec-gdi-car)=
## Product states of the CAR algebra

For $x\in2^{\mathbb{N}}$ let $x|n\in\{0,1\}^n$ be the word of the first $n$ terms. Recall from {prf:ref}`def-dsp-borel-reducibility` that $x\mathrel{E_0}y$ if $x(n)=y(n)$ for all sufficiently large $n$.

:::{prf:theorem} Product states
:label: thm-gdi-car-nonsmooth

For every $x\in2^{\mathbb{N}}$ there is exactly one state $\omega_x$ of $M_{2^\infty}$ with $\omega_x(\iota_n(m))=m_{x|n,x|n}$ for all $n$ and $m\in M_{2^n}(\mathbb{C})$. It is pure and depends continuously on $x$, and the Gelfand–Naimark–Segal representations of $\omega_x$ and $\omega_y$ are unitarily equivalent if and only if $x\mathrel{E_0}y$. Consequently equivalence of pure states of $M_{2^\infty}$ is not smooth.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.exists_cantorPureState`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CARPureStateNonsmooth.lean#L119-L133); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.continuous_cantorPureState`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CARPureStateNonsmooth.lean#L149-L163); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.pureStateGNSEquivalent_of_eventuallyEqual`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CARPureStateNonsmooth.lean#L166-L196); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.eventuallyEqual_of_pureStateGNSEquivalent`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CARPureStateNonsmooth.lean#L228-L294); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.not_borelReduces_car_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CARPureStateNonsmooth.lean#L305-L311).
:::

:::{prf:proof}

*The states.* The formula defines a unital positive functional on the union of the algebras $\iota_n(M_{2^n}(\mathbb{C}))$, which extends to a state. Let $p_n$ be the image under $\iota_n$ of the matrix unit at $(x|n,x|n)$. If a state $f$ satisfies $f(p_n)=1$ for all $n$, then $f(a)=f(p_nap_n)$ for all $a$, and $p_n\iota_n(m)p_n=m_{x|n,x|n}p_n$ shows that $f=\omega_x$. If $\omega_x=sf_1+tf_2$ is a proper convex combination of states, then $f_i(p_n)=1$ and $f_i=\omega_x$. So $\omega_x$ is pure. The function $x\mapsto\omega_x(a)$ is locally constant for $a$ in the dense union, so it is continuous for every $a$.

*Equivalence.* We use the criterion from the proof of {prf:ref}`thm-gdi-lifting`(c). If $x(k)=y(k)$ for all $k\geq n$, let $w$ be the image under $\iota_n$ of the matrix unit at $(x|n,y|n)$. By comparing the entries at a stage $k\geq n$ we get $\omega_x=\omega_y(w^*\,\cdot\,w)$, so the states are equivalent. Conversely, let $\omega_x=\omega_y(c^*\,\cdot\,c)$ and suppose that $x(n)\neq y(n)$ for infinitely many $n$. Let $\delta>0$ with $\delta(2\|c\|+\delta)<1$, let $d=\iota_N(m)$ with $\|c-d\|\leq\delta$, and choose $n\geq N$ with $x(n)\neq y(n)$. Let $q\in\iota_{n+1}(M_{2^{n+1}}(\mathbb{C}))$ be the diagonal projection onto the words whose last letter is $x(n)$. It commutes with $d$, and $\omega_x(q)=1$, $\omega_y(q)=0$. So $\omega_y(d^*qd)=\omega_y(d^*dq)=0$ and

$$
1=\omega_x(q)=\omega_y(c^*qc-d^*qd)\leq\delta\bigl(\|c\|+\|d\|\bigr)\leq\delta(2\|c\|+\delta)<1,
$$

a contradiction.

*Not smooth.* The map $x\mapsto\omega_x$ is a continuous reduction of $E_0$. So it suffices to show that $E_0$ is not smooth. Suppose that $g\colon2^{\mathbb{N}}\to2^{\mathbb{N}}$ is a Borel map with $x\mathrel{E_0}y$ if and only if $g(x)=g(y)$. For every $n$ the Borel set $\{x:g(x)(n)=1\}$ is invariant under $E_0$, and by the zero–one law, {prf:ref}`thm-cuc-zero-one`, it is meagre or comeagre. So $g$ is constant on a comeagre set. This set would be contained in one equivalence class of $E_0$, which is countable, and countable subsets of $2^{\mathbb{N}}$ are meagre.
:::

(sec-gdi-dichotomy)=
## The dichotomy

:::{prf:theorem} Smoothness for algebras of type I
:label: thm-gdi-smooth

If $A$ is a separable C*-algebra of type I, then unitary equivalence of the Gelfand–Naimark–Segal representations is a smooth relation on the space $P(A)$ of pure states.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.borelReduces_eq_of_isTypeI`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/PureStateTypeISmooth.lean#L97-L142).
:::

:::{prf:proof}

Let $\sigma_\varphi$ be the representation of $\varphi\in P(A)$ and $(b_n)$ a dense sequence in $A$. Equivalent representations give operators of the same norm. Conversely, if $\|\sigma_\varphi(b_n)\|=\|\sigma_\psi(b_n)\|$ for all $n$, then $\|\sigma_\varphi(a)\|=\|\sigma_\psi(a)\|$ for all $a\in A$ by continuity. So the kernels of the two representations are equal, and the representations are equivalent by {prf:ref}`thm-prm-type-one`. For $a\in A$ and $q\geq0$ we have $\|\sigma_\varphi(a)\|\leq q$ if and only if

$$
\varphi(b_m^*a^*ab_m)\leq q^2\varphi(b_m^*b_m)\qquad(m\in\mathbb{N}),
$$

because the vectors given by the $b_m$ are dense. This is a closed condition on $\varphi$. Therefore $\varphi\mapsto(\|\sigma_\varphi(b_n)\|)_n$ is a Borel map from $P(A)$ to $\mathbb{R}^{\mathbb{N}}$ that classifies the pure states up to equivalence, and $\mathbb{R}^{\mathbb{N}}$ is Borel isomorphic to $2^{\mathbb{N}}$.
:::

:::{prf:theorem} Farah, Proposition 3 of {cite}`Farah2011`
:label: thm-gdi-reduction

Let $A$ be a separable C*-algebra that is not of type I. There is a continuous map $\Phi\colon P(M_{2^\infty})\to P(A)$ such that pure states $\varphi$ and $\psi$ are equivalent if and only if $\Phi(\varphi)$ and $\Phi(\psi)$ are equivalent.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.exists_continuous_car_reduction`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CARSubquotientReduction.lean#L154-L227).
:::

:::{prf:proof}

By {prf:ref}`thm-ueq-compacts` there is an irreducible representation $\rho$ of $A$ on $H$ such that $\rho(A)$ contains no compact operators except $0$. Let $\widetilde A=A\oplus\mathbb{C}1$ be the unitisation, and $\widetilde\rho$ the irreducible representation $a+\lambda1\mapsto\rho(a)+\lambda1$. If $K=\rho(a)+\lambda1$ is compact, then $\rho(b)K=\rho(ba+\lambda b)$ is compact for every $b\in A$, so $\rho(b)K=0$, and $K=0$. Hence $\widetilde\rho$ has the same property.

Let $k\in A$ be positive with $\rho(k)\neq0$ and $c=F_r(k)$ with $0<r<\|\rho(k)\|$. Then $c\in A\cap\mathcal{S}(\widetilde\rho)$. By {prf:ref}`thm-gdi-subquotient` there is a dominated subquotient $\pi\colon B\to M_{2^\infty}$ of $\widetilde A$ with $c^2\in B$ and $\pi(c^2)=1$. For a pure state $\varphi$ of $M_{2^\infty}$ let $\widetilde\varphi$ be the pure state of $\widetilde A$ of {prf:ref}`thm-gdi-lifting`, and $\Phi(\varphi)$ its restriction to $A$. Since $\widetilde\varphi(c^2)=1$, the representation of $\widetilde\varphi$ does not vanish on the ideal $A$. So its restriction to $A$ is irreducible, and $\Phi(\varphi)$ is the vector functional of a unit vector, thus a pure state of $A$. Representations of $\widetilde A$ whose restrictions to $A$ are irreducible are equivalent if and only if the restrictions are. The assertion follows from {prf:ref}`thm-gdi-lifting`.
:::

:::{prf:theorem} Glimm's dichotomy, {cite}`Glimm1961`
:label: thm-gdi-dichotomy

For a separable C*-algebra $A$ the following are equivalent.

- (a) $A$ is of type I.

- (b) Unitary equivalence of the representations given by pure states is a smooth relation on $P(A)$.

- (c) The Mackey Borel structure of $\widehat A$ is countably separated: there is a sequence of measurable subsets that separates the points of $\widehat A$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.borelReduces_eq_iff_isTypeI`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/GlimmMackeySmoothness.lean#L166-L173); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.glimm1961_theorem_2_a3_a5`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/GlimmMackeySmoothness.lean#L187-L214).
:::

:::{prf:proof}

By {prf:ref}`thm-gdi-smooth` (a) implies (b). If $A$ is not of type I, then by {prf:ref}`thm-gdi-reduction` the equivalence of pure states of $M_{2^\infty}$ is reducible to that of $A$, and the former is not smooth by {prf:ref}`thm-gdi-car-nonsmooth`. So (b) implies (a). By {prf:ref}`prop-dsp-gns-presentation` the space $\widehat A$ with the Mackey Borel structure is isomorphic to the quotient of $P(A)$ by equivalence. A sequence of measurable sets that separates the points of the quotient is the same as a sequence $(S_n)$ of invariant Borel subsets of $P(A)$ such that inequivalent pure states are separated by some $S_n$, and hence the same as a Borel map $\varphi\mapsto(1_{S_n}(\varphi))_n$ to $2^{\mathbb{N}}$ that reduces equivalence to equality. So (b) and (c) are equivalent.
:::

% formalisation-note
Every theorem and lemma of this entry is proved in Lean in the PaperFormalizer toolkit ([commit `9b008cc`](https://github.com/eulogica/PaperFormalizerToolkit/tree/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/GlimmTower), Lean 4.33.0 with Mathlib), in the files of `Toolkit/Staging/GlimmTower` and in `CARPureStateNonsmooth`, `CARSubquotientReduction`, `PureStateTypeISmooth` and `GlimmMackeySmoothness` of `Papers/DixmierSpectra260926319v2/Certificate`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In Lean the words $s\in\{0,1\}^n$ are numbered from $0$ to $2^n-1$, and the algebra $B$ in the construction of the subquotient is the closure of an algebra of pairs $(b,\pi(b))$ in $A\times M_{2^\infty}$. The equivalence with the condition that all representations generate von Neumann algebras of type I, which is also part of Glimm's theorem, is not formalised. The proofs replace axioms of an earlier version of the formalisation of {cite}`LupiniDixmierSpectra2026`, which quoted the results of Glimm and Farah.
