---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-kte-irreducible-representations)=
# Irreducible representations: density, transitivity and excision

Let $\rho$ be an irreducible representation of a C*-algebra $A$ on a Hilbert space $H$, so that $H$ has no closed invariant subspaces other than $0$ and $H$. How much of $B(H)$ does $\rho(A)$ fill? If $H$ has finite dimension, then $\rho(A)=B(H)$. If $H$ is infinite dimensional, $\rho(A)$ may be much smaller than $B(H)$: the compact operators act irreducibly on $H$, and they are a separable algebra when $H$ is separable. Yet on finitely many vectors the operators $\rho(a)$ cannot be distinguished from arbitrary bounded operators, up to any given error. Kadison proved that no error is needed: a nonzero vector is mapped by $\rho(A)$ onto all of $H$, so that there are no invariant subspaces at all besides $0$ and $H$, closed or not {cite}`Kadison1957`. Glimm and Kadison sharpened this to unitary elements {cite}`GlimmKadison1960`: any two unit vectors of $H$ are exchanged by a unitary of the algebra, with a unit adjoined if necessary.

The entry proves these theorems for one vector, and one application. A pure state $\varphi$ of $A$ is given by a unit vector $\xi$ in an irreducible representation. On the commutative algebra $C_0(X)$ it is evaluation at a point $x$, and a positive function $a$ with small support around $x$ isolates it: whatever is concentrated on the support of $a$ has nearly the same values as $\varphi$ on a given finite set of functions. Excision, a notion due to Akemann, Anderson and Pedersen {cite}`AkemannAndersonPedersen1986`, extends this to all C*-algebras, with vectors in the range of $\sigma(a)$ in place of points of the support. It is used in [](#sec-upm-upper-multiplicity) to compute upper multiplicities.

Inner products are linear in the first variable. The representation of the unitisation $\widetilde A$ ({prf:ref}`prop-bgc-unitisation`) that extends a representation $\rho$ of $A$ is written $\widetilde\rho$.

This entry contains:

- [](#sec-kte-density): approximation of bounded operators on finitely many vectors ({prf:ref}`thm-kte-density`), and of self-adjoint operators by self-adjoint elements ({prf:ref}`thm-kte-self-adjoint-density`);

- [](#sec-kte-transitivity): Kadison's transitivity theorem ({prf:ref}`thm-kte-transitivity` and {prf:ref}`cor-kte-algebraic`);

- [](#sec-kte-unitary): transitivity of the unitary group on unit vectors ({prf:ref}`thm-kte-unitary-transitivity`);

- [](#sec-kte-excision): excision of the vector states of irreducible representations ({prf:ref}`thm-kte-excision`).

(sec-kte-density)=
## Density

We begin with a form of irreducibility that does not mention nondegeneracy, since it is the one the proofs use.

:::{prf:definition} Irreducible representations
:label: def-kte-irreducible

A representation $\rho\colon A\to B(H)$ of a C*-algebra $A$ is *irreducible* if $\rho\neq0$ and the only closed subspaces of $H$ invariant under $\rho(A)$ are $0$ and $H$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsIrreducibleAction`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/IrreducibleDensity.lean#L34-L36).
:::

This is the notion of {prf:ref}`def-lim-spectrum`. Indeed, if $\rho\neq0$, then the closed span of the vectors $\rho(a)\xi$ is a nonzero closed invariant subspace, so it is $H$ if $\rho$ is irreducible; and a nondegenerate representation on a nonzero space is not zero.

:::{prf:lemma} Annihilated vectors
:label: lem-kte-annihilated

Let $\rho$ be an irreducible representation of $A$ on $H$. Then $H\neq0$, and if $\xi\in H$ satisfies $\rho(a)\xi=0$ for every $a\in A$, then $\xi=0$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsIrreducibleAction.nontrivial`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/IrreducibleDensity.lean#L41-L45); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsIrreducibleAction.eq_zero`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/IrreducibleDensity.lean#L49-L66).
:::

:::{prf:proof}

The first claim holds because $\rho\neq0$. The set of all $\xi$ with $\rho(a)\xi=0$ for every $a\in A$ is a closed subspace, invariant under $\rho(A)$. It is not $H$, since $\rho\neq0$, so it is $0$.
:::

:::{prf:theorem} Density
:label: thm-kte-density

Let $\rho$ be an irreducible representation of a C*-algebra $A$ on $H$, $S$ a bounded operator on $H$, $v_1,\dots,v_n\in H$ and $\varepsilon>0$. There is $a\in A$ with $\|\rho(a)v_i-Sv_i\|<\varepsilon$ for $i=1,\dots,n$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsIrreducibleAction.exists_norm_sub_lt`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/IrreducibleDensity.lean#L95-L189).
:::

:::{prf:proof}

For a bounded operator $T$ on $H$ let $D(T)$ be the operator on $H^n$ that applies $T$ to every coordinate. Let $x=(v_1,\dots,v_n)$, and let $M$ be the closure of the subspace $\{D(\rho(a))x:a\in A\}$ of $H^n$. We have to show that $D(S)x\in M$.

The subspace $M$ is invariant under the operators $D(\rho(a))$. This family of operators is closed under adjoints, since $D(\rho(a))^*=D(\rho(a^*))$, so $M^\perp$ is invariant too, and the orthogonal projection $P$ onto $M$ commutes with every $D(\rho(a))$. Write $P$ as a matrix $(P_{ij})$ of bounded operators on $H$. Its entries commute with $\rho(A)$, so they are scalars by Schur's lemma ({prf:ref}`thm-cpd-schur`). Consequently $P$ commutes with $D(T)$ for every bounded operator $T$, in particular with $D(S)$.

Moreover $x\in M$. To see this, note that $D(\rho(a))(x-Px)=D(\rho(a))x-PD(\rho(a))x=0$ for every $a\in A$. So every coordinate of $x-Px$ is annihilated by $\rho(A)$ and vanishes by {prf:ref}`lem-kte-annihilated`. We conclude that $D(S)x=D(S)Px=PD(S)x\in M$.
:::

If $S$ is self-adjoint, one would like to choose $a$ self-adjoint. Replacing $a$ by $(a+a^*)/2$ does not work directly, because $\rho(a)^*$ need not be close to $S$ on the vectors $v_i$ when $\rho(a)$ is. The approximation in the next proof controls inner products instead, which behave well under adjoints.

:::{prf:theorem} Density for self-adjoint elements
:label: thm-kte-self-adjoint-density

Let $\rho$ be an irreducible representation of a C*-algebra $A$ on $H$, $S$ a self-adjoint bounded operator on $H$, $v_1,\dots,v_n\in H$ and $\varepsilon>0$. There is a self-adjoint $a\in A$ with $\|\rho(a)v_i-Sv_i\|<\varepsilon$ for $i=1,\dots,n$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsIrreducibleAction.exists_isSelfAdjoint_norm_sub_lt`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/IrreducibleDensity.lean#L194-L278).
:::

:::{prf:proof}

The set $K=\{(\rho(a)v_1,\dots,\rho(a)v_n):a=a^*\in A\}$ is a real-linear subspace of $H^n$. Suppose that $(Sv_1,\dots,Sv_n)$ does not belong to its closure. By the Hahn–Banach separation theorem and the Riesz–Fréchet theorem there are $y_1,\dots,y_n\in H$ and a real number $t$ such that $\operatorname{Re}\sum_i\langle z_i,y_i\rangle<t$ for $z\in K$ and $R=\operatorname{Re}\sum_i\langle Sv_i,y_i\rangle>t$. As $K$ is stable under real scalars, the first inequality forces

$$
\operatorname{Re}\sum_i\langle\rho(a)v_i,y_i\rangle=0\qquad(a=a^*\in A),
$$

and then $R>t>0$.

By {prf:ref}`thm-kte-density`, applied to the $2n$ vectors $v_i$ and $y_i$, there is $a\in A$, not necessarily self-adjoint, with $\|\rho(a)v_i-Sv_i\|<\delta$ and $\|\rho(a)y_i-Sy_i\|<\delta$ for all $i$, where $\delta=R/(1+\sum_i(\|v_i\|+\|y_i\|))$. The element $a+a^*$ is self-adjoint, and $\operatorname{Re}\langle\rho(a^*)v_i,y_i\rangle=\operatorname{Re}\langle\rho(a)y_i,v_i\rangle$. So

$$
0=\operatorname{Re}\sum_i\langle\rho(a+a^*)v_i,y_i\rangle=\operatorname{Re}\sum_i\bigl(\langle\rho(a)v_i,y_i\rangle+\langle\rho(a)y_i,v_i\rangle\bigr).
$$

Replace $\rho(a)$ by $S$ on the right-hand side. Because $S$ is self-adjoint, the sum becomes $2R$, and the error is at most $\delta\sum_i(\|v_i\|+\|y_i\|)<R$. Hence $0>2R-R=R$, a contradiction.
:::

(sec-kte-transitivity)=
## Transitivity

We want to solve the equation $\rho(a)y=w$ exactly. The natural method is successive approximation: choose $a_1$ with $\rho(a_1)y$ close to $w$, then $a_2$ with $\rho(a_2)y$ close to $w-\rho(a_1)y$, and so on. The series $\sum_na_n$ has to converge in $A$, so the norm of $a_n$ must be controlled by the norm of the vector that it is meant to reach. {prf:ref}`thm-kte-self-adjoint-density` gives no such control. The usual remedy is Kaplansky's density theorem. For a single vector there is a more elementary way: one replaces a badly bounded element $b$ by $f(b)$, where

$$
f(t)=\frac{2t}{1+t^2},
$$

and corrects the vector to which $b$ is applied. The function $f$ vanishes at $0$, and $|f(t)|\leq1$ and $|tf(t)|\leq2$ for every real $t$.

The restriction to self-adjoint elements imposes a necessary condition on $w$: if $T$ is a self-adjoint operator, then $\langle Ty,y\rangle$ is real.

:::{prf:lemma} Two facts on self-adjoint operators
:label: lem-kte-operators

Let $H$ be a Hilbert space.

- (a) If $y\in H$ is a unit vector and $w\in H$ is such that $\langle w,y\rangle$ is real, then there is a self-adjoint bounded operator $S$ on $H$ with $Sy=w$ and $\|S\|\leq3\|w\|$.

- (b) If $S$ is a self-adjoint bounded operator on $H$ and $y\in H$, then there is $q\in H$ with $q+S^2q=y$ and $\|q\|\leq\|y\|$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.exists_isSelfAdjoint_apply_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/KadisonTransitivity.lean#L33-L62); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.exists_add_apply_apply_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/KadisonTransitivity.lean#L66-L81).
:::

:::{prf:proof}

(a) Put $Sx=\langle x,y\rangle w+\langle x,w\rangle y-\langle w,y\rangle\langle x,y\rangle y$. As $\langle w,y\rangle$ is real, $S$ is self-adjoint. Each of the three terms has norm at most $\|w\|\,\|x\|$, and $Sy=w+\langle y,w\rangle y-\langle w,y\rangle y=w$.

(b) Let $G$ be the operator obtained from $S$ by the function $t\mapsto(1+t^2)^{-1}$. Then $(1+S^2)G=1$ and $\|G\|\leq1$, and $q=Gy$ has the required properties.
:::

:::{prf:lemma} One step of the approximation
:label: lem-kte-one-step

Let $\rho$ be an irreducible representation of a C*-algebra $A$ on $H$, $y\in H$ a unit vector and $w\in H$ such that $\langle w,y\rangle$ is real.

- (a) If $\|w\|\leq\frac14$, there is a self-adjoint $a\in A$ with $\|a\|\leq1$ and $\|\rho(a)y-w\|\leq\frac12\|w\|$.

- (b) In general there is a self-adjoint $a\in A$ with $\|a\|\leq4\|w\|$ and $\|\rho(a)y-w\|\leq\frac12\|w\|$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsIrreducibleAction.exists_norm_le_one_apply_near`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/KadisonTransitivity.lean#L118-L197); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsIrreducibleAction.exists_norm_le_apply_near`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/KadisonTransitivity.lean#L202-L225).
:::

:::{prf:proof}

We may suppose $w\neq0$.

(a) By {prf:ref}`lem-kte-operators` there are a self-adjoint operator $S$ with $Sy=\frac12w$ and $\|S\|\leq\frac32\|w\|\leq\frac38$, and a vector $q$ with $q+S^2q=y$ and $\|q\|\leq1$. By {prf:ref}`thm-kte-self-adjoint-density` there is a self-adjoint $b\in A$ such that $K=\rho(b)$ satisfies

$$
\|Kq-Sq\|<\tfrac1{100}\|w\|,\qquad\|K(Sq)-S(Sq)\|<\tfrac1{100}\|w\|.
$$

Let $a=f(b)$, an element of $A$ because $f(0)=0$. It is self-adjoint with $\|a\|\leq1$, and $\rho(a)=f(K)$. So $\rho(a)(1+K^2)=2K$ and $\|\rho(a)K\|\leq2$. Inserting $y=q+S^2q$ and $\rho(a)q=2Kq-\rho(a)K^2q$ we obtain

$$
\rho(a)y-2Sq=2(Kq-Sq)-\rho(a)\bigl(K(Sq)-S(Sq)\bigr)-\rho(a)K(Kq-Sq),
$$

a vector of norm at most $\frac5{100}\|w\|$. On the other hand $w=2Sy=2Sq+2S^3q$, and $\|S^3q\|\leq\frac32\|w\|\cdot(\frac38)^2=\frac{27}{128}\|w\|$. Together

$$
\|\rho(a)y-w\|\leq\Bigl(\frac1{20}+\frac{27}{64}\Bigr)\|w\|<\frac12\|w\|.
$$

(b) Apply (a) to the vector $rw$ with $r=(4\|w\|)^{-1}$, and multiply the element obtained by $r^{-1}=4\|w\|$.
:::

:::{prf:theorem} Kadison's transitivity theorem, {cite}`Kadison1957`
:label: thm-kte-transitivity

Let $\rho$ be an irreducible representation of a C*-algebra $A$ on $H$, let $y\in H$ be a unit vector and let $w\in H$ be such that $\langle w,y\rangle$ is real. Then there is a self-adjoint element $a\in A$ with $\rho(a)y=w$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsIrreducibleAction.exists_isSelfAdjoint_apply_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/KadisonTransitivity.lean#L230-L271).
:::

:::{prf:proof}

Put $w_0=w$. Given $w_n$ with $\langle w_n,y\rangle$ real, {prf:ref}`lem-kte-one-step`(b) gives a self-adjoint $a_n\in A$ with $\|a_n\|\leq4\|w_n\|$ and $\|\rho(a_n)y-w_n\|\leq\frac12\|w_n\|$. Put $w_{n+1}=w_n-\rho(a_n)y$. The number $\langle w_{n+1},y\rangle$ is again real, because $\rho(a_n)$ is self-adjoint. So $\|w_n\|\leq2^{-n}\|w\|$ and $\|a_n\|\leq4\cdot2^{-n}\|w\|$. The series $\sum_na_n$ converges in $A$ to a self-adjoint element $a$, and $\rho(a)y=\sum_n(w_n-w_{n+1})=w$.
:::

Kadison's theorem prescribes the values of $\rho(a)$ on finitely many linearly independent vectors; the case of one vector is the one needed below. It already shows that topological and algebraic irreducibility agree.

:::{prf:corollary} Algebraic irreducibility
:label: cor-kte-algebraic

Let $\rho$ be an irreducible representation of a C*-algebra $A$ on $H$ and $y\in H$ a nonzero vector. For every $w\in H$ there is $a\in A$ with $\rho(a)y=w$. In particular $0$ and $H$ are the only subspaces of $H$ invariant under $\rho(A)$, closed or not.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsIrreducibleAction.exists_apply_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/KadisonTransitivity.lean#L275-L296).
:::

:::{prf:proof}

Scaling $a$, we may suppose that $\|y\|=1$. Let $t$ be the imaginary part of $\langle w,y\rangle$. Then $w=w_1+iw_2$ with $w_1=w-ity$ and $w_2=ty$, and the numbers $\langle w_1,y\rangle$ and $\langle w_2,y\rangle=t$ are real. {prf:ref}`thm-kte-transitivity` gives self-adjoint $a_1,a_2\in A$ with $\rho(a_j)y=w_j$, and $a=a_1+ia_2$ satisfies $\rho(a)y=w$. A nonzero invariant subspace contains a nonzero vector $y$, hence $\rho(A)y=H$.
:::

(sec-kte-unitary)=
## Unitary elements

A self-adjoint element $a$ of a unital C*-algebra gives a unitary element, its Cayley transform. This turns {prf:ref}`thm-kte-transitivity` into a statement about unitary elements: to move $\xi$ to $\eta$ one prescribes the value of $\rho(a)$ at the vector $\xi+\eta$, half-way between them.

:::{prf:lemma} Cayley transform
:label: lem-kte-cayley

Let $a$ be a self-adjoint element of a unital C*-algebra $B$. There is a unitary $u\in B$ with $u(1-ia)=1+ia$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.exists_unitary_mul_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/KadisonTransitivity.lean#L302-L348).
:::

:::{prf:proof}

The spectrum of $a$ is real, so $x=1-ia$ is invertible. It commutes with $x^*=1+ia$. So $u=x^*x^{-1}$ satisfies $u^*u=(x^*)^{-1}xx^*x^{-1}=(x^*)^{-1}x^*xx^{-1}=1$, and $uu^*=1$ in the same way.
:::

:::{prf:theorem} Transitivity on unit vectors, Corollary 7 of {cite}`GlimmKadison1960`
:label: thm-kte-unitary-transitivity

Let $\xi,\eta\in H$ be unit vectors.

- (a) If $\sigma$ is an irreducible unital representation of a unital C*-algebra $B$ on $H$, then there is a unitary $u\in B$ with $\sigma(u)\xi=\eta$.

- (b) If $\rho$ is an irreducible representation of a C*-algebra $A$ on $H$, then there is a unitary $u$ in the unitisation $\widetilde A$ with $\widetilde\rho(u)\xi=\eta$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.exists_unitary_apply_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/KadisonTransitivity.lean#L395-L405); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsIrreducibleAction.exists_unitary_unitization_apply_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/KadisonTransitivity.lean#L410-L423).
:::

:::{prf:proof}

If $\eta=-\xi$, take $u=-1$. Otherwise $\xi+\eta\neq0$, and we look for a self-adjoint element $a$, of $B$ or of $A$, with

$$
\sigma(a)(\xi+\eta)=-i(\eta-\xi),
$$

where $\sigma=\rho$ in part (b). Since $\|\xi\|=\|\eta\|$,

$$
\langle-i(\eta-\xi),\xi+\eta\rangle=-i\bigl(\langle\eta,\xi\rangle-\langle\xi,\eta\rangle\bigr)=2\operatorname{Im}\langle\eta,\xi\rangle
$$

is real. So such an element exists, by {prf:ref}`thm-kte-transitivity` for the unit vector $y=\|\xi+\eta\|^{-1}(\xi+\eta)$. Let $u$ be the Cayley transform of $a$, formed in $\widetilde A$ in part (b). Applying $u(1-ia)=1+ia$ to $\xi+\eta$, and computing

$$
(1-i\sigma(a))(\xi+\eta)=2\xi,\qquad(1+i\sigma(a))(\xi+\eta)=2\eta ,
$$

we find $\sigma(u)\xi=\eta$, with $\widetilde\rho$ in place of $\sigma$ in part (b).
:::

Conjugation by the unitary of part (b) maps $A$ to itself, and it carries the vector functional of $\eta$ to that of $\xi$. We record this for later use.

:::{prf:lemma} Conjugation by unitaries of the unitisation
:label: lem-kte-conjugation

Let $u$ be a unitary element of $\widetilde A$. Then $u^*bu\in A$ for every $b\in A$, and for every representation $\rho$ of $A$ on $H$ and all $\xi,\eta\in H$,

$$
\langle\rho(b)\widetilde\rho(u)\xi,\widetilde\rho(u)\xi\rangle=\langle\rho(u^*bu)\xi,\xi\rangle\qquad\text{and}\qquad\langle\widetilde\rho(u)\xi,\widetilde\rho(u)\eta\rangle=\langle\xi,\eta\rangle .
$$

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.conjugateByUnitary`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/KadisonTransitivity.lean#L433-L434); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.coe_conjugateByUnitary`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/KadisonTransitivity.lean#L437-L441); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.inner_starLift_apply`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/KadisonTransitivity.lean#L445-L453); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.inner_starLift_starLift`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/KadisonTransitivity.lean#L457-L462).
:::

:::{prf:proof}

$A$ is an ideal of $\widetilde A$, and $\widetilde\rho$ is a unital $*$-homomorphism that extends $\rho$.
:::

(sec-kte-excision)=
## Excision

Let $\xi$ be a unit vector in an irreducible representation $\rho$ of $A$, and let $\varphi(x)=\langle\rho(x)\xi,\xi\rangle$. If the projection $p$ onto the line $\mathbb{C}\xi$ belonged to $\rho(A)$, say $p=\rho(e)$ for a projection $e\in A$, then $exe-\varphi(x)e\in\ker\rho$ for all $x\in A$. In general there is no such $e$, but {prf:ref}`thm-kte-self-adjoint-density` gives elements that behave like $e$ on finitely many vectors. We measure the failure of the relations $e=1$ and $ex=\varphi(x)e$ on a vector $v$ by a sum of squares, and we cut down to the vectors on which this sum is small.

:::{prf:lemma} Cutting down
:label: lem-kte-cutoff

Let $h$ be a self-adjoint element of $\widetilde A$, $\delta$ a real number and $a=(\delta-h)_+$, the element obtained from $h$ by the function $t\mapsto\max(\delta-t,0)$. Let $\sigma$ be a representation of $A$ on $H$.

- (a) Every vector $v$ in the closure of the range of $\widetilde\sigma(a)$ satisfies $\langle\widetilde\sigma(h)v,v\rangle\leq\delta\|v\|^2$.

- (b) If $\widetilde\sigma(a)=0$, then $\delta\|v\|^2\leq\langle\widetilde\sigma(h)v,v\rangle$ for every $v\in H$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.re_inner_le_of_mem_closure_range`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/PureStateExcision.lean#L48-L95); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.le_re_inner_of_starLift_eq_zero`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/PureStateExcision.lean#L99-L120).
:::

:::{prf:proof}

(a) By functional calculus $a(\delta-h)a=a^3\geq0$. For $v=\widetilde\sigma(a)z$ this gives $\langle\widetilde\sigma(\delta-h)v,v\rangle=\langle\widetilde\sigma(a^3)z,z\rangle\geq0$. The set of vectors $v$ with $\langle\widetilde\sigma(h)v,v\rangle\leq\delta\|v\|^2$ is closed, so it contains the closure of the range of $\widetilde\sigma(a)$.

(b) We have $h=\delta+(h-\delta)_+-a$, and $(h-\delta)_+\geq0$.
:::

:::{prf:lemma} The sum of squares
:label: lem-kte-sum-of-squares

Let $p\in A$, let $F$ be a finite subset of $A$ and $\varphi(x)$, $x\in F$, complex numbers. Put

$$
h=(1-p)^*(1-p)+\sum_{x\in F}n_x^*n_x\in\widetilde A,\qquad n_x=px-\varphi(x)p\in A .
$$

Then $h$ is self-adjoint, and for every representation $\sigma$ of $A$ on $H$ and every $v\in H$

$$
\langle\widetilde\sigma(h)v,v\rangle=\|v-\sigma(p)v\|^2+\sum_{x\in F}\|\sigma(p)\sigma(x)v-\varphi(x)\sigma(p)v\|^2 .
$$

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.excisionElement`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/PureStateExcision.lean#L125-L127); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.isSelfAdjoint_excisionElement`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/PureStateExcision.lean#L129-L131); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.re_inner_excisionElement`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/PureStateExcision.lean#L135-L148).
:::

:::{prf:proof}

For $c\in\widetilde A$ we have $\langle\widetilde\sigma(c^*c)v,v\rangle=\|\widetilde\sigma(c)v\|^2$.
:::

:::{prf:theorem} Excision
:label: thm-kte-excision

Let $\rho$ be an irreducible representation of a C*-algebra $A$ on $H$, $\xi\in H$ a unit vector, $F$ a finite subset of $A$ and $\varepsilon>0$. There is $b\in A$ with $\rho(b^*b)\neq0$ and the following property: for every representation $\sigma$ of $A$ and every unit vector $v$ in the closure of the range of $\sigma(b^*b)$,

$$
|\langle\rho(x)\xi,\xi\rangle-\langle\sigma(x)v,v\rangle|<\varepsilon\qquad(x\in F).
$$

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsIrreducibleAction.exists_excision`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/PureStateExcision.lean#L159-L319).
:::

:::{prf:proof}

Let $\varphi(x)=\langle\rho(x)\xi,\xi\rangle$, $C=\sum_{x\in F}\|x\|$ and $\eta=\varepsilon/(2C+2)$. Then $|\varphi(x)|\leq\|x\|\leq C$ for $x\in F$. Let $n=|F|+1$ and $\tau=\eta/(2n(1+C))$.

*The element $h$.* The projection onto $\mathbb{C}\xi$ maps $\xi$ to itself and $\rho(x)\xi$ to $\varphi(x)\xi$. By {prf:ref}`thm-kte-self-adjoint-density` there is a self-adjoint $p\in A$ with

$$
\|\rho(p)\xi-\xi\|<\tau,\qquad\|\rho(p)\rho(x)\xi-\varphi(x)\xi\|<\tau\qquad(x\in F).
$$

Let $h$ be the element of {prf:ref}`lem-kte-sum-of-squares` for $p$, $F$ and $\varphi$. In the formula of that lemma for $\langle\widetilde\rho(h)\xi,\xi\rangle$ there are $n$ terms, and each of the norms is at most $(1+C)\tau=\eta/(2n)$. So $\langle\widetilde\rho(h)\xi,\xi\rangle\leq n\,\eta^2/(4n^2)<\eta^2$.

*The element $b$.* Let $a=(\eta^2-h)_+\in\widetilde A$. By {prf:ref}`lem-kte-cutoff`(b) $\widetilde\rho(a)\neq0$. Choose $\zeta$ with $\widetilde\rho(a)\zeta\neq0$. By {prf:ref}`lem-kte-annihilated` there is $d\in A$ with $\rho(d)\widetilde\rho(a)\zeta\neq0$. Then $b=da$ belongs to $A$, since $A$ is an ideal of $\widetilde A$, and $\rho(b)\neq0$. Hence $\rho(b^*b)\neq0$.

*The estimate.* Let $v$ be a unit vector in the closure of the range of $\sigma(b^*b)$. Since $b^*b=a(d^*b)$, $v$ belongs to the closure of the range of $\widetilde\sigma(a)$, and {prf:ref}`lem-kte-cutoff`(a) gives $\langle\widetilde\sigma(h)v,v\rangle\leq\eta^2$. By {prf:ref}`lem-kte-sum-of-squares`, writing $pv$ for $\sigma(p)v$ and so on,

$$
\|v-pv\|\leq\eta,\qquad\|pxv-\varphi(x)pv\|\leq\eta\qquad(x\in F).
$$

As $p$ is self-adjoint, $\langle xv,pv\rangle=\langle pxv,v\rangle$, and therefore

$$
\varphi(x)-\langle xv,v\rangle=\varphi(x)\langle v-pv,v\rangle-\langle xv,v-pv\rangle-\langle pxv-\varphi(x)pv,v\rangle .
$$

The absolute value of the right-hand side is at most $C\eta+C\eta+\eta<(2C+2)\eta=\varepsilon$.
:::

:::{prf:example}
:label: ex-kte-commutative

Let $A=C_0(X)$ for a locally compact Hausdorff space $X$ and $\rho(f)=f(x_0)$ for a point $x_0\in X$. If $b\in C_0(X)$ is a function with $b(x_0)\neq0$ that vanishes outside a neighbourhood $U$ of $x_0$ on which all $f\in F$ differ from $f(x_0)$ by at most $\varepsilon/2$, then $b$ has the property of {prf:ref}`thm-kte-excision`. Let $A=\mathcal{K}(H)$, the compact operators on a Hilbert space $H$, with its identical representation. Here the projection $b$ onto $\mathbb{C}\xi$ belongs to $A$, and $bxb=\varphi(x)b$ for every $x\in A$; so the same $b$ serves for every finite set $F$ and every $\varepsilon>0$.
:::

% formalisation-note
Every theorem, lemma and corollary of this entry is proved in Lean in the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator) (commit `9b008cc`, Lean 4.33.0 with Mathlib), in the files `IrreducibleDensity`, `KadisonTransitivity` and `PureStateExcision` of `Toolkit/Foundations/Operator`; {prf:ref}`ex-kte-commutative` is not formalised. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In Lean inner products are linear in the second variable. Of Kadison's transitivity theorem only the case of one vector is proved, here and in Lean. The theorem on unitary elements replaces an axiom of an earlier version of the formalisation of {cite}`LupiniDixmierSpectra2026`, where it is {prf:ref}`thm-dsp-glimm-kadison-transitivity`. Excision and {prf:ref}`thm-kte-unitary-transitivity` are used for the results on upper multiplicity in [](#sec-upm-upper-multiplicity).
