---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-ueq-unitary-equivalence-pure-states)=
# Unitary equivalence of pure states

Two pure states of a C*-algebra are equivalent if their Gelfand–Naimark–Segal representations are unitarily equivalent. The quotient by this relation is the spectrum of the algebra, so the complexity of the spectrum is the complexity of the relation. This entry collects what can be said about it for every C*-algebra. Pure states are equivalent exactly when they are conjugate under a unitary element of the algebra, with a unit adjoined if necessary. If they are not equivalent, then their distance in norm is $2$, the largest possible value. These theorems of Glimm and Kadison {cite}`GlimmKadison1960` have a consequence for separable algebras that is due to Farah {cite}`Farah2011`: the relation is a countable union of closed sets.

The proof of the statement on norms compares a pair of inequivalent irreducible representations with all pairs of bounded operators. It rests on two density theorems, von Neumann's bicommutant theorem and Kaplansky's theorem on the unit ball, and on the fact that the elements in the range of a $*$-homomorphism lift without increase of the norm. The entry proves these theorems first.

Inner products are linear in the first variable.

This entry contains:

- [](#sec-ueq-lifts): lifts of minimal norm along $*$-homomorphisms ({prf:ref}`thm-ueq-minimal-lift`);

- [](#sec-ueq-density): the bicommutant theorem and Kaplansky's density theorem ({prf:ref}`thm-ueq-bicommutant` and {prf:ref}`thm-ueq-kaplansky`);

- [](#sec-ueq-intertwiners): cyclic representations with the same state, and intertwining operators of irreducible representations ({prf:ref}`thm-ueq-cyclic` and {prf:ref}`thm-ueq-schur`);

- [](#sec-ueq-compact): compact operators in the range of an irreducible representation ({prf:ref}`thm-ueq-compacts`);

- [](#sec-ueq-pure-states): the theorems of Glimm, Kadison and Farah ({prf:ref}`thm-ueq-glimm-kadison` and {prf:ref}`thm-ueq-farah`).

(sec-ueq-lifts)=
## Lifts of minimal norm

:::{prf:theorem} Lifts of minimal norm
:label: thm-ueq-minimal-lift

Let $\varphi\colon A\to B$ be a $*$-homomorphism between C*-algebras and $x\in A$. There is $y\in A$ with $\varphi(y)=\varphi(x)$ and $\|y\|=\|\varphi(x)\|$. The range of $\varphi$ is closed in $B$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.exists_apply_eq_norm_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Toolkit/Foundations/Operator/StarHomLift.lean#L48-L99); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.isClosed_range_starHom`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Toolkit/Foundations/Operator/StarHomLift.lean#L102-L115).
:::

:::{prf:proof}

Let $r=\|\varphi(x)\|$. If $r=0$, take $y=0$. Otherwise let $k\colon[0,\infty)\to\mathbb{R}$ be the function with $k(t)=1$ for $t\leq r^2$ and $k(t)=r/\sqrt t$ for $t\geq r^2$, and put $y=xk(x^*x)$. Since $k(0)=1$, the element $k(x^*x)$ of the unitisation is the sum of $1$ and an element of $A$, and $y\in A$. We have $y^*y=h(x^*x)$ for $h(t)=tk(t)^2=\min\{t,r^2\}$, so $\|y\|\leq r$. The spectrum of $\varphi(x)^*\varphi(x)$ is contained in $[0,r^2]$, where $k=1$, and hence $\varphi(y)=\varphi(x)k(\varphi(x)^*\varphi(x))=\varphi(x)$. As $\varphi$ is contractive, $\|y\|\geq r$.

If $b$ is in the closure of the range, write $b=\sum_nb_n$ with $b_n$ in the range and $\sum_n\|b_n\|<\infty$. Lifts $a_n$ of $b_n$ with $\|a_n\|=\|b_n\|$ have a convergent sum, which $\varphi$ maps to $b$.
:::

The usual proof applies the isometric embedding of the quotient $A/\ker\varphi$ into $B$ (Section 3.1 of {cite}`Murphy1990`). The function $k$ makes the quotient unnecessary.

(sec-ueq-density)=
## Two density theorems

Let $\mathcal{S}$ be a set of bounded operators on a Hilbert space $H$. A bounded operator $T$ is a *strong limit* of $\mathcal{S}$ if for every finite set $F\subseteq H$ and $\varepsilon>0$ there is $s\in\mathcal{S}$ with $\|s\xi-T\xi\|<\varepsilon$ for all $\xi\in F$.

:::{prf:theorem} Von Neumann's bicommutant theorem
:label: thm-ueq-bicommutant

Let $\rho$ be a representation of a C*-algebra $A$ on $H$ such that $\rho(A)\xi=0$ only for $\xi=0$. If a bounded operator $S$ commutes with every bounded operator that commutes with $\rho(A)$, then $S$ is a strong limit of $\rho(A)$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.exists_norm_sub_lt_of_bicommutant`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Toolkit/Foundations/Operator/Bicommutant.lean#L34-L125).
:::

:::{prf:proof}

We repeat the proof of {prf:ref}`thm-kte-density`. For $v_1,\dots,v_n\in H$ let $x=(v_1,\dots,v_n)\in H^n$ and let $P$ be the orthogonal projection of $H^n$ onto the closure $M$ of $\{(\rho(a)v_1,\dots,\rho(a)v_n):a\in A\}$. This subspace and its orthogonal complement are invariant under the diagonal operators with entries $\rho(a)$, so $P$ commutes with them, and its matrix entries commute with $\rho(A)$. By assumption they commute with $S$, and so $P$ commutes with the diagonal operator $D(S)$. Every coordinate of $x-Px$ is annihilated by $\rho(A)$. Hence $x=Px$ and $D(S)x=PD(S)x\in M$.
:::

For irreducible representations the commutant consists of scalars, and the theorem is {prf:ref}`thm-kte-density`. The approximating elements may have large norms. Kaplansky's theorem says that this can be avoided.

:::{prf:lemma} Simultaneous approximation
:label: lem-ueq-adjoint

Let $\mathcal{S}$ be a $*$-algebra of bounded operators on $H$, $B$ a strong limit of $\mathcal{S}$, $F\subseteq H$ finite and $\varepsilon>0$. There is $s\in\mathcal{S}$ with $\|s\xi-B\xi\|<\varepsilon$ and $\|s^*\xi-B^*\xi\|<\varepsilon$ for all $\xi\in F$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsStrongLimit.exists_approx_adjoint`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Toolkit/Foundations/Operator/KaplanskyDensity.lean#L46-L118); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.strongClosure`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Toolkit/Foundations/Operator/KaplanskyDensity.lean#L121-L155).
:::

:::{prf:proof}

The set $K$ of all families $((s\xi)_{\xi\in F},(s^*\xi)_{\xi\in F})$ with $s\in\mathcal{S}$ is a real-linear subspace of the Hilbert space $H^F\oplus H^F$. If the family of $B$ were not in its closure, there would be $((y_\xi),(z_\xi))$ such that the function

$$
q(T)=\operatorname{Re}\sum_{\xi\in F}\langle T\xi,y_\xi\rangle+\operatorname{Re}\sum_{\xi\in F}\langle T^*\xi,z_\xi\rangle=\operatorname{Re}\sum_{\xi\in F}\langle T\xi,y_\xi\rangle+\operatorname{Re}\sum_{\xi\in F}\langle Tz_\xi,\xi\rangle
$$

vanishes on $\mathcal{S}$ and not at $B$. The second expression depends only on the values of $T$ at the vectors $\xi$ and $z_\xi$, where $B$ is approximated by members of $\mathcal{S}$. So $q(B)=0$, a contradiction.
:::

It follows that the strong limits of a $*$-algebra $\mathcal{S}$ of operators form a $*$-algebra $\overline{\mathcal{S}}$. For products, given $T,T'\in\overline{\mathcal{S}}$ and vectors $\xi$, choose first $s\in\mathcal{S}$ close to $T$ at the vectors $T'\xi$, and then $s'\in\mathcal{S}$ so close to $T'$ at $\xi$ that $ss'\xi$ is close to $sT'\xi$. Clearly $\overline{\mathcal{S}}$ is closed in the norm.

:::{prf:theorem} Kaplansky's density theorem, {cite}`Kaplansky1951`
:label: thm-ueq-kaplansky

Let $\mathcal{S}$ be a norm-closed $*$-algebra of bounded operators on $H$ with $1\in\mathcal{S}$, and let $T$ be a strong limit of $\mathcal{S}$ with $\|T\|\leq1$. Then $T$ is a strong limit of the set of all $s\in\mathcal{S}$ with $\|s\|\leq1$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.exists_norm_le_one_approx`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Toolkit/Foundations/Operator/KaplanskyDensity.lean#L210-L333).
:::

:::{prf:proof}

Let $c=(1-T^*T)^{1/2}$ and $B=T(1+c)^{-1}$. These operators belong to the C*-algebra $\overline{\mathcal{S}}$. From $T^*T=(1-c)(1+c)$ we get $B^*B=(1-c)(1+c)^{-1}$ and $1+B^*B=2(1+c)^{-1}$, and therefore

$$
(1+BB^*)T=T+T(1+c)^{-2}T^*T=T(1+B^*B)=2B .
$$

For $A\in\mathcal{S}$ let $s=2(1+AA^*)^{-1}A$. Then $s\in\mathcal{S}$, and $\|s\|\leq1$ because $ss^*=g(AA^*)$ with $g(t)=4t/(1+t)^2\leq1$. Moreover,

$$
(1+AA^*)(s-T)=2A-T-AA^*T=2(A-B)+(B-A)B^*T+A(B^*-A^*)T .
$$

Since $\|(1+AA^*)^{-1}\|\leq1$ and $\|(1+AA^*)^{-1}A\|\leq\frac12$, this yields

$$
\|s\xi-T\xi\|\leq2\|(A-B)\xi\|+\|(A-B)B^*T\xi\|+\tfrac12\|(A^*-B^*)T\xi\|
$$

for $\xi\in H$. By {prf:ref}`lem-ueq-adjoint` there is $A\in\mathcal{S}$ for which the right-hand side is as small as we like for finitely many vectors $\xi$.
:::

(sec-ueq-intertwiners)=
## Intertwining operators

:::{prf:theorem} Uniqueness of cyclic representations, Theorem 6.36 of {cite}`DerezinskiGerard2013`
:label: thm-ueq-cyclic

Let $\pi$ and $\rho$ be representations of a C*-algebra $A$ on $H$ and $K$, and let $\xi\in H$ and $\eta\in K$ be vectors for which $\pi(A)\xi$ is dense in $H$ and $\rho(A)\eta$ is dense in $K$. If $\langle\pi(a)\xi,\xi\rangle=\langle\rho(a)\eta,\eta\rangle$ for all $a\in A$, then there is a unitary $U\colon H\to K$ with $U\xi=\eta$ and $U\pi(a)=\rho(a)U$ for all $a\in A$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.exists_unitary_of_cyclic`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Toolkit/Foundations/Operator/Intertwiners.lean#L34-L99).
:::

:::{prf:proof}

Since $\|\pi(a)\xi\|^2=\langle\pi(a^*a)\xi,\xi\rangle=\|\rho(a)\eta\|^2$, the map $\pi(a)\xi\mapsto\rho(a)\eta$ is well defined and isometric, and it extends to a unitary $U$ with $U\pi(a)=\rho(a)U$. Let $x=U\xi-\eta$. Then $\rho(a)x=U\pi(a)\xi-\rho(a)\eta=0$ for every $a$, so $x$ is orthogonal to $\rho(A)K$, which is dense in $K$, and $x=0$.
:::

:::{prf:theorem} Schur's lemma for two representations, Theorem 6.29 of {cite}`DerezinskiGerard2013`
:label: thm-ueq-schur

Let $\pi$ and $\rho$ be irreducible representations of a C*-algebra $A$ on $H$ and $K$. The space of bounded operators $T\colon H\to K$ with $T\pi(a)=\rho(a)T$ for all $a\in A$ is $0$, or it is $\mathbb{C}U$ for a unitary $U$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsIrreducibleAction.exists_unitary_intertwiner`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Toolkit/Foundations/Operator/Intertwiners.lean#L128-L196).
:::

:::{prf:proof}

Suppose that $T\neq0$ belongs to the space. Its adjoint intertwines $\rho$ and $\pi$. So $T^*T$ commutes with $\pi(A)$ and $TT^*$ with $\rho(A)$, and by Schur's lemma ({prf:ref}`thm-cpd-schur`) both are scalars. As $\|T^*T\|=\|T\|^2=\|TT^*\|$ and both operators are positive, the two scalars are $\|T\|^2$, and $U=\|T\|^{-1}T$ is a unitary. If $R$ is any other intertwiner, then $U^*R$ commutes with $\pi(A)$, so it is a scalar $c$ and $R=cU$.
:::

(sec-ueq-compact)=
## Compact operators in the range

:::{prf:theorem} Compact operators in the range, Theorem 2.4.9 of {cite}`Murphy1990`
:label: thm-ueq-compacts

Let $\rho$ be an irreducible representation of a C*-algebra $A$ on $H$. If $\rho(A)$ contains a nonzero compact operator, then it contains all compact operators on $H$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.IsIrreducibleAction.mem_range_of_isCompactOperator`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Toolkit/Foundations/Operator/CompactsInRange.lean#L168-L180).
:::

:::{prf:proof}

Let $\rho(a)\neq0$ be compact. Replacing $a$ by $a^*a$ we may assume that $a\geq0$. Let $c=\|\rho(a)\|/2$ and $b=f(a)$ with $f(t)=\max\{t-c,0\}$. The operator $\rho(b)=f(\rho(a))$ is self-adjoint and not zero. The function $e(t)=t/\max\{t,c\}$ is $1$ where $f$ does not vanish, so the compact operator $e(\rho(a))$ acts as the identity on the closure $V$ of the range of $\rho(b)$. Hence $V$ has finite dimension ({prf:ref}`lem-lim-compact-fixed-range`).

Choose $w\in H$ with $v=\rho(b)w\neq0$. Then $\theta_{v,v}=\rho(b)\theta_{w,w}\rho(b)$. By {prf:ref}`thm-kte-density`, applied to an orthonormal basis of $V$, there are $d\in A$ for which $\rho(d)$ is as close to $\theta_{w,w}$ on the unit ball of $V$ as we like. Then $\rho(bdb)$ is close to $\theta_{v,v}$ in norm. Since $\rho(A)$ is closed by {prf:ref}`thm-ueq-minimal-lift`, it contains $\theta_{v,v}$. Given $p,q\in H$, there are $a_1,a_2\in A$ with $\rho(a_1)v=p$ and $\rho(a_2)v=q$ by Kadison's transitivity theorem ({prf:ref}`cor-kte-algebraic`), and $\theta_{p,q}=\rho(a_1)\theta_{v,v}\rho(a_2)^*\in\rho(A)$. So $\rho(A)$ contains the operators of rank one, and by {prf:ref}`lem-lim-compacts-from-rank-one` all compact operators.
:::

(sec-ueq-pure-states)=
## The theorems of Glimm, Kadison and Farah

:::{prf:lemma} Density for two inequivalent representations
:label: lem-ueq-disjoint-density

Let $\pi$ and $\rho$ be irreducible representations of a unital C*-algebra $A$ on $H$ and $K$ that are not unitarily equivalent, $X\in B(H)$ and $Y\in B(K)$ with $\|X\|\leq1$ and $\|Y\|\leq1$, $\xi\in H$, $\eta\in K$ and $\varepsilon>0$. There is $a\in A$ with $\|a\|\leq1$, $\|\pi(a)\xi-X\xi\|<\varepsilon$ and $\|\rho(a)\eta-Y\eta\|<\varepsilon$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.exists_norm_le_one_of_disjoint`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Toolkit/Foundations/Operator/DisjointRepresentations.lean#L99-L197).
:::

:::{prf:proof}

Let $\sigma=\pi\oplus\rho$ on $H\oplus K$. The entries of a $2\times2$ matrix of operators that commutes with $\sigma(A)$ are intertwiners. The diagonal ones are scalars, and the others vanish by {prf:ref}`thm-ueq-schur`. So the operators that commute with $\sigma(A)$ are the operators $c\oplus d$ with $c,d\in\mathbb{C}$, and $X\oplus Y$ commutes with them. By {prf:ref}`thm-ueq-bicommutant`, $X\oplus Y$ is a strong limit of $\sigma(A)$, which is a norm-closed $*$-algebra by {prf:ref}`thm-ueq-minimal-lift` and contains the identity. By {prf:ref}`thm-ueq-kaplansky` there is $s\in\sigma(A)$ with $\|s\|\leq1$ and $\|s(\xi,\eta)-(X\xi,Y\eta)\|<\varepsilon$, and by {prf:ref}`thm-ueq-minimal-lift` there is $a\in A$ with $\sigma(a)=s$ and $\|a\|=\|s\|$.
:::

:::{prf:theorem} Glimm–Kadison, Corollaries 8 and 9 of {cite}`GlimmKadison1960`
:label: thm-ueq-glimm-kadison

Let $f$ and $g$ be pure states of a unital C*-algebra $A$.

- (a) The Gelfand–Naimark–Segal representations of $f$ and $g$ are unitarily equivalent if and only if there is a unitary $v\in A$ with $f(a)=g(v^*av)$ for all $a\in A$.

- (b) If they are not unitarily equivalent, then $\|f-g\|=2$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.glimmKadison_corollary_8_pure_state_conjugacy`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/DixmierSpectra260926319v2/Certificate/PureStateOrbitPublishedResults.lean#L76-L113); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.glimmKadison_corollary_9_pure_state_norm_lt_two`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/DixmierSpectra260926319v2/Certificate/PureStateOrbitPublishedResults.lean#L119-L145); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.pureState_norm_sub_eq_two_of_not_gns_equivalent`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/DixmierSpectra260926319v2/Certificate/PureStateOrbitPublishedResults.lean#L276-L287).
:::

:::{prf:proof}

Let $\pi_f$ and $\pi_g$ be the representations and $\xi_f$ and $\xi_g$ their cyclic unit vectors. If $U$ is a unitary with $U\pi_f(a)=\pi_g(a)U$ for all $a$, then $U\xi_f$ and $\xi_g$ are unit vectors in the space of the irreducible representation $\pi_g$. By {prf:ref}`thm-kte-unitary-transitivity` there is a unitary $v\in A$ with $\pi_g(v)\xi_g=U\xi_f$, and

$$
f(a)=\langle\pi_g(a)U\xi_f,U\xi_f\rangle=\langle\pi_g(v^*av)\xi_g,\xi_g\rangle=g(v^*av).
$$

Conversely, if $f(a)=g(v^*av)$ for all $a$, then $f$ is the state of the vector $\pi_g(v)\xi_g$, which is cyclic for $\pi_g$, and {prf:ref}`thm-ueq-cyclic` applies.

Suppose that $\pi_f$ and $\pi_g$ are not equivalent, and let $\delta>0$. {prf:ref}`lem-ueq-disjoint-density`, for $X=1$ and $Y=-1$, gives $a\in A$ with $\|a\|\leq1$, $\|\pi_f(a)\xi_f-\xi_f\|<\delta$ and $\|\pi_g(a)\xi_g+\xi_g\|<\delta$. Then $|f(a)-1|<\delta$ and $|g(a)+1|<\delta$, so $\|f-g\|\geq2-2\delta$. On the other hand $\|f-g\|\leq2$.
:::

A C*-algebra $A$ without unit is treated through its unitisation. A pure state $f$ of $A$ extends to the pure state $\widetilde f(a+\lambda1)=f(a)+\lambda$ of $\widetilde A$, the representation of $\widetilde f$ is the extension of that of $f$, and the extensions of two representations have the same intertwiners as the representations. So $f$ and $g$ are equivalent if and only if $\widetilde f(b)=\widetilde g(v^*bv)$ for a unitary $v\in\widetilde A$ and all $b\in\widetilde A$.

:::{prf:theorem} Farah, Proposition 7 of {cite}`Farah2011`
:label: thm-ueq-farah

Let $A$ be a separable C*-algebra, with unit or not, and $P(A)$ the space of its pure states with the weak* topology. The set of all $(f,g)\in P(A)\times P(A)$ with unitarily equivalent Gelfand–Naimark–Segal representations is a countable union of closed subsets of $P(A)\times P(A)$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.farah_proposition_7_pure_state_equivalence_closed_cover`](https://github.com/eulogica/PaperFormalizerToolkit/blob/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Papers/DixmierSpectra260926319v2/Certificate/PureStateOrbitPublishedResults.lean#L210-L234).
:::

:::{prf:proof}

By the preceding remarks we may replace $f$ and $g$ by their extensions to $\widetilde A$, which depend continuously on $f$ and $g$. So let $A$ be unital. Let $(w_n)$ be a dense sequence in the unitary group of $A$, and let $C_n$ be the set of all $(f,g)$ with $|f(b)-g(w_n^*bw_n)|\leq1$ for all $b\in A$ with $\|b\|\leq1$. It is closed, as an intersection of closed sets.

If $(f,g)\in C_n$, then $f$ and the pure state $g_n(b)=g(w_n^*bw_n)$ are at distance at most $1$, so they are equivalent by {prf:ref}`thm-ueq-glimm-kadison`(b), and $g_n$ is equivalent to $g$ by (a). Conversely, let $f$ and $g$ be equivalent and $f(b)=g(v^*bv)$ for a unitary $v$. Choose $n$ with $\|v-w_n\|\leq\frac12$. For $\|b\|\leq1$ we have

$$
\|v^*bv-w_n^*bw_n\|=\|(v-w_n)^*bv+w_n^*b(v-w_n)\|\leq2\|v-w_n\|\leq1,
$$

so $(f,g)\in C_n$.
:::

The unitary group of a separable unital C*-algebra is a Polish group for the norm, and it acts continuously on the Polish space of pure states. By {prf:ref}`thm-ueq-glimm-kadison` and {prf:ref}`thm-ueq-farah` equivalence of pure states is an $F_\sigma$ orbit relation of this action. In this form the relation enters the proof of {prf:ref}`thm-dsp-ch-spectra`.

% formalisation-note
Every theorem and lemma of this entry is proved in Lean in the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/acd74a46de479440dfc91f5da8ca53ea11dd6b41/Toolkit/Foundations/Operator) (commit `acd74a4`, Lean 4.33.0 with Mathlib), in the files `StarHomLift`, `Bicommutant`, `KaplanskyDensity`, `Intertwiners`, `CompactsInRange` and `DisjointRepresentations` of `Toolkit/Foundations/Operator`, and the theorems of Glimm, Kadison and Farah in `PureStateOrbitPublishedResults`, in the folder of the paper on Dixmier's problem. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In Lean inner products are linear in the second variable, and unitary equivalence of two irreducible representations enters {prf:ref}`lem-ueq-disjoint-density` as the existence of a nonzero intertwining operator, which is the same by {prf:ref}`thm-ueq-schur`. The proofs replace axioms of an earlier version of the formalisation of {cite}`LupiniDixmierSpectra2026`, where the results are quoted as {prf:ref}`thm-dsp-gns-uniqueness`, {prf:ref}`thm-dsp-schur-intertwiners`, {prf:ref}`thm-dsp-glimm-kadison-conjugacy` and {prf:ref}`thm-dsp-farah-fsigma`.
