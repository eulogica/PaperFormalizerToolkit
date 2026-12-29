---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-sqs-square-summable-product-states)=
# Product states and square summable sequences

Two sequences of numbers in the unit interval are called equivalent if their difference is square summable. This equivalence relation $E_{\ell^2}$ is the simplest one to which Hjorth's theory of turbulence applies {cite}`Hjorth2000`. A Borel map that is constant on its classes, and also a Borel map that sends its classes into countable sets, is constant on a large set. So the classes of $E_{\ell^2}$ cannot be described by simple invariants, and not even by countable sets of invariants.

Farah found this relation in the spectra of C*-algebras (Theorem 6 of {cite}`Farah2011`). A sequence of angles gives unit vectors in $\mathbb{C}^2$, and the product of their vector states is a pure state of the CAR algebra $M_{2^\infty}$. Two such product states have equivalent representations if and only if the sequences of angles are equivalent. By Glimm's theorem the relation $E_{\ell^2}$ is therefore contained in the spectrum of every separable C*-algebra that is not of type I. This gives information in both directions. No such spectrum is reducible to an equivalence relation with countable classes. On the other hand, the rigidity of the spectrum of the CAR algebra under actions of groups with property (T) carries over to $E_{\ell^2}$.

This entry has complete proofs. The theorem on Borel maps, {prf:ref}`thm-sqs-translations`, is the case of Hjorth's theorem that is needed here, and it is proved directly with Baire category.

This entry contains:

- [](#sec-sqs-products): product states and their equivalence ({prf:ref}`thm-sqs-product-states` and {prf:ref}`thm-sqs-equivalence`) and the reduction of $E_{\ell^2}$ to spectra ({prf:ref}`thm-sqs-reduction`);

- [](#sec-sqs-translations): Borel maps with countably many values on small translations ({prf:ref}`thm-sqs-translations`);

- [](#sec-sqs-consequences): relations with countable classes ({prf:ref}`thm-sqs-not-countable`), rigidity ({prf:ref}`thm-sqs-rigidity`) and incomparable spectra ({prf:ref}`cor-sqs-incomparable`).

For a C*-algebra $A$ let $P(A)$ be the space of its pure states with the weak* topology, and $F_A$ the relation on $P(A)$ of having unitarily equivalent Gelfand–Naimark–Segal representations. If $A$ is separable, $P(A)$ is a Polish space. By {prf:ref}`prop-dsp-gns-presentation` the relation $F_A$ is Borel bireducible with unitary equivalence of irreducible representations of $A$ on fixed Hilbert spaces.

(sec-sqs-products)=
## Product states

Put $\zeta(t)=(\cos t,\sin t)\in\mathbb{C}^2$ for $t\in\mathbb{R}$. Then $\zeta(t)$ is a unit vector and $\langle\zeta(s),\zeta(t)\rangle=\cos(s-t)$. For $x\in\mathbb{R}^{\mathbb{N}}$ let

$$
\xi_n(x)=\zeta(x(0))\otimes\cdots\otimes\zeta(x(n-1))\in(\mathbb{C}^2)^{\otimes n}=\mathbb{C}^{2^n},
$$

so that $\langle\xi_n(x),\xi_n(y)\rangle=\prod_{k<n}\cos(x(k)-y(k))$. The CAR algebra $M_{2^\infty}$ is the closure of the union of the images of the inclusions $\iota_n\colon M_{2^n}(\mathbb{C})\to M_{2^\infty}$, where $\iota_{n+1}(m\otimes1)=\iota_n(m)$.

:::{prf:definition} The relation of $\ell^2$
:label: def-sqs-relation

The equivalence relation $E_{\ell^2}$ on the compact space $[0,1]^{\mathbb{N}}$ is given by $x\mathrel{E_{\ell^2}}y$ if $\sum_k(x(k)-y(k))^2<\infty$.

Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.ellTwoRelation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/DixmierSpectra260926319v2/Certificate/CARProductStates.lean#L585-L585).
:::

:::{prf:theorem} Product states
:label: thm-sqs-product-states

For every $x\in\mathbb{R}^{\mathbb{N}}$ there is a pure state $\omega_x$ of $M_{2^\infty}$ with

$$
\omega_x(\iota_n(m))=\langle m\,\xi_n(x),\xi_n(x)\rangle\qquad(n\in\mathbb{N},\ m\in M_{2^n}(\mathbb{C})).
$$

The map $x\mapsto\omega_x$ is continuous.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.productPureState`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/DixmierSpectra260926319v2/Certificate/CARProductStates.lean#L222-L222); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.productPureState_apply`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/DixmierSpectra260926319v2/Certificate/CARProductStates.lean#L224-L226); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.continuous_productPureState`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/DixmierSpectra260926319v2/Certificate/CARProductStates.lean#L229-L244).
:::

:::{prf:proof}

Since $\zeta(x(n))$ is a unit vector, $\langle(m\otimes1)\xi_{n+1}(x),\xi_{n+1}(x)\rangle=\langle m\,\xi_n(x),\xi_n(x)\rangle$. So the formula defines a unital positive functional on the union of the algebras $\iota_n(M_{2^n}(\mathbb{C}))$, and it extends to exactly one state $\omega_x$ of $M_{2^\infty}$. Let $p_n$ be the image under $\iota_n$ of the projection onto the line of $\xi_n(x)$. If $f$ is a state with $f(p_n)=1$, then $f(a)=f(p_nap_n)$ for all $a$ by the Cauchy–Schwarz inequality, and

$$
p_n\iota_n(m)p_n=\langle m\,\xi_n(x),\xi_n(x)\rangle p_n
$$

shows that $f=\omega_x$ on $\iota_n(M_{2^n}(\mathbb{C}))$. Suppose that $\omega_x=sf_1+tf_2$ with states $f_i$, $s,t>0$ and $s+t=1$. Since $\omega_x(p_n)=1$, we have $f_i(p_n)=1$ for all $n$, and thus $f_i=\omega_x$. So $\omega_x$ is pure. For $a=\iota_n(m)$ the number $\omega_x(a)$ depends continuously on the first $n$ terms of $x$. Every $a\in M_{2^\infty}$ is a norm limit of such elements, and $|\omega_x(a)-\omega_x(b)|\leq\|a-b\|$, so $x\mapsto\omega_x(a)$ is continuous for every $a$.
:::

The equivalence of two product states depends on the products of the cosines. The following lemma is about these products.

:::{prf:lemma} Products of cosines
:label: lem-sqs-cosines

Let $d\in\mathbb{R}^{\mathbb{N}}$ with $|d(k)|\leq1$ for all $k$.

- (a) If $\sum_kd(k)^2<\infty$, then there is $c>0$ with $\prod_{k<n}\cos d(k)\geq c$ for all $n$.

- (b) If there is $c>0$ with $\prod_{k<n}\cos^2d(k)\geq c$ for all $n$, then $\sum_kd(k)^2<\infty$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.exists_le_prod_cos`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/DixmierSpectra260926319v2/Certificate/CARProductStates.lean#L330-L360); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.summable_sq_of_le_prod_cos_sq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/DixmierSpectra260926319v2/Certificate/CARProductStates.lean#L546-L570).
:::

:::{prf:proof}

For $|t|\leq1$ we have $\cos t\geq1-\frac{t^2}{2}\geq\frac12$. (a) Choose $N$ with $\sum_{k\geq N}d(k)^2<1$. By the inequality $\prod_k(1-a_k)\geq1-\sum_ka_k$ for numbers $a_k\in[0,1]$,

$$
\prod_{N\leq k<n}\cos d(k)\geq\prod_{N\leq k<n}\Bigl(1-\frac{d(k)^2}{2}\Bigr)\geq1-\frac12\sum_{k\geq N}d(k)^2\geq\frac12 .
$$

So $c=\frac12\prod_{k<N}\cos d(k)$ has the required property. (b) From $\cos^2t=1-\sin^2t\leq e^{-\sin^2t}$ we get $\sum_{k<n}\sin^2d(k)\leq\log(1/c)$ for all $n$. Since $|t|\leq\frac{\pi}{2}|\sin t|$ for $|t|\leq\frac\pi2$, it follows that $\sum_kd(k)^2\leq\frac{\pi^2}{4}\log(1/c)$.
:::

:::{prf:theorem} Equivalence of product states, Theorem 6 of {cite}`Farah2011`
:label: thm-sqs-equivalence

Let $x,y\in\mathbb{R}^{\mathbb{N}}$ with $|x(k)-y(k)|\leq1$ for all $k$. The Gelfand–Naimark–Segal representations of $\omega_x$ and $\omega_y$ are unitarily equivalent if and only if $\sum_k(x(k)-y(k))^2<\infty$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.pureStateGNSEquivalent_productPureState_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/DixmierSpectra260926319v2/Certificate/CARProductStates.lean#L574-L581).
:::

:::{prf:proof}

Put $d=x-y$.

*Square summable differences.* Let $c>0$ be as in {prf:ref}`lem-sqs-cosines`(a). For $n\in\mathbb{N}$ put $\xi=\xi_n(x)$, $\eta=\xi_n(y)$ and $\gamma=\langle\xi,\eta\rangle=\prod_{k<n}\cos d(k)\geq c$. For $m\in M_{2^n}(\mathbb{C})$ we have

$$
\langle m\xi,\xi\rangle-\langle m\eta,\eta\rangle=\tfrac12\langle m(\xi+\eta),\xi-\eta\rangle+\tfrac12\langle m(\xi-\eta),\xi+\eta\rangle,
$$

and $\|\xi+\eta\|^2\|\xi-\eta\|^2=(2+2\gamma)(2-2\gamma)$. So this number has absolute value at most $2\sqrt{1-\gamma^2}\,\|m\|\leq2\sqrt{1-c^2}\,\|m\|$. The union of the algebras $\iota_n(M_{2^n}(\mathbb{C}))$ is dense, and hence $\|\omega_x-\omega_y\|\leq2\sqrt{1-c^2}<2$. By {prf:ref}`thm-ueq-glimm-kadison`(b) the representations are equivalent.

*Equivalent states.* By {prf:ref}`thm-ueq-glimm-kadison`(a) there is $v\in M_{2^\infty}$ with $\|v\|=1$ and $\omega_x(a)=\omega_y(v^*av)$ for all $a$. Choose $N$ and $w=\iota_N(m)$ with $\|v-w\|\leq\frac18$. For $n\geq N$ let $q_n\in M_{2^\infty}$ be the projection $\iota_n(1\otimes P_N\otimes\cdots\otimes P_{n-1})$, where $1$ is the unit of $M_{2^N}(\mathbb{C})$ and $P_k$ is the projection of $\mathbb{C}^2$ onto the line of $\zeta(x(k))$. Then $\omega_x(q_n)=1$. The element $w$ commutes with $q_n$, and

$$
\omega_y(w^*q_nw)=\omega_y(w^*w)\prod_{N\leq k<n}\langle P_k\zeta(y(k)),\zeta(y(k))\rangle=\omega_y(w^*w)\prod_{N\leq k<n}\cos^2d(k).
$$

On the other hand $\|v^*q_nv-w^*q_nw\|\leq\|v-w\|(\|v\|+\|w\|)\leq\frac18\bigl(2+\frac18\bigr)<\frac12$, so

$$
\frac12\leq\omega_y(v^*q_nv)-\frac12\leq\omega_y(w^*q_nw)\leq\Bigl(\frac98\Bigr)^2\prod_{N\leq k<n}\cos^2d(k).
$$

The products are bounded away from $0$, and {prf:ref}`lem-sqs-cosines`(b) for the sequence $k\mapsto d(N+k)$ shows that $\sum_kd(k)^2<\infty$.
:::

:::{prf:theorem} Reduction to spectra
:label: thm-sqs-reduction

There is a continuous map $\Phi\colon[0,1]^{\mathbb{N}}\to P(M_{2^\infty})$ such that $x\mathrel{E_{\ell^2}}y$ if and only if $\Phi(x)$ and $\Phi(y)$ have unitarily equivalent representations. If $A$ is a separable C*-algebra that is not of type I, then $E_{\ell^2}\leq_BF_A$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.exists_continuous_reduction_ellTwoRelation_car`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/DixmierSpectra260926319v2/Certificate/CARProductStates.lean#L589-L600); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.borelReduces_ellTwoRelation_of_not_isTypeI`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/DixmierSpectra260926319v2/Certificate/EllTwoRelation.lean#L48-L53).
:::

:::{prf:proof}

The first part is {prf:ref}`thm-sqs-product-states` and {prf:ref}`thm-sqs-equivalence`, because $|x(k)-y(k)|\leq1$ for $x,y\in[0,1]^{\mathbb{N}}$. The second part follows by composition with the continuous reduction of $F_{M_{2^\infty}}$ to $F_A$ from {prf:ref}`thm-gdi-reduction`.
:::

(sec-sqs-translations)=
## Small translations

The group $\ell^2$ acts on the Polish space $\mathbb{R}^{\mathbb{N}}$ by translations. Its orbits are meagre and dense. Moreover, from a point one can reach a dense subset of a neighbourhood by a sequence of arbitrarily small steps without leaving a slightly larger neighbourhood. Hjorth called such actions turbulent, and he proved that a Borel map which sends the orbits of a turbulent action into the classes of an equivalence relation that is classifiable by countable structures sends a comeagre set into one class {cite}`Hjorth2000`. The theorem in this section is a version for countable sets of values. Only the translations by the elements of a box are used.

:::{prf:theorem} Small translations
:label: thm-sqs-translations

Let $\varepsilon(n)>0$ for $n\in\mathbb{N}$, let $Y$ be a countably separated measurable space, and let $f\colon\mathbb{R}^{\mathbb{N}}\to Y$ be a Borel map. Suppose that for every $x\in\mathbb{R}^{\mathbb{N}}$ the set

$$
\bigl\{f(x+s):s\in\mathbb{R}^{\mathbb{N}},\ |s(n)|\leq\varepsilon(n)\text{ for all }n\bigr\}
$$

is countable. Then there are a nonempty open set $O\subseteq\mathbb{R}^{\mathbb{N}}$ and $y\in Y$ such that $f(z)=y$ for all $z$ in a comeagre subset of $O$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.exists_open_eventually_eq_of_countable_smallTranslations`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Toolkit/Foundations/Topology/SmallTranslations.lean#L305-L388).
:::

:::{prf:proof}

Let $T=[-1,1]^{\mathbb{N}}$, and for $x\in\mathbb{R}^{\mathbb{N}}$ and $t\in T$ let $x\cdot t$ be the sequence $x(n)+\varepsilon(n)t(n)$. The map $(x,t)\mapsto(x\cdot t,t)$ is a homeomorphism of $\mathbb{R}^{\mathbb{N}}\times T$, so $(x,t)\mapsto x\cdot t$ is continuous and open. By {prf:ref}`prop-bgt-meagre-open-maps` and {prf:ref}`thm-cuc-kuratowski-ulam`, for every comeagre set $R\subseteq\mathbb{R}^{\mathbb{N}}$ and for all $x$ in a comeagre set, the set $\{t\in T:x\cdot t\in R\}$ is comeagre. We say that a statement holds for almost all points if it holds on a comeagre set.

*Step 1: a set of directions.* Let $x\in\mathbb{R}^{\mathbb{N}}$. The map $t\mapsto f(x\cdot t)$ is Borel and has countably many values. Points of $Y$ are measurable, so $T$ is the union of countably many Borel sets on each of which the map is constant. One of them is not meagre, and by its Baire property it is comeagre in some nonempty open set. We may take this set from a countable basis of $T$. So for some nonempty basic open set $V$ the point $x$ is in the set $A_V$ of all $x$ for which $t\mapsto f(x\cdot t)$ is constant on a comeagre subset of $V$. As there are countably many sets $V$, some $A_V$ is not meagre. Fix this $V$. Let $G$ be the union of all basic open sets of $\mathbb{R}^{\mathbb{N}}$ in which $A_V$ is meagre. Then $A_V\cap G$ is meagre. If $G$ were dense, its complement would be nowhere dense and $A_V$ would be meagre. So there is a nonempty open set $W$ that is disjoint from $G$, and $A_V\cap W'$ is not meagre for any nonempty open set $W'\subseteq W$. We take $W$ convex. Fix $t_0\in V$, and let $O=\{x\cdot t_0:x\in W\}$. This is a nonempty open set.

*Step 2: a decision for each set.* Let $B\subseteq Y$ be measurable. We claim that $f(z)\in B$ for almost all $z\in O$, or $f(z)\notin B$ for almost all $z\in O$. Let $U$ be open such that $f^{-1}(B)\mathbin{\triangle}U$ is meagre, and let $U'$ be the complement of the closure of $U$. Then $U\cup U'$ is open and dense. We say that $x$ *avoids* $U$ if $x\cdot t\notin U$ for all $t\in V$, and similarly for $U'$. The set of the points that do not avoid $U$ is open, and the same is true for $U'$.

(i) Every $x\in W$ avoids $U$ or avoids $U'$. Otherwise there are $t_1,t_2\in V$ with $x\cdot t_1\in U$ and $x\cdot t_2\in U'$, and then $z\cdot t_1\in U$ and $z\cdot t_2\in U'$ for all $z$ in a nonempty open set $W'\subseteq W$. Since $A_V\cap W'$ is not meagre, it contains a point $z$ such that for almost all $t\in T$ we have $f(z\cdot t)\in B$ if and only if $z\cdot t\in U$. The sets $\{t\in V:z\cdot t\in U\}$ and $\{t\in V:z\cdot t\in U'\}$ are open and not empty. So $f(z\cdot t)\in B$ for almost all $t$ in the first set and $f(z\cdot t)\notin B$ for almost all $t$ in the second one. This contradicts $z\in A_V$.

(ii) All points of $W$ avoid $U$, or all points of $W$ avoid $U'$. Otherwise there are $x_1,x_2\in W$ and $t_1,t_2\in V$ with $x_1\cdot t_1\in U'$ and $x_2\cdot t_2\in U$. If we replace all but finitely many terms of $x_1$ by those of $x_2$, we obtain points that converge to $x_1$. So we may assume that $v=x_1-x_2$ has only finitely many nonzero terms. Let $w(n)=v(n)/\varepsilon(n)$. The set $V$ contains a point $t$ with $|t(n)|<1$ for all $n$. As $w$ has finitely many nonzero terms, there are a positive integer $K$ and a nonempty open set $V'\subseteq V$ such that $t-\frac1Kw\in V$ for all $t\in V'$. If $p$ is close to $x_2$, then $p$ and $p+v$ are in $W$, $p\cdot t_2\in U$ and $(p+v)\cdot t_1\in U'$. Let $p_i=p+\frac iKv$ for $0\leq i\leq K$. For almost all $p$ and for all $i$ we have $p_i\cdot t\in U\cup U'$ for almost all $t$. Fix $p$ with all these properties. By convexity $p_i\in W$ for all $i$. The point $p_0=p$ does not avoid $U$, so by (i) it avoids $U'$. Suppose that $p_i$ avoids $U'$ and $i<K$. Then there is $t\in V'$ with $p_i\cdot t\in U$. For $t'=t-\frac1Kw\in V$ we have $p_{i+1}\cdot t'=p_i\cdot t\in U$. So $p_{i+1}$ does not avoid $U$, and by (i) it avoids $U'$. By induction $p_K=p+v$ avoids $U'$, but $(p+v)\cdot t_1\in U'$. This is a contradiction.

If all points of $W$ avoid $U$, then $O\cap U=\emptyset$, and $f(z)\notin B$ for almost all $z\in O$. If they avoid $U'$, then $O\cap U'=\emptyset$, so almost all $z\in O$ are in $U$ and satisfy $f(z)\in B$.

*Step 3: the value.* Let $(B_j)$ be a sequence of measurable sets that separates the points of $Y$. By Step 2 there is a comeagre subset of $O$ such that for every $j$ either all its points are mapped into $B_j$ or none. On this set $f$ is constant.
:::

(sec-sqs-consequences)=
## Consequences

:::{prf:theorem} Relations with countable classes
:label: thm-sqs-not-countable

Let $F$ be an equivalence relation with countable classes on a countably separated measurable space.

- (a) There is no Borel reduction of $E_{\ell^2}$ to $F$.

- (b) If $A$ is a separable C*-algebra that is not of type I, then there is no Borel reduction of $F_A$ to $F$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.not_borelReduces_ellTwoRelation_of_countable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/DixmierSpectra260926319v2/Certificate/EllTwoRelation.lean#L125-L144); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.not_borelReduces_pureState_of_countable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/DixmierSpectra260926319v2/Certificate/EllTwoRelation.lean#L149-L155).
:::

:::{prf:proof}

(a) Let $g\colon[0,1]^{\mathbb{N}}\to Y$ be a Borel reduction to $F$. For $z\in\mathbb{R}^{\mathbb{N}}$ let $\kappa(z)\in[0,1]^{\mathbb{N}}$ be the sequence of the numbers $\min(\max(z(n),0),1)$. The map $\kappa$ is continuous. Let $\varepsilon(n)=\frac1{n+1}$. If $|s(n)|\leq\varepsilon(n)$ for all $n$, then $|\kappa(z+s)(n)-\kappa(z)(n)|\leq\varepsilon(n)$, and so $\kappa(z+s)\mathrel{E_{\ell^2}}\kappa(z)$. Hence $g(\kappa(z+s))$ is in the $F$-class of $g(\kappa(z))$, which is countable. By {prf:ref}`thm-sqs-translations` the map $g\circ\kappa$ is constant on a comeagre subset of a nonempty open set $O$. So $\kappa$ maps this set into the $E_{\ell^2}$-class of one point $a\in[0,1]^{\mathbb{N}}$.

Consider the set $G$ of all $z\in\mathbb{R}^{\mathbb{N}}$ with $|\kappa(z)(n)-a(n)|>\frac13$ for infinitely many $n$. It is the intersection of the open sets $G_N=\bigcup_{n\geq N}\{z:|\kappa(z)(n)-a(n)|>\frac13\}$. For every $n$ one of the numbers $0$ and $1$ has distance greater than $\frac13$ from $a(n)$. Every $z$ is a limit of points that differ from $z$ in one term with index $n\geq N$ and are in $G_N$, so $G_N$ is dense. Thus $G$ is comeagre, and it meets the comeagre subset of $O$ above. But $\kappa(z)$ is not equivalent to $a$ for $z\in G$. This is a contradiction.

(b) By {prf:ref}`thm-sqs-reduction` we have $E_{\ell^2}\leq_BF_A$. So a Borel reduction of $F_A$ to $F$ would give one of $E_{\ell^2}$ to $F$.
:::

Part (b) strengthens Glimm's theorem that $F_A$ is not smooth. Kerr, Li and Pichot proved that $F_A$ is not even classifiable by countable structures (Theorem 2.8 of {cite}`KerrLiPichot2010`). The proof of this uses the theory of turbulence in general and is not given here.

:::{prf:theorem} Rigidity, Corollary 11.2 of {cite}`LupiniDixmierSpectra2026`
:label: thm-sqs-rigidity

Let a countable group $\Lambda$ with property (T) act by Borel automorphisms on a standard Borel probability space $(X,\mu)$ without atoms, preserving $\mu$ and acting ergodically. Let $S\subseteq X$ be a Borel set with $\mu(S)>0$, and let $f\colon S\to[0,1]^{\mathbb{N}}$ be a Borel map with $f(x)\mathrel{E_{\ell^2}}f(gx)$ whenever $g\in\Lambda$ and $x,gx\in S$. Then one class of $E_{\ell^2}$ contains $f(x)$ for almost every $x\in S$. In particular the orbit relation of $\Lambda$ on $X$ is not Borel reducible to $E_{\ell^2}$, and neither is $E_\infty$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.collapsingMeasure_ellTwoRelation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/DixmierSpectra260926319v2/Certificate/EllTwoRelation.lean#L199-L206); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.CollapsingMeasure.not_borelReduces`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/DixmierSpectra260926319v2/Certificate/CollapsingMeasure.lean#L70-L75); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.not_borelReduces_paperEInfinity_ellTwoRelation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/DixmierSpectra260926319v2/Certificate/EllTwoRelation.lean#L285-L290).
:::

:::{prf:proof}

The CAR algebra is the closure of an increasing union of matrix algebras that contain the unit, so it has an averaging by {prf:ref}`thm-air-af`. By {prf:ref}`prop-air-hypotheses` it satisfies the hypotheses of {prf:ref}`thm-dsp-collapse`. Let $\Phi$ be the continuous reduction of $E_{\ell^2}$ to $F_{M_{2^\infty}}$ from {prf:ref}`thm-sqs-reduction`. By {prf:ref}`cor-dsp-positive-restrictions` almost all of the states $\Phi(f(x))$ with $x\in S$ are equivalent to each other. Since $\Phi$ is a reduction, almost all $f(x)$ are in one class of $E_{\ell^2}$. If $f\colon X\to[0,1]^{\mathbb{N}}$ is a reduction of the orbit relation, it follows that almost all points of $X$ are in one orbit. But orbits are countable, so they are null sets.

For the last assertion let $\Lambda=\mathrm{SL}_3(\mathbb{Z})$, which has property (T) by {prf:ref}`thm-dsp-kazhdan-sl3`, and let $X$ be the compact group $\varprojlim_n\Lambda/\Lambda_n$ of {prf:ref}`def-dsp-dyadic-crossed-product` with its Haar measure. By {prf:ref}`lem-dsp-compact-action` the action by translations is ergodic, and there are no atoms. The orbit relation is Borel reducible to $E_\infty$ by {prf:ref}`thm-cuc-universal`. So $E_\infty$ is not reducible to $E_{\ell^2}$.
:::

Thomas proved earlier that $E_\infty$ is not reducible to $E_{\ell^2}$ (Theorem 6.12 of {cite}`Thomas2015`). As Lupini explains, the statement on Borel maps also follows from the vanishing of the first cohomology of actions of groups with property (T).

:::{prf:corollary} Incomparable spectra, Corollary 11.3 of {cite}`LupiniDixmierSpectra2026`
:label: cor-sqs-incomparable

Let $D$ be a separable unital C*-algebra that has an averaging and is not of type I, for example the CAR algebra. Let $R$ be the orbit relation of an ergodic action of a countable group with property (T) by measure-preserving Borel automorphisms of a standard Borel probability space without atoms. Then

$$
R\not\leq_BF_D,\qquad F_D\not\leq_BR,\qquad E_\infty\not\leq_BF_D,\qquad F_D\not\leq_BE_\infty.
$$

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.pureState_incomparable_orbit`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/DixmierSpectra260926319v2/Certificate/EllTwoRelation.lean#L213-L223); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.pureState_incomparable_paperEInfinity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/DixmierSpectra260926319v2/Certificate/EllTwoRelation.lean#L296-L306); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.hasTraceAveraging_car`](https://github.com/eulogica/PaperFormalizerToolkit/blob/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/DixmierSpectra260926319v2/Certificate/EllTwoRelation.lean#L160-L167).
:::

:::{prf:proof}

The first relation is {prf:ref}`cor-dsp-positive-restrictions`, whose hypotheses are satisfied by {prf:ref}`prop-air-hypotheses`. The third one follows from the first one for the action of $\mathrm{SL}_3(\mathbb{Z})$ in the proof of {prf:ref}`thm-sqs-rigidity`. The classes of $R$ and $E_\infty$ are countable, so the other two relations are cases of {prf:ref}`thm-sqs-not-countable`(b).
:::

:::{prf:remark} Nuclear C*-algebras
:label: rem-sqs-nuclear

By {prf:ref}`thm-air-af` the corollary applies to every separable unital AF algebra that is not of type I. Lupini states it for all separable nuclear C*-algebras that are not of type I. This follows from {prf:ref}`cor-sqs-incomparable` for unital algebras by Haagerup's theorem that nuclear C*-algebras have positive approximate diagonals, see {prf:ref}`rem-air-nuclear`; that theorem is not formalised.
:::

% formalisation-note
Every theorem of this entry is proved in Lean in the PaperFormalizer toolkit ([commit `105b2cf`](https://github.com/eulogica/PaperFormalizerToolkit/tree/105b2cf1eaceb0ab0a80f5a7dc0f96480b396c1f/Papers/DixmierSpectra260926319v2/Certificate), Lean 4.33.0 with Mathlib), in `SmallTranslations` of `Toolkit/Foundations/Topology` and in `CARProductStates` and `EllTwoRelation` of `Papers/DixmierSpectra260926319v2/Certificate`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In {prf:ref}`thm-sqs-not-countable` the relation $F$ is only assumed to be reflexive, and it need not be symmetric or transitive. The spaces of pure states carry the Borel $\sigma$-algebra of the weak* topology.
