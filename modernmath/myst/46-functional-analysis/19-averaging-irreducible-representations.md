---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-air-averaging)=
# Averaging in irreducible representations

Let $D$ be a unital C*-algebra and let $\pi$ be a representation of $D$ on a Hilbert space $H$. A finite family $b=(b_1,\ldots,b_k)$ in $D$ with $\sum_jb_j^*b_j=1$ defines a map

$$
\mathcal{A}_b^\pi(T)=\sum_{j=1}^k\pi(b_j)T\pi(b_j)^*
$$

on the trace class $\mathcal{S}_1(H)$ that preserves the trace. For $D=M_n(\mathbb{C})$ and the family $n^{-1/2}e_{ij}$ the result is $n^{-1}\operatorname{Tr}(T)1$, so an operator of trace zero is averaged to zero. This entry is about algebras for which the same happens in the limit: there is one sequence of families $b_n$ such that $\mathcal{A}_{b_n}^\pi(T)\to0$ in trace norm for all irreducible $\pi$ and all $T$ of trace zero.

Such averages are the input of the collapse theorem of Lupini ({prf:ref}`thm-dsp-collapse`). It says that an ergodic action of a group with property (T) has only trivial Borel families of irreducible representations of $D$. Lupini proves that averages exist for full C*-algebras of amenable groups, for AF algebras, and for all separable nuclear C*-algebras (Section 5 of {cite}`LupiniDixmierSpectra2026`). The first two cases are proved here, and the third is reduced to a theorem of Haagerup. The consequence for group actions holds for all separable nuclear C*-algebras by another argument, {prf:ref}`thm-ncc-collapse`.

This entry contains:

- [](#sec-air-definition): averagings, the hypotheses of the collapse theorem ({prf:ref}`prop-air-hypotheses`), and a criterion ({prf:ref}`thm-air-criterion`);

- [](#sec-air-amenable): amenable groups ({prf:ref}`thm-air-amenable`);

- [](#sec-air-af): finite-dimensional algebras and AF algebras ({prf:ref}`thm-air-unitary-average` and {prf:ref}`thm-air-af`);

- [](#sec-air-diagonal): positive approximate diagonals ({prf:ref}`thm-air-diagonal`).

Representations are unital. The trace class $\mathcal{S}_1(H)$ carries the trace norm $\|\cdot\|_1$ ({prf:ref}`def-hst-trace-class` and {prf:ref}`def-hst-trace-norm`), and $[S,T]=ST-TS$.

(sec-air-definition)=
## Averagings

:::{prf:definition} Averaging, Section 5 of {cite}`LupiniDixmierSpectra2026`
:label: def-air-averaging

Let $D$ be a unital C*-algebra. An *averaging* of $D$ is a sequence $(b_n)$ of finite families $b_n=(b_{n,1},\ldots,b_{n,k_n})$ in $D$ with $\sum_jb_{n,j}^*b_{n,j}=1$ such that

$$
\bigl\|\mathcal{A}_{b_n}^\pi(T)\bigr\|_1\longrightarrow0
$$

for every irreducible representation $\pi$ of $D$ on a separable Hilbert space $H$ and every $T\in\mathcal{S}_1(H)$ with $\operatorname{Tr}T=0$.

Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.HasTraceAveraging`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/DixmierSpectra260926319v2/Certificate/CollapseTraceAveraging.lean#L136-L141); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.traceFiniteMatrixAverage`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/DixmierSpectra260926319v2/Certificate/CollapseFiniteMatrixAverage.lean#L69-L71).
:::

:::{prf:proposition} Properties of the averages
:label: prop-air-hypotheses

- (a) Let $b=(b_1,\ldots,b_k)$ be a family in $D$ with $\sum_jb_j^*b_j=1$ and let $\pi$ be a representation of $D$ on $H$. The map $\mathcal{A}_b^\pi$ is linear, it maps positive operators to positive operators, $\operatorname{Tr}\mathcal{A}_b^\pi(T)=\operatorname{Tr}T$ and $\|\mathcal{A}_b^\pi(T)\|_1\leq\|T\|_1$ for $T\in\mathcal{S}_1(H)$. If $U$ is a unitary operator and $\rho=U\pi(\cdot)U^*$, then $\mathcal{A}_b^\rho(UTU^*)=U\mathcal{A}_b^\pi(T)U^*$.

- (b) If a separable unital C*-algebra $D$ has an averaging, then the maps $\mathcal{A}_{b_n}^\pi$ satisfy all hypotheses of {prf:ref}`thm-dsp-collapse`. Therefore the conclusions of {prf:ref}`thm-dsp-collapse` and {prf:ref}`cor-dsp-positive-restrictions` hold for $D$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.traceFiniteMatrixAverage_nonneg`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/DixmierSpectra260926319v2/Certificate/CollapseAverageMeasurability.lean#L145-L153); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.trace_traceFiniteMatrixAverage`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/DixmierSpectra260926319v2/Certificate/CollapseAverageMeasurability.lean#L156-L167); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.norm_traceFiniteMatrixAverage_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/DixmierSpectra260926319v2/Certificate/CollapseMatrixAverageContraction.lean#L133-L154); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.traceFiniteMatrixAverage_natural`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/DixmierSpectra260926319v2/Certificate/CollapseRepresentedMatrixAverage.lean#L101-L108); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.HasTraceAveraging.exists_averages`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/DixmierSpectra260926319v2/Certificate/CollapseAverageMeasurability.lean#L174-L212); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.HasTraceAveraging.nonempty_naturalTraceAveraging`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/DixmierSpectra260926319v2/Certificate/CollapseNaturalCodes.lean#L219-L248); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.NaturalTraceAveraging.collapsingMeasure`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/DixmierSpectra260926319v2/Certificate/CollapseNaturalCodes.lean#L170-L185).
:::

:::{prf:proof}

(a) Positivity and naturality are clear. By {prf:ref}`lem-hst-trace`(b)

$$
\operatorname{Tr}\bigl(X\mathcal{A}_b^\pi(T)\bigr)=\operatorname{Tr}\Bigl(\sum_j\pi(b_j)^*X\pi(b_j)\,T\Bigr)\qquad(X\in B(H)).
$$

For $X=1$ this says that the trace is preserved. The operator $V\xi=(\pi(b_j)\xi)_j$ from $H$ to $H^k$ is an isometry, and $\sum_j\pi(b_j)^*X\pi(b_j)=V^*(X\oplus\cdots\oplus X)V$ has norm at most $\|X\|$. Now take the supremum over all $X$ with $\|X\|\leq1$.

(b) It remains to show that $(\pi,T)\mapsto\mathcal{A}_b^\pi(T)$ is Borel on $\operatorname{Irr}_d(D)\times\mathcal{S}_1(H_d)$. For $x,y\in H_d$ we have $\mathcal{A}_b^\pi(\theta_{x,y})=\sum_j\theta_{\pi(b_j)x,\pi(b_j)y}$, which is a continuous function of $\pi$ because $\|\theta_{x,y}\|_1\leq\|x\|\,\|y\|$. The operators $\theta_{x,y}$ span a dense subspace, and $\|\mathcal{A}_b^\pi(S)-\mathcal{A}_b^\pi(T)\|_1\leq\|S-T\|_1$. Hence $(\pi,T)\mapsto\mathcal{A}_b^\pi(T)$ is even continuous. The coalescence condition of the collapse theorem is the case $T=P_\xi-P_\eta$ of the definition.
:::

The operators of trace zero are limits of sums of commutators. This gives a condition that is easier to verify.

:::{prf:theorem} Criterion with commutators, Proposition 5.2 of {cite}`LupiniDixmierSpectra2026`
:label: thm-air-criterion

Let $D$ be a unital C*-algebra, let $S\subseteq D$ with $S^*=S$ be a set that generates $D$ as a C*-algebra, and let $(b_n)$ be a sequence of finite families with $\sum_jb_{n,j}^*b_{n,j}=1$. If

$$
\bigl\|\mathcal{A}_{b_n}^\pi([\pi(a),T])\bigr\|_1\longrightarrow0
$$

for every representation $\pi$ of $D$ on a separable Hilbert space $H$, every $a\in S$ and every $T\in\mathcal{S}_1(H)$, then $(b_n)$ is an averaging of $D$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.hasTraceAveraging_of_commutators`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/DixmierSpectra260926319v2/Certificate/CollapseTraceAveraging.lean#L154-L213); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.tendsto_average_of_trace_eq_zero`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/DixmierSpectra260926319v2/Certificate/CollapseTraceAveraging.lean#L76-L129).
:::

:::{prf:proof}

Let $\pi$ be irreducible, and let $W\subseteq\mathcal{S}_1(H)$ be the closed linear span of the commutators $[\pi(a),T]$ with $a\in S$ and $T\in\mathcal{S}_1(H)$. Since the averages are contractions, $\mathcal{A}_{b_n}^\pi(T)\to0$ for all $T\in W$. We claim that $W$ contains all operators of trace zero. By the Hahn–Banach theorem and {prf:ref}`thm-hst-duality` it suffices to consider an operator $X\in B(H)$ with $\operatorname{Tr}([\pi(a),T]X)=0$ for all $a\in S$ and $T$, and to show that $\operatorname{Tr}(TX)=0$ if $\operatorname{Tr}T=0$. Now

$$
\operatorname{Tr}\bigl([\pi(a),T]X\bigr)=\operatorname{Tr}\bigl(T(X\pi(a)-\pi(a)X)\bigr).
$$

As this is $0$ for all $T$, the operator $X$ commutes with $\pi(a)$ for $a\in S$. Because $S$ is self-adjoint and generates $D$, $X$ commutes with $\pi(D)$. By Schur's lemma ({prf:ref}`thm-ueq-schur`) $X=\lambda1$ for some $\lambda\in\mathbb{C}$, and $\operatorname{Tr}(TX)=\lambda\operatorname{Tr}T$.
:::

(sec-air-amenable)=
## Amenable groups

:::{prf:theorem} Averaging over amenable groups, Proposition 5.5 of {cite}`LupiniDixmierSpectra2026`
:label: thm-air-amenable

Let $G$ be a countable amenable group and let $D$ be a unital C*-algebra that is generated by the range of a homomorphism $u$ from $G$ to the unitary group of $D$. Then $D$ has an averaging. In particular, the full C*-algebra $C^*(G)$ has an averaging.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.DiscreteGroupAmenable.hasTraceAveraging`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/DixmierSpectra260926319v2/Certificate/CollapseAmenableGroupAveraging.lean#L110-L202); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.DiscreteGroupAmenable.hasTraceAveraging_maximalGroupCStar`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/DixmierSpectra260926319v2/Certificate/CollapseAmenableGroupAveraging.lean#L229-L231).
:::

:::{prf:proof}

By {prf:ref}`thm-rcp-day`(a) there are finitely supported unit vectors $\xi_n\in\ell^2(G)$ with $\|\lambda_g\xi_n-\xi_n\|\to0$ for every $g\in G$. The probabilities $p_n(x)=|\xi_n(x^{-1})|^2$ have finite support, and since $\bigl\||\lambda_g\xi|^2-|\xi|^2\bigr\|_1\leq2\|\lambda_g\xi-\xi\|$ for unit vectors $\xi$, they satisfy

$$
\delta_n(g)=\sum_{x\in G}|p_n(xg^{-1})-p_n(x)|\longrightarrow0\qquad(g\in G).
$$

Let $b_n$ be the family of the elements $p_n(x)^{1/2}u_x$, for $x$ in the support of $p_n$. Then $\sum_xp_n(x)u_x^*u_x=1$. Let $\pi$ be a representation of $D$ on $H$ and write $U_x=\pi(u_x)$. For $T\in\mathcal{S}_1(H)$ and $g\in G$ let $R=TU_g$. Then $[U_g,T]=U_gRU_g^*-R$, and

$$
\mathcal{A}_{b_n}^\pi([U_g,T])=\sum_xp_n(x)\bigl(U_{xg}RU_{xg}^*-U_xRU_x^*\bigr)=\sum_x\bigl(p_n(xg^{-1})-p_n(x)\bigr)U_xRU_x^*.
$$

The trace norm is at most $\delta_n(g)\|T\|_1$. The set $S=\{u_g:g\in G\}$ is self-adjoint, so {prf:ref}`thm-air-criterion` applies.
:::

The theorem applies to the C*-algebra generated by any unitary representation of $G$, for instance to the reduced C*-algebra. All these algebras are quotients of $C^*(G)$, and it is clear from the definition that an averaging passes to quotients.

(sec-air-af)=
## Finite-dimensional algebras and AF algebras

In a finite-dimensional C*-algebra $E$ one can integrate over the unitary group $U(E)$, which is compact. The integral can be replaced by a finite convex combination.

:::{prf:theorem} Finite unitary averages
:label: thm-air-unitary-average

Let $E$ be a finite-dimensional C*-algebra. There are unitaries $u_1,\ldots,u_m\in E$ and numbers $c_1,\ldots,c_m\geq0$ with $\sum_ic_i=1$ such that

$$
\sum_{i=1}^mc_i\,u_i^*a\otimes u_i=\sum_{i=1}^mc_i\,u_i^*\otimes au_i\qquad\text{in }E\otimes E
$$

for all $a\in E$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.exists_unitary_average`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Toolkit/Foundations/Operator/FiniteDimensionalAverage.lean#L99-L185).
:::

:::{prf:proof}

The group $U(E)$ is a closed and bounded subset of $E$, hence compact. Let $\mu$ be its Haar measure with total mass $1$ and let

$$
r=\int_{U(E)}u^*\otimes u\,d\mu(u)\in E\otimes E .
$$

Let $v\in U(E)$. The invariance of $\mu$ under the substitution $u\mapsto vu$ gives

$$
\int u^*v\otimes u\,d\mu(u)=\int(vu)^*v\otimes vu\,d\mu(u)=\int u^*\otimes vu\,d\mu(u).
$$

So $r$ satisfies the required identity for $a=v$. Every element of $E$ is a linear combination of unitaries, so $r$ satisfies it for all $a\in E$. The set $C=\{u^*\otimes u:u\in U(E)\}$ is compact, and so is its convex hull in the finite-dimensional space $E\otimes E$. Hence $r$ belongs to the convex hull of $C$, that is, $r=\sum_ic_iu_i^*\otimes u_i$ with $u_i\in U(E)$, $c_i\geq0$ and $\sum_ic_i=1$.
:::

:::{prf:theorem} Averaging of AF algebras, Proposition 5.4 of {cite}`LupiniDixmierSpectra2026`
:label: thm-air-af

Let $D$ be a separable unital C*-algebra such that for every finite set $F\subseteq D$ and every $\varepsilon>0$ there is a finite-dimensional C*-subalgebra $E$ with $1\in E$ and $\operatorname{dist}(a,E)<\varepsilon$ for $a\in F$. Then $D$ has an averaging. In particular, this holds if $D$ is the closure of the union of an increasing sequence of finite-dimensional C*-subalgebras that contain the unit.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.hasTraceAveraging_of_finiteDimensional_approximation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/DixmierSpectra260926319v2/Certificate/CollapseAFTraceAveraging.lean#L122-L173); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.hasTraceAveraging_of_iUnion_finiteDimensional`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/DixmierSpectra260926319v2/Certificate/CollapseAFTraceAveraging.lean#L177-L196).
:::

:::{prf:proof}

First let $E$ be a finite-dimensional C*-subalgebra with $1\in E$. Choose $u_i$ and $c_i$ as in {prf:ref}`thm-air-unitary-average` and let $b$ be the family of the elements $c_i^{1/2}u_i^*$. Let $\pi$ be a representation of $D$ on $H$, $T\in\mathcal{S}_1(H)$ and $a\in E$. Apply the linear map $x\otimes y\mapsto\pi(x)T\pi(y)$ to the identity of the theorem. The result is

$$
\sum_ic_i\,\pi(u_i)^*\pi(a)T\pi(u_i)=\sum_ic_i\,\pi(u_i)^*T\pi(a)\pi(u_i),
$$

that is, $\mathcal{A}_b^\pi([\pi(a),T])=0$.

Now let $(a_n)$ be a dense sequence in $D$. For each $n$ choose $E_n$ such that the elements $a_i$ and $a_i^*$ with $i\leq n$ have distance less than $1/n$ from $E_n$, and let $b_n$ be the family for $E_n$. If $a$ is one of the $a_i$ or $a_i^*$ and $n\geq i$, choose $a'\in E_n$ with $\|a-a'\|<1/n$. Then

$$
\bigl\|\mathcal{A}_{b_n}^\pi([\pi(a),T])\bigr\|_1=\bigl\|\mathcal{A}_{b_n}^\pi([\pi(a-a'),T])\bigr\|_1\leq\tfrac2n\|T\|_1 .
$$

So {prf:ref}`thm-air-criterion` applies to $S=\{a_i,a_i^*:i\in\mathbb{N}\}$.
:::

(sec-air-diagonal)=
## Positive approximate diagonals

The tensors in the proofs of {prf:ref}`thm-air-amenable` and {prf:ref}`thm-air-af` have the form $\sum_jx_j^*\otimes x_j$ and almost commute with a given finite set. This is the notion of an approximate diagonal of Johnson, with a condition of positivity. For $t\in D\otimes D$ (the algebraic tensor product) the *projective norm* $\|t\|_\pi$ is the infimum of $\sum_i\|y_i\|\,\|z_i\|$ over all representations $t=\sum_iy_i\otimes z_i$.

:::{prf:definition} Positive approximate diagonal, {cite}`Haagerup1983`
:label: def-air-diagonal

A unital C*-algebra $D$ has a *positive approximate diagonal* if for every finite set $F\subseteq D$ and every $\varepsilon>0$ there are $x_1,\ldots,x_k\in D$ with $\sum_j\|x_j\|^2\leq1$, $\bigl\|\sum_jx_j^*x_j-1\bigr\|<\varepsilon$ and

$$
\Bigl\|\sum_jax_j^*\otimes x_j-\sum_jx_j^*\otimes x_ja\Bigr\|_\pi<\varepsilon\qquad(a\in F).
$$

Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.HasPositiveApproximateDiagonal`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/DixmierSpectra260926319v2/Certificate/CollapsePositiveDiagonal.lean#L39-L42); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.ProjectiveNormLT`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/DixmierSpectra260926319v2/Certificate/CollapsePositiveDiagonal.lean#L32-L33).
:::

:::{prf:lemma} Normalisation
:label: lem-air-normalisation

Let $s\in D$ be self-adjoint with $\|s-1\|<\frac12$. There is a self-adjoint $q\in D$ with $qsq=1$ and $\|q-1\|\leq2\|s-1\|$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.exists_normalising_factor`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/DixmierSpectra260926319v2/Certificate/CollapsePositiveDiagonal.lean#L46-L84).
:::

:::{prf:proof}

The spectrum of $s$ is contained in $\{t:|t-1|\leq\|s-1\|\}$, hence in $(\frac12,\infty)$. Let $q=s^{-1/2}$. For $t>\frac12$

$$
|t^{-1/2}-1|=\frac{|t-1|}{t^{1/2}(1+t^{1/2})}\leq2|t-1|,
$$

because $t^{1/2}(1+t^{1/2})\geq t\geq\frac12$. So $\|q-1\|\leq2\|s-1\|$.
:::

:::{prf:theorem} Averaging from a positive approximate diagonal, Proposition 5.2 of {cite}`LupiniDixmierSpectra2026`
:label: thm-air-diagonal

Every separable unital C*-algebra with a positive approximate diagonal has an averaging.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.HasPositiveApproximateDiagonal.hasTraceAveraging`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/DixmierSpectra260926319v2/Certificate/CollapsePositiveDiagonal.lean#L103-L240).
:::

:::{prf:proof}

Let $S=\{a_1,a_1^*,a_2,a_2^*,\ldots\}$ be dense in $D$. For each $n$ take $x_{n,1},\ldots,x_{n,k_n}$ as in {prf:ref}`def-air-diagonal` for the first $2n$ elements of $S$ and $\varepsilon_n=\min(\frac12,\frac1n)$. Let $s_n=\sum_jx_{n,j}^*x_{n,j}$, let $q_n$ be the element of {prf:ref}`lem-air-normalisation` for $s_n$, and let $b_{n,j}=x_{n,j}q_n$. Then $\sum_jb_{n,j}^*b_{n,j}=q_ns_nq_n=1$.

Let $\pi$ be a representation of $D$ on $H$, let $T\in\mathcal{S}_1(H)$ and let $a\in S$. Put $R=[\pi(a),T]$ and $L_n(V)=\sum_j\pi(x_{n,j})V\pi(x_{n,j})^*$. Since $\sum_j\|x_{n,j}\|^2\leq1$, we have $\|L_n(V)\|_1\leq\|V\|_1$. The linear map $\gamma(y\otimes z)=\pi(z)T\pi(y)$ satisfies $\|\gamma(t)\|_1\leq\|t\|_\pi\|T\|_1$, and

$$
L_n(R)=\sum_j\pi(x_{n,j}a)T\pi(x_{n,j}^*)-\sum_j\pi(x_{n,j})T\pi(ax_{n,j}^*)=-\gamma\Bigl(\sum_jax_{n,j}^*\otimes x_{n,j}-\sum_jx_{n,j}^*\otimes x_{n,j}a\Bigr).
$$

Therefore $\|L_n(R)\|_1\leq\varepsilon_n\|T\|_1$ for large $n$. Moreover $\mathcal{A}_{b_n}^\pi(R)=L_n(\pi(q_n)R\pi(q_n))$. By the lemma $\|q_n-1\|\leq2\varepsilon_n$ and $\|q_n\|\leq2$, so

$$
\bigl\|\mathcal{A}_{b_n}^\pi(R)-L_n(R)\bigr\|_1\leq\|\pi(q_n)R\pi(q_n)-R\|_1\leq\|q_n-1\|\,(\|q_n\|+1)\,\|R\|_1\leq6\varepsilon_n\|R\|_1 .
$$

Hence $\mathcal{A}_{b_n}^\pi(R)\to0$, and {prf:ref}`thm-air-criterion` applies.
:::

:::{prf:remark} Nuclear C*-algebras
:label: rem-air-nuclear

Haagerup proved that every nuclear C*-algebra is amenable (Theorem 3.1 of {cite}`Haagerup1983`). In the form that every unital nuclear C*-algebra has a positive approximate diagonal, the theorem is stated in (Lemma 3.1 of {cite}`ChristensenSinclairSmithWhiteWinter2012`). So by {prf:ref}`thm-air-diagonal` every separable unital nuclear C*-algebra has an averaging, and the conclusion of the collapse theorem holds for it (Theorem F of {cite}`LupiniDixmierSpectra2026`). Haagerup's theorem depends on the work of Connes on injective factors. It is not proved here. The conclusion of the collapse theorem for nuclear C*-algebras does not need it: in {prf:ref}`thm-ncc-collapse` it is deduced from the case of the CAR algebra.
:::

% formalisation-note
Every theorem, proposition and lemma of this entry is proved in Lean in the PaperFormalizer toolkit ([commit `b9f5eda`](https://github.com/eulogica/PaperFormalizerToolkit/tree/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/DixmierSpectra260926319v2/Certificate), Lean 4.33.0 with Mathlib), in the files `CollapseTraceAveraging`, `CollapseAverageMeasurability`, `CollapseNaturalCodes`, `CollapseAmenableGroupAveraging`, `CollapseAFTraceAveraging` and `CollapsePositiveDiagonal` of `Papers/DixmierSpectra260926319v2/Certificate` and in `Toolkit/Foundations/Operator/FiniteDimensionalAverage`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In Lean the collapse theorem asks for the properties of the averages only on projections of rank one. Haagerup's theorem is not formalised, so the existence of an averaging of every nuclear C*-algebra in {prf:ref}`rem-air-nuclear` is not either. The remark on quotients after {prf:ref}`thm-air-amenable` is not formalised separately.
