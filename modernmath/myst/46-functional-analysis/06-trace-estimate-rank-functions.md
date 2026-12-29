---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-tre-trace-estimate)=
# Traces and ranks along convergent representations

Let $A$ be the C*-algebra of convergent sequences of $2\times2$ matrices whose limit is diagonal. The irreducible representations of $A$ are the evaluations $\pi_k$ at the terms of the sequence, which have dimension two, and the two diagonal entries $\sigma_1$ and $\sigma_2$ of the limit, which have dimension one. In the spectrum of $A$ the sequence $(\pi_k)$ converges to $\sigma_1$ and to $\sigma_2$. The dimension drops in the limit, and it is divided among the different limits: $1+1=2$. Can a convergent sequence of representations have limits whose dimensions add up to more than the dimensions along the sequence?

The answer is no, and the bound holds with the trace $\operatorname{Tr}\pi(b)$ of any fixed positive element $b$ in place of the dimension. This is a theorem of Archbold and Somerset {cite}`ArchboldSomerset1993`. For dimensions it goes back to Fell {cite}`Fell1960`. It says that the dimension function and the functions $[\pi]\mapsto\operatorname{rank}\pi(a)$ are weights on the spectrum in the sense of {prf:ref}`def-lim-fell-space`, and it is the source of the ranks studied in [](#sec-lim-liminary-preliminary) and [](#sec-fmr-ranks-moore-groups).

The proof compares orthonormal bases. Vectors in the space of a limit can be approximated by vectors in the spaces along the sequence. Vectors coming from different limits become orthogonal, by Schur's lemma, and an almost orthonormal family of vectors gives a lower bound for a trace. We use nets, so that the algebra need not be separable.

Inner products are linear in the first variable. For a point $t$ of the spectrum $\widehat A$ we fix an irreducible representation $\pi_t$ in the class $t$ and write $H_t$ for its space. For a positive operator $S$ on a Hilbert space with orthonormal basis $(e_j)$, the trace $\operatorname{Tr}S=\sum_j\langle Se_j,e_j\rangle\in[0,\infty]$ does not depend on the basis, and $\sum_k\langle Se_k,e_k\rangle\leq\operatorname{Tr}S$ for every orthonormal family.

This entry contains:

- [](#sec-tre-vector-states): approximation of vector functionals along convergent nets ({prf:ref}`prop-tre-lifting`);

- [](#sec-tre-trace): asymptotic orthogonality ({prf:ref}`lem-tre-orthogonality`) and the trace estimate ({prf:ref}`thm-tre-trace-estimate`);

- [](#sec-tre-ranks): ranks of positive elements and dimensions ({prf:ref}`thm-tre-ranks` and {prf:ref}`thm-tre-dimensions`), and weights on the spectrum ({prf:ref}`cor-tre-weights`).

(sec-tre-vector-states)=
## Vector functionals along convergent nets

:::{prf:lemma} Milman
:label: lem-tre-milman

Let $Q$ be a compact convex subset of a Hausdorff locally convex space, $K\subseteq Q$ a closed subset, and $\varphi$ an extreme point of $Q$ that belongs to the closed convex hull of $K$. Then $\varphi\in K$.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.mem_of_mem_extremePoints_of_mem_closure_convexHull`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/LiminaryCharacterization20261113/Helpers/VectorStateApproximation.lean#L93-L126).
:::

:::{prf:proof}

Let $V$ be a closed convex neighbourhood of $0$. By compactness $K\subseteq\bigcup_{i=1}^n(x_i+V)$ with $x_1,\dots,x_n\in K$. Let $K_i$ be the closed convex hull of $K\cap(x_i+V)$. It is a compact convex subset of $Q\cap(x_i+V)$. The convex hull of $K_1\cup\dots\cup K_n$ is the image of a compact set under a continuous map, so it is closed, and it contains $K$. Hence $\varphi=\sum_is_ik_i$ with $k_i\in K_i$, $s_i\geq0$ and $\sum_is_i=1$. As $\varphi$ is an extreme point of $Q$, it is equal to $k_i$ for some $i$ with $s_i>0$, and $\varphi\in x_i+V\subseteq K+V$. This holds for every $V$ and $K$ is closed, so $\varphi\in K$.
:::

:::{prf:proposition} Lifting of vector functionals, 3.4.2 and 3.4.10 of {cite}`Dixmier1977`
:label: prop-tre-lifting

Let $A$ be a C*-algebra.

- (a) Let $S\subseteq\widehat A$ and let $\pi$ be an irreducible representation of $A$ with $\bigcap_{s\in S}\ker\pi_s\subseteq\ker\pi$. For every unit vector $\xi\in H_\pi$ the vector functional $\omega_{\pi,\xi}$ belongs to the weak* closure of the set of the functionals $\omega_{\pi_s,\eta}$ with $s\in S$ and $\eta\in H_s$ a unit vector.

- (b) Let $(t_i)$ be a net in $\widehat A$ that converges to $t$, let $\xi\in H_t$ be a unit vector and $W$ a weak* neighbourhood of $\omega_{\pi_t,\xi}$. For all sufficiently large $i$ there is a unit vector $\eta\in H_{t_i}$ with $\omega_{\pi_{t_i},\eta}\in W$.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.HilbertRepresentation.vectorFunctional_mem_closure`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/LiminaryCharacterization20261113/Helpers/VectorStateApproximation.lean#L197-L263); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.eventually_exists_vectorFunctional_mem`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/LiminaryCharacterization20261113/Helpers/VectorStateApproximation.lean#L283-L308).
:::

:::{prf:proof}

(a) Write $\omega=\omega_{\pi,\xi}$, let $K_0$ be the set of the functionals $\omega_{\pi_s,\eta}$ with $s\in S$ and $\|\eta\|\leq1$, and $K$ its weak* closure, a compact subset of $Q(A)$. By {prf:ref}`thm-prm-pure-states`(b), $\omega$ is an extreme point of $Q(A)$. We show first that $\omega$ belongs to the closed convex hull of $K$. Otherwise the Hahn–Banach theorem gives an element of $A$, which may be replaced by its real part $a$ since quasi-states are real on self-adjoint elements, and a real number $r$ with $\varphi(a)\leq r<\omega(a)$ for all $\varphi\in K$. Here $r\geq0$ because $0\in K$. So $\pi_s(a)\leq r1$ for every $s\in S$. For $g(x)=\max(x-r,0)$ we have $g(0)=0$ and $\pi_s(g(a))=g(\pi_s(a))=0$ for all $s\in S$. By hypothesis $g(\pi(a))=\pi(g(a))=0$, so $\pi(a)\leq r1$ and $\omega(a)\leq r$, a contradiction. By {prf:ref}`lem-tre-milman`, $\omega\in K$.

It remains to pass from vectors of norm at most one to unit vectors. Let $0<\varepsilon<\frac12$ and let $E\subseteq A$ be finite. There is $e\in A$ with $0\leq e$, $\|e\|\leq1$ and $\omega(e)>1-\varepsilon$, because $\pi(e_\lambda)\xi\to\xi$ for an approximate unit $(e_\lambda)$. Choose $\varphi=\omega_{\pi_s,\eta}\in K_0$ with $|\varphi(x)-\omega(x)|<\varepsilon$ for $x\in E\cup\{e\}$. Then $\|\eta\|^2\geq\varphi(e)>1-2\varepsilon$. The vector functional of $\eta/\|\eta\|$ is $\|\eta\|^{-2}\varphi$, and it differs from $\varphi$ at $x\in E$ by at most $(\|\eta\|^{-2}-1)\|\eta\|^2\|x\|\leq2\varepsilon\|x\|$.

(b) Otherwise there is a cofinal set $D_0$ of indices $i$ for which no such unit vector exists. The net $(t_i)_{i\in D_0}$ still converges to $t$, so $t$ belongs to the closure of $S=\{t_i:i\in D_0\}$. By the definition of the topology this means that $\bigcap_{s\in S}\ker\pi_s\subseteq\ker\pi_t$, and (a) gives a contradiction.
:::

(sec-tre-trace)=
## The trace estimate

:::{prf:lemma} Asymptotic orthogonality
:label: lem-tre-orthogonality

Let $\pi$ and $\pi'$ be irreducible representations of $A$ that are not unitarily equivalent, and let $\xi\in H_\pi$ and $\xi'\in H_{\pi'}$ be unit vectors. Let $(\rho_\lambda)$ be a net of representations of $A$ and $v_\lambda,v'_\lambda\in H_{\rho_\lambda}$ unit vectors such that $\omega_{\rho_\lambda,v_\lambda}\to\omega_{\pi,\xi}$ and $\omega_{\rho_\lambda,v'_\lambda}\to\omega_{\pi',\xi'}$ in the weak* topology. Then for all $x,y\in A$

$$
\langle\rho_\lambda(x)v_\lambda,\rho_\lambda(y)v'_\lambda\rangle\longrightarrow0 .
$$

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.exists_operator_of_bounded_form`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/LiminaryCharacterization20261113/Helpers/TraceEstimate.lean#L34-L76); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.HilbertRepresentation.tendsto_inner_orbits_zero`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/LiminaryCharacterization20261113/Helpers/TraceEstimate.lean#L91-L179).
:::

:::{prf:proof}

The numbers $\langle\rho_\lambda(x)v_\lambda,\rho_\lambda(y)v'_\lambda\rangle$ are bounded by $\|x\|\|y\|$. If the conclusion fails for some $x$ and $y$, there is a subnet along which the limit $B(x,y)$ exists for all $x,y\in A$, by Tychonoff's theorem, and is nonzero for some pair. Along this subnet $\|\rho_\lambda(x)v_\lambda\|^2=\omega_{\rho_\lambda,v_\lambda}(x^*x)\to\|\pi(x)\xi\|^2$, and similarly for $v'_\lambda$. So $B$ is linear in $x$, conjugate linear in $y$, and

$$
|B(x,y)|\leq\|\pi(x)\xi\|\,\|\pi'(y)\xi'\| .
$$

Since $\pi(A)\xi$ and $\pi'(A)\xi'$ are dense, there is a bounded operator $V\colon H_\pi\to H_{\pi'}$ with $\langle V\pi(x)\xi,\pi'(y)\xi'\rangle=B(x,y)$. For $c\in A$ we have $B(cx,y)=B(x,c^*y)$, so $V\pi(c)=\pi'(c)V$. By {prf:ref}`lem-prm-intertwiners`, $V=0$ and $B=0$, a contradiction.
:::

:::{prf:lemma} Almost orthogonal vectors
:label: lem-tre-gram

Let $\eta_1,\dots,\eta_N$ be vectors of a Hilbert space $H$ and $R\geq0$ such that $\sum_{l=1}^N|\langle\eta_k,\eta_l\rangle|\leq R$ for every $k$. Then

$$
\sum_{k=1}^N|\langle x,\eta_k\rangle|^2\leq R\|x\|^2\quad(x\in H),\qquad
\sum_{k=1}^N\langle T\eta_k,\eta_k\rangle\leq R\operatorname{Tr}T
$$

for every positive operator $T$ on $H$.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.sum_norm_inner_sq_le_of_gram`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/LiminaryCharacterization20261113/Helpers/OperatorTrace.lean#L28-L89); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.sum_inner_le_of_trace_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/LiminaryCharacterization20261113/Helpers/OperatorTrace.lean#L94-L155).
:::

:::{prf:proof}

For scalars $c_1,\dots,c_N$, since $|c_kc_l|\leq\frac12(|c_k|^2+|c_l|^2)$,

$$
\Bigl\|\sum_kc_k\eta_k\Bigr\|^2\leq\sum_{k,l}|c_k||c_l||\langle\eta_k,\eta_l\rangle|\leq R\sum_k|c_k|^2 .
$$

For $c_k=\langle x,\eta_k\rangle$ we get $\sum_k|c_k|^2=\langle x,\sum_kc_k\eta_k\rangle\leq\|x\|\,(R\sum_k|c_k|^2)^{1/2}$, which is the first inequality. Let $(e_j)$ be an orthonormal basis of $H$. By Parseval's identity

$$
\sum_k\langle T\eta_k,\eta_k\rangle=\sum_k\|T^{1/2}\eta_k\|^2=\sum_j\sum_k|\langle T^{1/2}e_j,\eta_k\rangle|^2\leq R\sum_j\|T^{1/2}e_j\|^2=R\operatorname{Tr}T .
$$
:::

:::{prf:theorem} Archbold–Somerset, Theorem 2.4 of {cite}`ArchboldSomerset1993`
:label: thm-tre-trace-estimate

Let $A$ be a C*-algebra, $(t_i)$ a net in $\widehat A$ and $F$ a finite set of limits of the net. Then for every positive $b\in A$

$$
\sum_{t\in F}\operatorname{Tr}\pi_t(b)\leq\liminf_i\operatorname{Tr}\pi_{t_i}(b).
$$

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.sum_inner_le_of_tendsto`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/LiminaryCharacterization20261113/Helpers/TraceEstimate.lean#L187-L337); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.archboldSomersetTraceEstimate`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/LiminaryCharacterization20261113/Helpers/TraceEstimate.lean#L381-L435).
:::

:::{prf:proof}

Let $c$ be a real number larger than the right-hand side and $s$ a real number smaller than the left-hand side; we show that $s\leq c$. Passing to a subnet, which still converges to every point of $F$, we may assume that $\operatorname{Tr}\pi_{t_i}(b)<c$ for all $i$.

For $t\in F$ choose a finite orthonormal family $(e_{tj})_{j\in J_t}$ in $H_t$ such that $\sum_{t\in F}\sum_{j\in J_t}\langle\pi_t(b)e_{tj},e_{tj}\rangle>s$. Let $N$ be the total number of these vectors and $0<\varepsilon\leq1$. Choose a unit vector $\xi_t\in H_t$ for each $t\in F$. Since $\pi_t(A)\xi_t$ is dense in $H_t$, there are $x_{tj}\in A$ with $\|\pi_t(x_{tj})\xi_t-e_{tj}\|<\varepsilon$.

By {prf:ref}`prop-tre-lifting`(b), applied to the finitely many points of $F$ at the same time, for every weak* neighbourhood of $0$ in the dual of $A$ and all large $i$ there are unit vectors in $H_{t_i}$ whose vector functionals differ from the functionals $\omega_{\pi_t,\xi_t}$, $t\in F$, by elements of the neighbourhood. So there are a net $(\rho_\lambda)$ of representations chosen among the $\pi_{t_i}$ and unit vectors $v_{\lambda,t}\in H_{\rho_\lambda}$ with $\omega_{\rho_\lambda,v_{\lambda,t}}\to\omega_{\pi_t,\xi_t}$ for every $t\in F$. Put $\eta_{\lambda,tj}=\rho_\lambda(x_{tj})v_{\lambda,t}$.

For $t\in F$ and $j,k\in J_t$,

$$
\langle\eta_{\lambda,tj},\eta_{\lambda,tk}\rangle=\omega_{\rho_\lambda,v_{\lambda,t}}(x_{tk}^*x_{tj})\longrightarrow\langle\pi_t(x_{tj})\xi_t,\pi_t(x_{tk})\xi_t\rangle ,
$$

and the limit differs from $\langle e_{tj},e_{tk}\rangle$ by at most $\varepsilon+\varepsilon(1+\varepsilon)\leq3\varepsilon$. For different points $t,t'$ of $F$ the representations $\pi_t$ and $\pi_{t'}$ are not equivalent, and $\langle\eta_{\lambda,tj},\eta_{\lambda,t'k}\rangle\to0$ by {prf:ref}`lem-tre-orthogonality`. So for large $\lambda$ the $N$ vectors $\eta_{\lambda,tj}$ satisfy the hypothesis of {prf:ref}`lem-tre-gram` with $R=1+4N\varepsilon$. In the same way

$$
\langle\rho_\lambda(b)\eta_{\lambda,tj},\eta_{\lambda,tj}\rangle=\omega_{\rho_\lambda,v_{\lambda,t}}(x_{tj}^*bx_{tj})\longrightarrow\langle\pi_t(b)\pi_t(x_{tj})\xi_t,\pi_t(x_{tj})\xi_t\rangle ,
$$

which differs from $\langle\pi_t(b)e_{tj},e_{tj}\rangle$ by at most $3\varepsilon\|b\|$. For large $\lambda$ we obtain

$$
s-3N\varepsilon\|b\|<\sum_{t,j}\langle\rho_\lambda(b)\eta_{\lambda,tj},\eta_{\lambda,tj}\rangle\leq(1+4N\varepsilon)\operatorname{Tr}\rho_\lambda(b)\leq(1+4N\varepsilon)c .
$$

Letting $\varepsilon\to0$ gives $s\leq c$.
:::

For $F=\{t\}$ the theorem says that $t\mapsto\operatorname{Tr}\pi_t(b)$ is lower semicontinuous on $\widehat A$.

(sec-tre-ranks)=
## Ranks and dimensions

The rank of an operator is not a trace, but it is a supremum of traces.

:::{prf:lemma} Rank as a supremum of traces
:label: lem-tre-rank-cutoffs

Let $a$ be a positive element of a C*-algebra $A$ and, for $m\geq1$, let $a_m=f_m(a)$ with $f_m(s)=\min(1,ms)$. For every representation $\pi$ of $A$ the numbers $\operatorname{Tr}\pi(a_m)$ increase with $m$, and

$$
\sup_m\operatorname{Tr}\pi(a_m)=\operatorname{rank}\pi(a).
$$

Formalised in part in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.rankCutoffElement`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/LiminaryCharacterization20261113/Helpers/RankCutoffs.lean#L73-L77); Formalised in part in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.representationTrace_rankCutoffElement_monotone`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/LiminaryCharacterization20261113/Helpers/RankCutoffs.lean#L182-L186); Formalised in part in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.representationTrace_rankCutoffElement_le_elementWeight`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/LiminaryCharacterization20261113/Helpers/SupportTraceUpper.lean#L172-L191); Formalised in part in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.iSup_representationTrace_rankCutoffElement_eq_elementWeight`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/LiminaryCharacterization20261113/Helpers/SupportTraceUpper.lean#L197-L202).
:::

:::{prf:proof}

Let $T=\pi(a)$ and let $p$ be the projection onto $\overline{TH_\pi}$. Then $\pi(a_m)=f_m(T)$, these operators increase with $m$ and have norm at most one, and they vanish on the kernel of $T$; so $f_m(T)\leq p$ and $\operatorname{Tr}f_m(T)\leq\operatorname{Tr}p=\operatorname{rank}T$. Conversely $|f_m(s)s-s|\leq1/m$ for all $s\geq0$, so $f_m(T)T\zeta\to T\zeta$ for $\zeta\in H_\pi$, and hence $f_m(T)\zeta\to\zeta$ for every $\zeta\in\overline{TH_\pi}$. If $e_1,\dots,e_k$ is an orthonormal family in $\overline{TH_\pi}$, then $\operatorname{Tr}f_m(T)\geq\sum_{j=1}^k\langle f_m(T)e_j,e_j\rangle\to k$.
:::

:::{prf:theorem} Ranks of positive elements
:label: thm-tre-ranks

Let $a$ be a positive element of a C*-algebra $A$, $(t_i)$ a net in $\widehat A$ and $F$ a finite set of limits of the net. Then

$$
\sum_{t\in F}\operatorname{rank}\pi_t(a)\leq\liminf_i\operatorname{rank}\pi_{t_i}(a).
$$

Formalised in part in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.elementWeight_weightInequality_of_positive`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/LiminaryCharacterization20261113/Helpers/SupportTraceUpper.lean#L208-L213); Formalised in part in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.positiveElementWeight_weight_inequality`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/AlgebraWeights.lean#L398-L407).
:::

:::{prf:proof}

For every $m$, by {prf:ref}`thm-tre-trace-estimate` and {prf:ref}`lem-tre-rank-cutoffs`,

$$
\sum_{t\in F}\operatorname{Tr}\pi_t(a_m)\leq\liminf_i\operatorname{Tr}\pi_{t_i}(a_m)\leq\liminf_i\operatorname{rank}\pi_{t_i}(a).
$$

As $m\to\infty$ the left-hand side increases to $\sum_{t\in F}\operatorname{rank}\pi_t(a)$.
:::

:::{prf:lemma} Elements of large rank
:label: lem-tre-large-rank

Let $F\subseteq\widehat A$ be finite and let $k_t\leq\dim\pi_t$ be a natural number for each $t\in F$. There is a positive $a\in A$ with $\operatorname{rank}\pi_t(a)\geq k_t$ for every $t\in F$.

Formalised in part in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_full_rank_element`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/AlgebraWeights.lean#L290-L344).
:::

:::{prf:proof}

For $t\in F$ let $e_{t1},\dots,e_{tk_t}$ be an orthonormal family in $H_t$ and $\xi_t\in H_t$ a unit vector. Vectors sufficiently close to $e_{t1},\dots,e_{tk_t}$ are linearly independent, and $\pi_t(A)\xi_t$ is dense. So there are $x_{tj}\in A$ such that $\pi_t(x_{t1})\xi_t,\dots,\pi_t(x_{tk_t})\xi_t$ are linearly independent. Put $a=\sum_{t\in F}\sum_jx_{tj}x_{tj}^*$. If $\pi_t(a)\zeta=0$, then $\sum_{s,j}\|\pi_t(x_{sj})^*\zeta\|^2=0$. So the kernel of $\pi_t(a)$ is contained in that of $\pi_t(x_{tj})^*$, and taking orthogonal complements, $\overline{\pi_t(a)H_t}$ contains the range of $\pi_t(x_{tj})$ for every $j$. Its dimension is at least $k_t$.
:::

:::{prf:theorem} Dimensions, Corollary 1 to Theorem 2.2 of {cite}`Fell1960`
:label: thm-tre-dimensions

Let $A$ be a C*-algebra, $(t_i)$ a net in $\widehat A$ and $F$ a finite set of limits of the net. Then

$$
\sum_{t\in F}\dim\pi_t\leq\liminf_i\dim\pi_{t_i}.
$$

Formalised in part in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.dimensionWeight_isWeight_of_separable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/LiminaryCharacterization20261113/Helpers/Sections.lean#L68-L72); Formalised in part in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.naturalAlgebraDimension_weight_inequality`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/PedersenFellMooreRanks/Helpers/AlgebraWeights.lean#L361-L388).
:::

:::{prf:proof}

Let $k_t\leq\dim\pi_t$ be natural numbers and $a$ the element of {prf:ref}`lem-tre-large-rank`. By {prf:ref}`thm-tre-ranks`,
$\sum_{t\in F}k_t\leq\liminf_i\operatorname{rank}\pi_{t_i}(a)\leq\liminf_i\dim\pi_{t_i}$.
:::

:::{prf:corollary} Weights on the spectrum
:label: cor-tre-weights

Let $A$ be a separable C*-algebra. The dimension function $w_A$ and the element weights $w_a$, $a\in A_+$, are weights on $\widehat A$.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.elementWeight_isWeight_of_separable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/LiminaryCharacterization20261113/Helpers/Sections.lean#L41-L44); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.dimensionWeight_isWeight_of_separable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Papers/LiminaryCharacterization20261113/Helpers/Sections.lean#L68-L72).
:::

:::{prf:proof}

The space $\widehat A$ is second countable, because $\operatorname{Prim}(A)$ is by {prf:ref}`thm-prm-topology` and the open subsets of $\widehat A$ are the preimages of those of $\operatorname{Prim}(A)$. The inequalities for sequences are special cases of {prf:ref}`thm-tre-ranks` and {prf:ref}`thm-tre-dimensions`, where one takes the supremum over the finite sets $F$ of limits.
:::

:::{prf:example}
:label: ex-tre-strict

The inequality may be strict. For the algebra of convergent sequences of $2\times2$ matrices whose limit is a matrix $\left(\begin{smallmatrix}z&0\\0&0\end{smallmatrix}\right)$ with $z\in\mathbb{C}$, the sequence $(\pi_k)$ of representations of dimension two has the single limit $z$, of dimension one. For a sequence of matrices with scalar limit $z1$ the limit is again a single representation of dimension one; here the representation $z$ is reached with multiplicity two. The multiplicity of a limit is measured by the numbers introduced in {cite}`Archbold1994`, and by the limits of traces $\operatorname{Tr}\pi_k(b)$ {cite}`ArchboldSomersetSpielberg1997`.
:::

% formalisation-note
The results are formalised in the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806) (commit `4a4a2a5`, Lean 4.33.0 with Mathlib), in the files `VectorStateApproximation`, `TraceEstimate`, `SupportTraceUpper`, `TraceWeights` and `Sections` of `Papers/LiminaryCharacterization20261113/Helpers` and in the file `Helpers/AlgebraWeights` of `Papers/PedersenFellMooreRanks`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. {prf:ref}`thm-tre-trace-estimate` is proved in Lean for nets indexed by any nonempty directed set. {prf:ref}`thm-tre-ranks` and {prf:ref}`thm-tre-dimensions` are proved there for sequences, which is what the definition of a weight requires, and {prf:ref}`thm-tre-dimensions` for separable algebras and for algebras whose irreducible representations are all finite dimensional. In the first case the element of large rank is a strictly positive element, and in the second it is a positive element whose images are invertible at the points of $F$. {prf:ref}`ex-tre-strict` is not formalised.
