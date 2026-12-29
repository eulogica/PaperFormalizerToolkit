---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-wkc-weak-containment)=
# Weak containment and approximation of coefficients

When is a unitary representation $\pi$ of a locally compact group a limit of representations taken from a given family $\mathcal{S}$? There are two natural answers. The first is algebraic: every element of the group C*-algebra that is annihilated by all members of $\mathcal{S}$ is annihilated by $\pi$. The second is analytic: every function $g\mapsto\langle\pi(g)\xi,\xi\rangle$ is a limit, uniformly on compact sets, of sums of such functions for members of $\mathcal{S}$. For instance, the translation representation of $\mathbb{R}$ on $L^2(\mathbb{R})$ contains no character, but every character $x\mapsto e^{isx}$ is a limit in the second sense of its coefficients, and accordingly $C^*(\mathbb{R})$ acts faithfully on $L^2(\mathbb{R})$.

This entry proves that the two answers agree (3.4.4 and 18.1.4 of {cite}`Dixmier1977`), and deduces that weak containment passes to restrictions to closed subgroups (Proposition F.3.4 of {cite}`BekkaHarpeValette2008`). Inner products are linear in the first variable. The functions $g\mapsto\langle\pi(g)\xi,\xi\rangle$ are called the *diagonal coefficients* of $\pi$, and for a representation $\rho$ of a C*-algebra $A$ and a vector $\eta$ the functional $a\mapsto\langle\rho(a)\eta,\eta\rangle$ is the *vector functional* of $\eta$. Representations of C*-algebras and the relation of weak containment are those of {prf:ref}`def-fmr-unitary-dual` and {prf:ref}`def-fmr-weak-containment`.

This entry contains:

- [](#sec-wkc-vector-functionals): kernels and vector functionals of representations of a C*-algebra ({prf:ref}`thm-wkc-vector-functionals`);

- [](#sec-wkc-coefficients): the characterisation of weak containment for groups by uniform approximation on compact sets ({prf:ref}`thm-wkc-coefficients`);

- [](#sec-wkc-restriction): restriction to closed subgroups ({prf:ref}`thm-wkc-restriction` and {prf:ref}`cor-wkc-restriction-closed`).

(sec-wkc-vector-functionals)=
## Kernels and vector functionals

The kernel of a representation can be detected on vector functionals by means of a cut-off: applying the function $t\mapsto\max(t-s,0)$ to a self-adjoint element removes the part of its spectrum below $s$.

:::{prf:lemma} Cut-off
:label: lem-wkc-cutoff

Let $a$ be a self-adjoint element of a C*-algebra $A$, let $s\geq0$, and let $(a-s)_+\in A$ be the element obtained from $a$ by the function $t\mapsto\max(t-s,0)$, which vanishes at $0$. For a representation $\rho$ of $A$, $\rho((a-s)_+)=0$ if and only if $\langle\rho(a)\eta,\eta\rangle\leq s$ for every $\eta\in H_\rho$ with $\|\eta\|\leq1$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.map_cutoff_eq_zero_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/846924398b2452b11d0236d641fa1370df594e3f/Papers/PedersenFellMooreRanks/Helpers/VectorFunctionalApproximation.lean#L112-L118).
:::

:::{prf:proof}

A $*$-homomorphism commutes with the functional calculus, so $\rho((a-s)_+)=(\rho(a)-s)_+$. This operator vanishes if and only if the spectrum of the self-adjoint operator $\rho(a)$ is contained in $(-\infty,s]$, that is, if and only if $s1-\rho(a)$ is positive. This means that $\langle\rho(a)\eta,\eta\rangle\leq s\|\eta\|^2$ for every $\eta$. Because $s\geq0$, it is equivalent to the inequality $\langle\rho(a)\eta,\eta\rangle\leq s$ for all $\eta$ in the unit ball.
:::

:::{prf:theorem} Kernels and vector functionals, 3.4.4 of {cite}`Dixmier1977`
:label: thm-wkc-vector-functionals

Let $(\rho_i)_{i\in I}$ be a family of representations of a C*-algebra $A$ and $\tau$ a representation of $A$ with $\ker(\tau)\supseteq\bigcap_i\ker(\rho_i)$. Let $\xi\in H_\tau$ with $\|\xi\|\leq1$. For every finite set $F\subseteq A$ and every $\varepsilon>0$ there are $i_1,\dots,i_n\in I$ and vectors $\eta_j\in H_{\rho_{i_j}}$ with $\sum_j\|\eta_j\|^2\leq1$ and

$$
\Bigl|\langle\tau(a)\xi,\xi\rangle-\sum_{j=1}^n\langle\rho_{i_j}(a)\eta_j,\eta_j\rangle\Bigr|<\varepsilon\qquad(a\in F).
$$

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_sum_vectorFunctionals`](https://github.com/eulogica/PaperFormalizerToolkit/blob/846924398b2452b11d0236d641fa1370df594e3f/Papers/PedersenFellMooreRanks/Helpers/VectorFunctionalApproximation.lean#L168-L205); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.mem_closure_convexHull_vectorFunctionals`](https://github.com/eulogica/PaperFormalizerToolkit/blob/846924398b2452b11d0236d641fa1370df594e3f/Papers/PedersenFellMooreRanks/Helpers/VectorFunctionalApproximation.lean#L133-L161).
:::

:::{prf:proof}

If $I$ is empty, then $\tau=0$ and the empty sum suffices. Otherwise let $V$ be the set of vector functionals $a\mapsto\langle\rho_i(a)\eta,\eta\rangle$ with $i\in I$ and $\|\eta\|\leq1$. We claim that $\varphi(a)=\langle\tau(a)\xi,\xi\rangle$ lies in the weak* closure of the convex hull of $V$. Suppose not. By the Hahn–Banach theorem in the dual of $A$ with its weak* topology, whose continuous functionals are evaluations at elements of $A$, there are $a\in A$ and $u\in\mathbb{R}$ with

$$
\operatorname{Re}\psi(a)<u<\operatorname{Re}\varphi(a)\qquad(\psi\in V).
$$

Since $0\in V$, $u>0$. Put $b=a+a^*$. Then $\langle\rho_i(b)\eta,\eta\rangle=2\operatorname{Re}\langle\rho_i(a)\eta,\eta\rangle\leq2u$ for all $i$ and all $\|\eta\|\leq1$, so $\rho_i((b-2u)_+)=0$ for every $i$ by {prf:ref}`lem-wkc-cutoff`. The hypothesis on kernels gives $\tau((b-2u)_+)=0$, and the lemma, used in the other direction, gives $2\operatorname{Re}\varphi(a)=\langle\tau(b)\xi,\xi\rangle\leq2u$, a contradiction.

So there is a convex combination $\psi=\sum_jw_j\psi_j$ of elements of $V$ with $|\varphi(a)-\psi(a)|<\varepsilon$ for $a\in F$. If $\psi_j$ is the vector functional of $\zeta_j\in H_{\rho_{i_j}}$, then $w_j\psi_j$ is that of $\eta_j=w_j^{1/2}\zeta_j$, and $\sum_j\|\eta_j\|^2\leq\sum_jw_j=1$.
:::

(sec-wkc-coefficients)=
## Uniform approximation on compact sets

Let $G$ be a locally compact group. By {prf:ref}`thm-igf-representations` a unitary representation of $G$ is also a representation of $C^*(G)$, and we use the same letter for both. {prf:ref}`thm-wkc-vector-functionals` then approximates coefficients weakly, tested against elements of $C^*(G)$. The next lemma, which goes back to Raikov, compares the value of a coefficient at a group element with the value of the vector functional at an element of $L^1(G)$; the error is controlled by the vector functional itself.

:::{prf:lemma} Comparison of coefficients and vector functionals
:label: lem-wkc-comparison

Let $f\in L^1(G)$ and let $L_gf$ be its left translate by $g\in G$.

- (a) For a unitary representation $\sigma$ of $G$ and $\eta\in H_\sigma$,
$$
|\langle\sigma(g)\eta,\eta\rangle-\langle\sigma(L_gf)\eta,\eta\rangle|\leq\|\eta\|\,\|\eta-\sigma(f)\eta\| .
$$

- (b) For finitely many unitary representations $\sigma_j$ and vectors $\eta_j\in H_{\sigma_j}$,
$$
\Bigl|\sum_j\langle\sigma_j(g)\eta_j,\eta_j\rangle-\sum_j\langle\sigma_j(L_gf)\eta_j,\eta_j\rangle\Bigr|^2\leq\sum_j\|\eta_j\|^2\cdot\sum_j\|\eta_j-\sigma_j(f)\eta_j\|^2 .
$$

- (c) $\|\eta-\sigma(f)\eta\|^2=\|\eta\|^2-2\operatorname{Re}\langle\sigma(f)\eta,\eta\rangle+\langle\sigma(f^**f)\eta,\eta\rangle$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.CoefficientApproximation.norm_coefficient_sub_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/846924398b2452b11d0236d641fa1370df594e3f/Papers/PedersenFellMooreRanks/Helpers/KernelCoefficientApproximation.lean#L75-L80); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.CoefficientApproximation.norm_sum_coefficient_sub_sq_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/846924398b2452b11d0236d641fa1370df594e3f/Papers/PedersenFellMooreRanks/Helpers/KernelCoefficientApproximation.lean#L116-L125); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.CoefficientApproximation.norm_sub_sq_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/846924398b2452b11d0236d641fa1370df594e3f/Papers/PedersenFellMooreRanks/Helpers/KernelCoefficientApproximation.lean#L84-L92).
:::

:::{prf:proof}

By {prf:ref}`prop-igf-left-translation`, $\sigma(L_gf)=\sigma(g)\sigma(f)$, so the difference in (a) is $\langle\sigma(g)(\eta-\sigma(f)\eta),\eta\rangle$ and the Cauchy–Schwarz inequality applies. Part (b) follows from (a) and the Cauchy–Schwarz inequality for sums. Part (c) is the expansion of the square, with $\|\sigma(f)\eta\|^2=\langle\sigma(f)^*\sigma(f)\eta,\eta\rangle$.
:::

:::{prf:proposition} From kernels to coefficients
:label: prop-wkc-kernels-to-coefficients

Let $\pi$ and $\sigma_i$, $i\in I$, be unitary representations of $G$ such that, as representations of $C^*(G)$, $\ker(\pi)\supseteq\bigcap_i\ker(\sigma_i)$. For every $\xi\in H_\pi$, every compact set $Q\subseteq G$ and every $\varepsilon>0$ there are $i_1,\dots,i_n\in I$ and $\eta_j\in H_{\sigma_{i_j}}$ with

$$
\Bigl|\langle\pi(g)\xi,\xi\rangle-\sum_j\langle\sigma_{i_j}(g)\eta_j,\eta_j\rangle\Bigr|<\varepsilon\qquad(g\in Q).
$$

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.CoefficientApproximation.exists_approximation_of_norm_one`](https://github.com/eulogica/PaperFormalizerToolkit/blob/846924398b2452b11d0236d641fa1370df594e3f/Papers/PedersenFellMooreRanks/Helpers/KernelCoefficientApproximation.lean#L132-L218); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.CoefficientApproximation.exists_approximation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/846924398b2452b11d0236d641fa1370df594e3f/Papers/PedersenFellMooreRanks/Helpers/KernelCoefficientApproximation.lean#L223-L249).
:::

:::{prf:proof}

If $\xi=0$ take the empty sum. By scaling we may assume $\|\xi\|=1$. Let $\delta=\varepsilon/7$. By {prf:ref}`lem-igf-approximate-unit` there is $f\in L^1(G)$ with $\|\xi-\pi(f)\xi\|<\delta$. The map $g\mapsto L_gf$ is continuous from $G$ to $L^1(G)$, and $\|h\|_{C^*(G)}\leq\|h\|_1$, so $\{L_gf:g\in Q\}$ has compact image in $C^*(G)$. Let $T$ be a finite subset of this image such that every $L_gf$ with $g\in Q$ is at distance less than $\delta$ from an element of $T$. Apply {prf:ref}`thm-wkc-vector-functionals` to the finite set $T\cup\{f,f^**f\}$ and the error $\min(\delta,\delta^2)$: there are $\eta_1,\dots,\eta_n$ with $\sum_j\|\eta_j\|^2\leq1$ such that the functionals

$$
\omega(a)=\langle\pi(a)\xi,\xi\rangle,\qquad\Omega(a)=\sum_j\langle\sigma_{i_j}(a)\eta_j,\eta_j\rangle
$$

on $C^*(G)$ satisfy $|\omega(a)-\Omega(a)|<\min(\delta,\delta^2)$ for $a$ in this finite set. Both functionals have norm at most $1$.

Let $g\in Q$. First, $|\langle\pi(g)\xi,\xi\rangle-\omega(L_gf)|\leq\delta$ by {prf:ref}`lem-wkc-comparison`(a). Secondly, choosing $a\in T$ within $\delta$ of $L_gf$, we get $|\omega(L_gf)-\Omega(L_gf)|\leq3\delta$. Thirdly, by {prf:ref}`lem-wkc-comparison`(c) for $\pi$,

$$
1-2\operatorname{Re}\omega(f)+\omega(f^**f)=\|\xi-\pi(f)\xi\|^2\leq\delta^2,
$$

so by {prf:ref}`lem-wkc-comparison`(c) for the $\sigma_{i_j}$ and the choice of the $\eta_j$,

$$
\sum_j\|\eta_j-\sigma_{i_j}(f)\eta_j\|^2=\sum_j\|\eta_j\|^2-2\operatorname{Re}\Omega(f)+\Omega(f^**f)\leq\delta^2+2\delta^2+\delta^2=4\delta^2 .
$$

{prf:ref}`lem-wkc-comparison`(b) now gives $|\sum_j\langle\sigma_{i_j}(g)\eta_j,\eta_j\rangle-\Omega(L_gf)|\leq2\delta$. Adding the three estimates, the error at $g$ is at most $6\delta<\varepsilon$.
:::

:::{prf:proposition} From coefficients to kernels
:label: prop-wkc-coefficients-to-kernels

Let $\pi$ and $\sigma_i$, $i\in I$, be unitary representations of $G$. Suppose that every diagonal coefficient of $\pi$ is a limit, uniformly on compact sets, of finite sums of diagonal coefficients of the $\sigma_i$. Then $\ker(\pi)\supseteq\bigcap_i\ker(\sigma_i)$ in $C^*(G)$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.CoefficientApproximation.integratedForm_eq_zero_of_approximation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/846924398b2452b11d0236d641fa1370df594e3f/Papers/PedersenFellMooreRanks/Helpers/KernelCoefficientApproximation.lean#L320-L399).
:::

:::{prf:proof}

Let $a\in C^*(G)$ with $\sigma_i(a)=0$ for all $i$, and put $c=a^*a$. For $\xi\in H_\pi$ we have $\|\pi(a)\xi\|^2=\langle\pi(c)\xi,\xi\rangle$, and we show that this number is arbitrarily small. Let $0<\delta\leq1$. Functions with compact support are dense in $L^1(G)$, so there are $f\in L^1(G)$ and a compact set $Q$ with $f=0$ outside $Q$ and $\|c-f\|_{C^*(G)}\leq\delta$. By hypothesis there are $\eta_1,\dots,\eta_n$ with

$$
\Bigl|\langle\pi(g)\xi,\xi\rangle-\sum_j\langle\sigma_{i_j}(g)\eta_j,\eta_j\rangle\Bigr|<\frac{\delta}{1+\|f\|_1}\qquad(g\in Q\cup\{1\}).
$$

At $g=1$ this gives $\sum_j\|\eta_j\|^2\leq\|\xi\|^2+1$. Let $\Omega(b)=\sum_j\langle\sigma_{i_j}(b)\eta_j,\eta_j\rangle$ for $b\in C^*(G)$; so $\Omega(c)=0$ and $\|\Omega\|\leq\|\xi\|^2+1$. Multiplying by $f$ and integrating over $Q$ we get $|\langle\pi(f)\xi,\xi\rangle-\Omega(f)|\leq\delta$. Hence

$$
|\langle\pi(c)\xi,\xi\rangle|\leq|\langle\pi(c-f)\xi,\xi\rangle|+|\langle\pi(f)\xi,\xi\rangle-\Omega(f)|+|\Omega(f-c)|\leq\bigl(2\|\xi\|^2+2\bigr)\delta .
$$

As $\delta$ was arbitrary, $\pi(a)\xi=0$.
:::

:::{prf:theorem} Weak containment and coefficients, 3.4.4, 18.1.3 and 18.1.4 of {cite}`Dixmier1977`
:label: thm-wkc-coefficients

Let $G$ be a locally compact group, $\pi$ a unitary representation of $G$ and $\mathcal{S}$ a set of unitary representations of $G$. Then $\pi$ is weakly contained in $\mathcal{S}$, as a representation of $C^*(G)$, if and only if every diagonal coefficient of $\pi$ is a limit, uniformly on compact subsets of $G$, of finite sums of diagonal coefficients of members of $\mathcal{S}$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.CoefficientApproximation.kernel_le_iff_approximation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/846924398b2452b11d0236d641fa1370df594e3f/Papers/PedersenFellMooreRanks/Helpers/KernelCoefficientApproximation.lean#L404-L411); Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.dixmier_coefficient_kernel_weakContainment_source`](https://github.com/eulogica/PaperFormalizerToolkit/blob/846924398b2452b11d0236d641fa1370df594e3f/Papers/PedersenFellMooreRanks/Helpers/CoefficientKernelWeakContainment.lean#L56-L75).
:::

:::{prf:proof}

Combine {prf:ref}`prop-wkc-kernels-to-coefficients` and {prf:ref}`prop-wkc-coefficients-to-kernels`.
:::

:::{prf:example}
:label: ex-wkc-trivial-representation

The diagonal coefficients of the one-dimensional trivial representation are constant functions. So the trivial representation of $G$ is weakly contained in the left translation representation on $L^2(G)$ if and only if, for every compact $Q\subseteq G$ and every $\varepsilon>0$, there are $\eta_1,\dots,\eta_n\in L^2(G)$ with $|1-\sum_j\langle L_g\eta_j,\eta_j\rangle|<\varepsilon$ for $g\in Q$. This happens for $G=\mathbb{Z}$: take one vector $\eta=N^{-1/2}1_{\{1,\dots,N\}}$, for which $\langle L_g\eta,\eta\rangle=1-|g|/N$ when $|g|\leq N$.
:::

(sec-wkc-restriction)=
## Restriction to closed subgroups

The analytic form of weak containment refers only to the group, not to its C*-algebra. This is useful for a closed subgroup $H$ of $G$, since the natural homomorphism defined on $C^*(H)$ takes its values in the multiplier algebra of $C^*(G)$ and not, in general, in $C^*(G)$.

:::{prf:theorem} Restriction preserves weak containment, Proposition F.3.4 of {cite}`BekkaHarpeValette2008`
:label: thm-wkc-restriction

Let $H$ be a closed subgroup of a locally compact group $G$. If a unitary representation $\pi$ of $G$ is weakly contained in a set $\mathcal{S}$ of unitary representations of $G$, then $\pi|_H$ is weakly contained in $\{\sigma|_H:\sigma\in\mathcal{S}\}$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.restrictionWeakContainment_preserved_by_family`](https://github.com/eulogica/PaperFormalizerToolkit/blob/846924398b2452b11d0236d641fa1370df594e3f/Papers/PedersenFellMooreRanks/Helpers/Restriction.lean#L162-L189).
:::

:::{prf:proof}

A compact subset of $H$ is a compact subset of $G$, and the diagonal coefficients of $\pi|_H$ and $\sigma|_H$ are the restrictions to $H$ of those of $\pi$ and $\sigma$. So the approximation of {prf:ref}`thm-wkc-coefficients` for $\pi$ and $\mathcal{S}$ on compact subsets of $G$ gives the approximation for the restrictions on compact subsets of $H$.
:::

:::{prf:corollary} A closed condition
:label: cor-wkc-restriction-closed

Let $H$ be a closed subgroup of a locally compact group $G$ and $\mathcal{X}\subseteq\widehat H$. The set of classes $[\pi]\in\widehat G$ such that $\pi|_H$ is weakly contained in $\mathcal{X}$ is closed in $\widehat G$.

Formalised in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.restrictionWeakContainment_isClosed`](https://github.com/eulogica/PaperFormalizerToolkit/blob/846924398b2452b11d0236d641fa1370df594e3f/Papers/PedersenFellMooreRanks/Helpers/Restriction.lean#L196-L226).
:::

:::{prf:proof}

Let $Y$ be this set and $[\pi]$ a point of its closure. By the definition of the Fell topology $\pi$ is weakly contained in $Y$, so $\pi|_H$ is weakly contained in $\{\sigma|_H:[\sigma]\in Y\}$ by {prf:ref}`thm-wkc-restriction`. An element of $C^*(H)$ annihilated by $\mathcal{X}$ is annihilated by every $\sigma|_H$ with $[\sigma]\in Y$, hence by $\pi|_H$. So $[\pi]\in Y$.
:::

% formalisation-note
Every theorem, proposition, lemma and corollary of this entry is proved in Lean in the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/846924398b2452b11d0236d641fa1370df594e3f/Papers/PedersenFellMooreRanks/Helpers) (commit `8469243`, Lean 4.33.0 with Mathlib), in the files `VectorFunctionalApproximation`, `KernelCoefficientApproximation`, `CoefficientKernelWeakContainment` and `Restriction` of `Papers/PedersenFellMooreRanks/Helpers`; {prf:ref}`ex-wkc-trivial-representation` and the examples of the introduction are not formalised. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The group is an arbitrary locally compact Hausdorff group, without countability assumptions. Mathlib's inner products are linear in the second variable, so the coefficient written $\langle\pi(g)\xi,\xi\rangle$ here is $\langle\xi,\pi(g)\xi\rangle$ there. In {prf:ref}`thm-wkc-restriction` and {prf:ref}`cor-wkc-restriction-closed` the set $\mathcal{S}$ consists of classes in the dual, with chosen representatives. These results replaced two axioms of an earlier version of the formalisation of {cite}`CodenottiLupiniMilizia2026`, which uses them for {prf:ref}`lem-fmr-coefficient-kernel` and {prf:ref}`lem-fmr-restriction-weak-containment`.
