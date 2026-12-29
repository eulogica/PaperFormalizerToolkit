---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-pts-property-t)=
# Property (T) by sums of squares

A countable group has Kazhdan's property (T) if every unitary representation with almost invariant unit vectors has a nonzero invariant vector ({prf:ref}`def-dsp-property-t`). Kazhdan proved that $\mathrm{SL}_n(\mathbb{Z})$ has this property for $n\geq3$, using that it is a lattice in $\mathrm{SL}_n(\mathbb{R})$ (Theorem 1.4.15 and Example 1.7.4 of {cite}`BekkaHarpeValette2008`). Shalom gave a proof for the discrete group itself, based on bounded generation by elementary matrices {cite}`Shalom1999`.

A third method is due to Ozawa, and to Netzer and Thom. Let $S$ be a finite symmetric set of generators of $\Gamma$ and $\Delta=\sum_{s\in S}(1-s)$ in the group ring $\mathbb{R}[\Gamma]$. Ozawa proved that $\Gamma$ has property (T) if and only if $\Delta^2-\varepsilon\Delta$ is a sum of hermitian squares in $\mathbb{R}[\Gamma]$ for some $\varepsilon>0$ {cite}`Ozawa2016`. So property (T) can be certified by finitely many numbers, and Netzer and Thom found such a certificate for $\mathrm{SL}_3(\mathbb{Z})$ with a computer {cite}`NetzerThom2015`. This entry proves that a certificate implies property (T), explains how certificates are checked in exact arithmetic, and derives property (T) for $\mathrm{SL}_3(\mathbb{Z})$ from a certificate that has been verified by a proof assistant.

This entry contains:

- [](#sec-pts-spectral-gap): invariant vectors from a spectral gap ({prf:ref}`thm-pts-spectral-gap`);

- [](#sec-pts-certificates): certificates and their verification ({prf:ref}`thm-pts-certificate`);

- [](#sec-pts-sl3): the group $\mathrm{SL}_3(\mathbb{Z})$ ({prf:ref}`thm-pts-sl3-gap` and {prf:ref}`thm-pts-sl3`).

Unitary representations are written as actions $v\mapsto gv$.

(sec-pts-spectral-gap)=
## Invariant vectors from a spectral gap

:::{prf:definition} Laplacian and energy
:label: def-pts-laplacian

Let $\Gamma$ be a group with a unitary representation on a Hilbert space $H$ and $S\subseteq\Gamma$ a finite nonempty set with $S=S^{-1}$. The *Laplacian* is the operator $Dv=\sum_{s\in S}(v-sv)$ on $H$. The *energy* of $v\in H$ is $\mathcal{E}(v)=\sum_{s\in S}\|sv-v\|^2$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.PropertyT.laplacian`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Foundations/Operator/PropertyT/SpectralGap.lean#L30-L30); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.PropertyT.energy`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Foundations/Operator/PropertyT/SpectralGap.lean#L33-L33).
:::

:::{prf:lemma}
:label: lem-pts-averaging

The operator $D$ is self-adjoint, $\mathcal{E}(v)=2\langle Dv,v\rangle$, $\|Dv\|^2\leq|S|\,\mathcal{E}(v)$ and $\mathcal{E}(v)\leq4|S|\,\|v\|^2$ for $v\in H$. Let $T=1-\frac{1}{2|S|}D$. If $\varepsilon\,\mathcal{E}(v)\leq\|Dv\|^2$ for all $v\in H$, then

$$
\mathcal{E}(Tv)\leq\Bigl(1-\frac{\varepsilon}{|S|}\Bigr)\mathcal{E}(v),\qquad\|Tv-v\|^2\leq\frac{\mathcal{E}(v)}{4|S|}\qquad(v\in H).
$$

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.PropertyT.inner_laplacian`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Foundations/Operator/PropertyT/SpectralGap.lean#L63-L76); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.PropertyT.energy_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Foundations/Operator/PropertyT/SpectralGap.lean#L51-L60); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.PropertyT.energy_averagingStep_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Foundations/Operator/PropertyT/SpectralGap.lean#L101-L139); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.PropertyT.norm_averagingStep_sub_sq_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Foundations/Operator/PropertyT/SpectralGap.lean#L141-L152).
:::

:::{prf:proof}

Since $S=S^{-1}$, $D$ is self-adjoint. We have $\|sv-v\|^2=2\|v\|^2-2\operatorname{Re}\langle sv,v\rangle$, and $\langle Dv,v\rangle$ is real, so $\mathcal{E}(v)=2\langle Dv,v\rangle$. The two estimates follow from the Cauchy–Schwarz inequality and from $\|sv-v\|\leq2\|v\|$. With $t=\frac1{2|S|}$ we compute

$$
\mathcal{E}(v-tDv)=\mathcal{E}(v)-4t\|Dv\|^2+t^2\mathcal{E}(Dv)\leq\mathcal{E}(v)-2t\|Dv\|^2\leq(1-2t\varepsilon)\,\mathcal{E}(v),
$$

because $t^2\mathcal{E}(Dv)\leq4|S|t^2\|Dv\|^2=2t\|Dv\|^2$. Finally, $\|Tv-v\|^2=t^2\|Dv\|^2\leq t^2|S|\,\mathcal{E}(v)$.
:::

:::{prf:theorem} Invariant vectors from a spectral gap, after Ozawa, {cite}`Ozawa2016`
:label: thm-pts-spectral-gap

Let $S$ be a finite nonempty set of generators of $\Gamma$ with $S=S^{-1}$ and $0<\varepsilon\leq|S|$. Let $\Gamma$ act by unitaries on a Hilbert space $H$ such that $\varepsilon\,\mathcal{E}(v)\leq\|Dv\|^2$ for all $v\in H$. If there is a unit vector $\xi\in H$ with $\|s\xi-\xi\|\leq\frac{\varepsilon}{2|S|}$ for all $s\in S$, then there is a nonzero invariant vector in $H$. If the inequality holds in all unitary representations of $\Gamma$ with the same $\varepsilon$, then $\Gamma$ has property (T).

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.PropertyT.exists_invariant_of_spectralGap`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Foundations/Operator/PropertyT/SpectralGap.lean#L179-L235).
:::

:::{prf:proof}

Let $\delta=\frac{\varepsilon}{2|S|}$, so that $\delta\leq\frac12$ and $\mathcal{E}(\xi)\leq|S|\delta^2$. As $1-\varepsilon/|S|=1-2\delta\leq(1-\delta)^2$, {prf:ref}`lem-pts-averaging` gives

$$
\mathcal{E}(T^n\xi)\leq(1-\delta)^{2n}|S|\delta^2,\qquad\|T^{n+1}\xi-T^n\xi\|\leq\tfrac{\delta}{2}(1-\delta)^n .
$$

So $T^n\xi$ converges to a vector $\eta$ with $\|\eta-\xi\|\leq\sum_n\frac\delta2(1-\delta)^n=\frac12$, thus $\eta\neq0$. By continuity $\mathcal{E}(\eta)=0$. So $\eta$ is fixed by $S$, and hence by $\Gamma$.
:::

(sec-pts-certificates)=
## Certificates

A lower bound for $\|Dv\|^2$ in all unitary representations is an identity in the group ring together with the inequalities $\|gv-v\|^2\geq0$. The following theorem states this in terms of integers. In the application $d_x=1$ for $x\in S$ and $d_x=0$ for the other elements of $E$. A solution over the real numbers is found by semidefinite programming. After scaling and rounding to integers the errors are absorbed by the coefficients $c(g)$, which only have to be nonnegative.

:::{prf:theorem} Correctness of certificates
:label: thm-pts-certificate

Let $\Gamma$ be a group, $E\subseteq\Gamma$ finite, $N,e\in\mathbb{Z}$, and let $d_x\in\mathbb{Z}$ and $q_x\in\mathbb{Z}^m$ for $x\in E$. Let $R_{xy}=Nd_xd_y-q_x\cdot q_y$ and $r_x=\sum_{y\in E}R_{xy}-ed_x$, and for $g\in\Gamma$ let

$$
c(g)=\sum_{x\in E,\ x=g}r_x+\sum_{x\in E,\ x^{-1}=g}r_x-\sum_{x,y\in E,\ x^{-1}y=g}R_{xy} .
$$

If $c(g)\geq0$ for all $g\neq1$, then for every unitary representation of $\Gamma$ and every vector $v$

$$
e\sum_{x\in E}d_x\|xv-v\|^2\leq N\,\Bigl\|\sum_{x\in E}d_x(xv-v)\Bigr\|^2 .
$$

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.PropertyT.le_of_certificate`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Foundations/Operator/PropertyT/Certificate.lean#L312-L384).
:::

:::{prf:proof}

Let $\theta(g)=\|gv-v\|^2$ and $u_x=xv-v$. Then $\theta(1)=0$, $\theta(g^{-1})=\theta(g)$ and $\|u_x-u_y\|^2=\theta(x^{-1}y)$, so

$$
2\operatorname{Re}\langle u_x,u_y\rangle=\theta(x)+\theta(y)-\theta(x^{-1}y) .
$$

Since $R$ is symmetric, we obtain

$$
2N\Bigl\|\sum_xd_xu_x\Bigr\|^2-2\sum_{i=1}^m\Bigl\|\sum_xq_{x,i}u_x\Bigr\|^2=2\sum_{x,y}R_{xy}\operatorname{Re}\langle u_x,u_y\rangle=2\sum_{x,y}R_{xy}\theta(x)-\sum_{x,y}R_{xy}\theta(x^{-1}y) .
$$

Subtracting $2e\sum_xd_x\theta(x)$ from the right-hand side gives $\sum_gc(g)\theta(g)$, which is nonnegative by assumption. The second sum on the left-hand side is nonnegative as well, and the assertion follows.
:::

(sec-pts-sl3)=
## The group \texorpdfstring{$\mathrm{SL}_3(\mathbb{Z})$}{SL3(Z)}

For $i\neq j$ let $E_{ij}\in\mathrm{SL}_3(\mathbb{Z})$ be the elementary matrix with the entry $1$ at $(i,j)$, and let $S$ be the set of the twelve matrices $E_{ij}^{\pm1}$.

:::{prf:lemma} Generation by elementary matrices
:label: lem-pts-generation

The set $S$ generates $\mathrm{SL}_3(\mathbb{Z})$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.PropertyT.closure_sl3Generators`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Foundations/Operator/PropertyT/SL3.lean#L129-L139).
:::

:::{prf:proof}

Multiplication by powers of $E_{ij}$ and $E_{ji}$ from the left performs Euclid's algorithm on the entries at $i$ and $j$ of a column. In this way we can replace a pair $(p,q)$ by $(d,0)$ with $d\geq0$. So a matrix $C\in\mathrm{SL}_3(\mathbb{Z})$ can be transformed by left multiplication with elements of the generated subgroup into an upper triangular matrix, first by clearing the first column and then the last entry of the second column. The first two diagonal entries can be chosen nonnegative. Since the determinant is $1$, all diagonal entries are $1$. Such a matrix is a product of powers of $E_{12}$, $E_{13}$ and $E_{23}$.
:::

:::{prf:theorem} Spectral gap of $\mathrm{SL}_3(\mathbb{Z})$, by the method of Netzer and Thom, {cite}`NetzerThom2015`
:label: thm-pts-sl3-gap

For every unitary representation of $\mathrm{SL}_3(\mathbb{Z})$ on a Hilbert space and every vector $v$

$$
\frac{23826827}{2500000000}\sum_{s\in S}\|sv-v\|^2\leq\Bigl\|\sum_{s\in S}(v-sv)\Bigr\|^2 .
$$

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.PropertyT.sl3_spectralGap`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Foundations/Operator/PropertyT/SL3.lean#L179-L216); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.PropertyT.check_sl3Certificate`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Foundations/Operator/PropertyT/SL3Certificate.lean#L497-L499).
:::

:::{prf:proof}

We apply {prf:ref}`thm-pts-certificate` with $N=2500000000$, $e=23826827$ and a set $E$ of $84$ matrices. They are the $12$ elements of $S$, the $24$ products of two commuting elements of $S$ with entries in the same row or in the same column, and the $48$ products $E_{ij}^{\pm1}E_{jk}^{\pm1}$ and $E_{jk}^{\pm1}E_{ij}^{\pm1}$ with $\{i,j,k\}=\{1,2,3\}$. We put $d_x=1$ for $x\in S$ and $d_x=0$ otherwise. The $84$ vectors $q_x\in\mathbb{Z}^{49}$ are listed in the file `SL3Certificate.lean` of the formalisation. The coefficients $c(g)$ are obtained from the $84^2$ products $x^{-1}y$ by a computation with integers, and all of them with $g\neq1$ are nonnegative. This computation has been carried out inside the logic of the proof assistant Lean, so the search for the numbers $q_x$ does not have to be trusted.
:::

:::{prf:theorem} Kazhdan, Example 1.7.4 of {cite}`BekkaHarpeValette2008`
:label: thm-pts-sl3

The group $\mathrm{SL}_3(\mathbb{Z})$ has property (T). More precisely, if a unitary representation of $\mathrm{SL}_3(\mathbb{Z})$ has a unit vector $\xi$ with $\|s\xi-\xi\|\leq\frac1{3000}$ for the twelve matrices $s=E_{ij}^{\pm1}$, then it has a nonzero invariant vector.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.PropertyT.sl3_exists_invariant`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Foundations/Operator/PropertyT/SL3.lean#L221-L230); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.bhv2008_example_1_7_4_i_SL3Z`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/PublishedSL3PropertyT.lean#L21-L25).
:::

:::{prf:proof}

Let $\varepsilon=\frac{23826827}{2500000000}$. By {prf:ref}`lem-pts-generation` and {prf:ref}`thm-pts-sl3-gap` the hypotheses of {prf:ref}`thm-pts-spectral-gap` are satisfied, and $\frac{\varepsilon}{2\cdot12}>\frac1{3000}$.
:::

Property (T) of $\mathrm{SL}_3(\mathbb{Z})$ is used in [](#sec-dsp-crossed-product) for the ergodic action of this group on its dyadic completion.

% formalisation-note
Every theorem and lemma of this entry is proved in Lean in the PaperFormalizer toolkit ([commit `a8e1b4a`](https://github.com/eulogica/PaperFormalizerToolkit/tree/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Foundations/Operator/PropertyT), Lean 4.33.0 with Mathlib), in the files of `Toolkit/Foundations/Operator/PropertyT`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`; in particular the certificate is checked by the kernel of Lean and not by compiled code. In Lean the coefficients $c(g)$ are computed by sorting and merging lists, and the theorem on certificates is stated for this computation. The proofs replace an axiom of an earlier version of the formalisation of {cite}`LupiniDixmierSpectra2026`, which quoted property (T) of $\mathrm{SL}_3(\mathbb{Z})$ from {cite}`BekkaHarpeValette2008`. Ozawa's converse, that property (T) implies the existence of a certificate, is not formalised.
