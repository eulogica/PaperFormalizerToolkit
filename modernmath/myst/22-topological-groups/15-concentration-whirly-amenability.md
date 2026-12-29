---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-cwa-concentration)=
# Concentration of measure and whirly amenability

Let $G$ be the group of measurable subsets of $[0,1]$, up to sets of measure zero, with the symmetric difference as addition. The distance of two sets is the Lebesgue measure of their symmetric difference. For $n\in\mathbb{N}$ let $K_n$ be the subgroup of all unions of dyadic intervals of length $2^{-n}$. It is a finite group, isomorphic to $(\mathbb{Z}/2\mathbb{Z})^{2^n}$. Like every non-trivial finite group it acts on itself by translations without a fixed point. The groups $K_n$ increase, and their union is dense in $G$. Nevertheless every continuous action of $G$ on a compact space has a fixed point.

The reason for this is a property of the groups $K_n$ for large $n$. On $K_n$ the distance of two elements is the proportion of the dyadic intervals in which they differ. If a set $A\subseteq K_n$ contains at least half of the elements of $K_n$, then almost all elements of $K_n$ are close to $A$, and the exceptions are a proportion of at most $2\exp(-\varepsilon^22^n)$ for the distance $\varepsilon$. This is an instance of Talagrand's inequality for product measures ({prf:ref}`thm-cwa-talagrand`). It follows that a continuous function on $K_n$ that varies little on small distances is almost constant on most of $K_n$ ({prf:ref}`lem-cwa-mean`). If $G$ acts on a compact space, one applies this to the functions $k\mapsto f(kx)$ on $K_n$ and concludes that translations by elements of $G$ hardly change the function $f$ in the mean.

Groups that can be approximated by compact subgroups in this way are called Lévy groups. The idea that concentration of measure leads to fixed points is due to Gromov and Milman {cite}`GromovMilman1983`. Glasner, Tsirelson and Weiss observed that the argument proves more: every invariant probability measure on a compact space on which a Lévy group acts is supported on the set of fixed points {cite}`GlasnerTsirelsonWeiss2005`. Pestov and Schneider call an amenable group with this property *whirly amenable* {cite}`PestovSchneider2017`. There is a second and quite different source of whirly amenable groups. If $G$ is amenable and has no non-trivial unitary representations, then $G$ is whirly amenable ({prf:ref}`thm-cwa-exotic`), since the action of $G$ on a compact space with an invariant measure $\nu$ gives a unitary representation on $L^2(\nu)$.

Both results are used for the universal valued Abelian groups $\mathbb{G}_r(N)$ ([](#sec-uvg-universal-valued-abelian-groups)), which are Lévy groups and have no non-trivial unitary representations. Lévy groups, concentration functions, and amenable, extremely amenable and whirly amenable groups are as in {prf:ref}`def-uvg-levy-group`, {prf:ref}`def-uvg-concentration-function`, {prf:ref}`def-uvg-extremely-amenable` and {prf:ref}`def-uvg-whirly-amenable`.

This entry contains:

- [](#sec-cwa-products): an exponential inequality for the distance to a set in a product space ({prf:ref}`thm-cwa-exponential`) and Talagrand's inequality ({prf:ref}`thm-cwa-talagrand`);

- [](#sec-cwa-whirly): Lévy groups are whirly amenable ({prf:ref}`thm-cwa-levy`), and amenable groups without non-trivial unitary representations are whirly amenable ({prf:ref}`thm-cwa-exotic`).

(sec-cwa-products)=
## Product spaces

Let $X$ be a countable set with a probability measure $\mu$. On $X^n$ we consider the product measure $\mu^{\otimes n}$. For $x,y\in X^n$ let $h(x,y)$ be the number of coordinates in which $x$ and $y$ differ, and for $A\subseteq X^n$ let

$$
h(x,A)=\min_{y\in A}h(x,y)\in\{0,1,\ldots,n\},
$$

with $h(x,A)=\infty$ if $A=\emptyset$. The space $X^0$ has one point.

:::{prf:lemma} An elementary inequality
:label: lem-cwa-elementary

Let $q\geq1$ and let $g\colon X\to[0,1]$ be a function. Then

$$
\int_X\min\bigl\{q,1/g\bigr\}\,d\mu\cdot\int_Xg\,d\mu\leq\frac{(1+q)^2}{4q},
$$

where $1/0=\infty$.

Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.NiemiecUniversalGroups260925151v1.four_mul_lintegral_min_inv_mul_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/NiemiecUniversalGroups260925151v1/Helpers/ProductConcentration.lean#L33-L85).
:::

:::{prf:proof}

We have $\min\{q,1/t\}+qt\leq1+q$ for all $t\in[0,1]$. This is clear for $t\leq1/q$. On the interval $[1/q,1]$ the function $1/t+qt$ is convex, and its value at both ends is $1+q$. Let $I$ and $J$ be the two integrals. By integration $I+qJ\leq1+q$, and therefore $4qIJ\leq(I+qJ)^2\leq(1+q)^2$.
:::

:::{prf:theorem} Exponential integrability of the distance, {cite}`Talagrand1995`
:label: thm-cwa-exponential

Let $q\geq1$ and $n\in\mathbb{N}$. Every non-empty set $A\subseteq X^n$ satisfies

$$
\mu^{\otimes n}(A)\int_{X^n}q^{h(x,A)}\,d\mu^{\otimes n}(x)\leq\Bigl(\frac{(1+q)^2}{4q}\Bigr)^n.
$$

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.lintegral_hammingExp_mul_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/NiemiecUniversalGroups260925151v1/Helpers/ProductConcentration.lean#L131-L223).
:::

:::{prf:proof}

We use induction on $n$. For $n=0$ both sides are $1$. Let $c=(1+q)^2/(4q)$, and assume the inequality for $n$. Let $A\subseteq X^{n+1}=X\times X^n$ be non-empty and let $P=\mu^{\otimes n}$. For $\omega\in X$ let $A_\omega=\{z\in X^n\mid(\omega,z)\in A\}$, and let $B$ be the union of the sets $A_\omega$. We may assume that $P(B)>0$, as otherwise $A$ has measure zero.

A point $(\omega,z)$ can be moved into $A$ by changing $h(z,A_\omega)$ coordinates of $z$, or by changing $h(z,B)$ coordinates of $z$ and possibly $\omega$. So

$$
h((\omega,z),A)\leq\min\bigl\{h(z,A_\omega),\,1+h(z,B)\bigr\}.
$$

By the induction hypothesis for $A_\omega$ and for $B$ we obtain

$$
\int_{X^n}q^{h((\omega,z),A)}\,dP(z)\leq\min\Bigl\{\frac{c^n}{P(A_\omega)},\,\frac{q\,c^n}{P(B)}\Bigr\}=\frac{c^n}{P(B)}\min\Bigl\{q,\frac1{g(\omega)}\Bigr\},\qquad g(\omega)=\frac{P(A_\omega)}{P(B)}\leq1.
$$

This also holds if $P(A_\omega)=0$. We integrate over $\omega$ and use $\mu^{\otimes(n+1)}(A)=\int_XP(A_\omega)\,d\mu(\omega)=P(B)\int_Xg\,d\mu$. By {prf:ref}`lem-cwa-elementary` the product of $\mu^{\otimes(n+1)}(A)$ and the integral of $q^{h(\cdot,A)}$ is at most

$$
c^n\int_X\min\{q,1/g\}\,d\mu\cdot\int_Xg\,d\mu\leq c^{n+1}.\qedhere
$$
:::

:::{prf:theorem} Talagrand's inequality, Proposition 2.1.1 of {cite}`Talagrand1995`
:label: thm-cwa-talagrand

Let $n\geq1$, and let $\delta_n(x,y)=h(x,y)/n$ be the normalised Hamming distance on $X^n$. If $A\subseteq X^n$ and $\mu^{\otimes n}(A)\geq1/2$, then

$$
\mu^{\otimes n}\bigl(\{x\in X^n\mid\delta_n(x,A)\geq\varepsilon\}\bigr)\leq2\exp(-\varepsilon^2n)\qquad\text{for all }\varepsilon>0.
$$

So the concentration function of $(X^n,\delta_n,\mu^{\otimes n})$ is at most $2\exp(-\varepsilon^2n)$ at $\varepsilon>0$, and these spaces form a Lévy sequence.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.discreteProductConcentration_holds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/NiemiecUniversalGroups260925151v1/Helpers/ProductConcentration.lean#L348-L371); Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.pi_measureReal_far_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/NiemiecUniversalGroups260925151v1/Helpers/ProductConcentration.lean#L228-L295).
:::

:::{prf:proof}

Let $F$ be the set of all $x$ with $h(x,A)\geq\varepsilon n$, and let $q=e^{2\varepsilon}$. Then

$$
\frac{(1+q)^2}{4q}=\Bigl(\frac{e^\varepsilon+e^{-\varepsilon}}2\Bigr)^2=\cosh(\varepsilon)^2\leq e^{\varepsilon^2},
$$

because $\cosh(\varepsilon)=\sum_k\varepsilon^{2k}/(2k)!\leq\sum_k\varepsilon^{2k}/(2^kk!)=e^{\varepsilon^2/2}$. On $F$ the function $q^{h(x,A)}$ is at least $e^{2\varepsilon^2n}$. By {prf:ref}`thm-cwa-exponential`

$$
\tfrac12\,e^{2\varepsilon^2n}\,\mu^{\otimes n}(F)\leq\mu^{\otimes n}(A)\int_{X^n}q^{h(x,A)}\,d\mu^{\otimes n}(x)\leq e^{\varepsilon^2n}.\qedhere
$$
:::

The exponent $\varepsilon^2n$ is of the right order. Let $\mu$ be the uniform distribution on $\{0,1\}$, let $n$ be even, and let $A$ be the set of all $x\in\{0,1\}^n$ with at most $n/2$ coordinates equal to $1$. Then $\delta_n(x,A)\geq\varepsilon$ if and only if at least $n/2+\varepsilon n$ coordinates of $x$ are $1$. For $\varepsilon=tn^{-1/2}$ with a fixed $t>0$ the probability of this event converges, by the central limit theorem, to the probability that a standard normal random variable is at least $2t$. This is larger than $2\exp(-ct^2)$ for every $c>2$ if $t$ is large enough.

(sec-cwa-whirly)=
## Whirly amenable groups

:::{prf:lemma} Functions on spaces with concentration
:label: lem-cwa-mean

For all $M>0$ and $\varepsilon>0$ there is $\delta>0$ with the following property. Let $K$ be a metric space with a Borel probability measure $m$, and let $r>0$ be such that every Borel set $A\subseteq K$ with $m(A)\geq1/2$ satisfies

$$
m\bigl(\{k\in K\mid d(k,a)<r\text{ for some }a\in A\}\bigr)\geq1-\delta.
$$

Let $\theta\colon K\to[-M,M]$ be a continuous function with $|\theta(k)-\theta(k')|\leq\delta$ whenever $d(k,k')<r$. Then there is a number $c$ with $\int_K|\theta-c|\,dm\leq\varepsilon$.

Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.NiemiecUniversalGroups260925151v1.exists_integral_abs_sub_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/NiemiecUniversalGroups260925151v1/Helpers/LevyWhirly.lean#L40-L120).
:::

:::{prf:proof}

Let $\delta=\varepsilon/(1+4M)$, and let $c$ be a median of $\theta$, that is, a number such that each of the sets $\{\theta\leq c\}$ and $\{\theta\geq c\}$ has measure at least $1/2$. Then $c\in[-M,M]$. The points of distance less than $r$ from the first set satisfy $\theta\leq c+\delta$, and those of distance less than $r$ from the second set satisfy $\theta\geq c-\delta$. So $|\theta-c|\leq\delta$ outside a set of measure at most $2\delta$. On this set $|\theta-c|\leq2M$. The integral is at most $\delta+4M\delta=\varepsilon$.
:::

:::{prf:lemma} Measures supported on fixed points
:label: lem-cwa-fixed-points

Let a topological group $G$ act continuously on a compact Hausdorff space $X$, and let $\nu$ be a regular Borel probability measure on $X$. If for every $g\in G$ and every continuous function $f\colon X\to\mathbb{R}$ the equation $f(gx)=f(x)$ holds for $\nu$-almost all $x$, then the set of fixed points of $G$ has measure $1$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.measure_fixedPoints_eq_one`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/NiemiecUniversalGroups260925151v1/Helpers/WhirlyAmenability.lean#L37-L57).
:::

:::{prf:proof}

The set of fixed points is closed. Let $U$ be its complement. As $\nu$ is regular, it is enough to show that every compact set $C\subseteq U$ has measure zero. For $x\in C$ there are $g\in G$ with $gx\neq x$ and a continuous function $f$ with $f(gx)\neq f(x)$. The set $\{y\in X\mid f(gy)\neq f(y)\}$ is an open neighbourhood of $x$ and has measure zero by assumption. Finitely many of these neighbourhoods cover $C$.
:::

:::{prf:theorem} Glasner–Tsirelson–Weiss, Remark 1.4 of {cite}`GlasnerTsirelsonWeiss2005`
:label: thm-cwa-levy

Every Lévy group is whirly amenable.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.LevyGroup.whirlyAmenable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/NiemiecUniversalGroups260925151v1/Helpers/LevyWhirly.lean#L188-L297); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.NiemiecUniversalGroups260925151v1.levyWhirlyExtremeImplications_holds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/NiemiecUniversalGroups260925151v1/Helpers/LevyWhirly.lean#L301-L302).
:::

:::{prf:proof}

Let $G$ be a Lévy group with a compatible left-invariant metric $d$. Let $K_1\subseteq K_2\subseteq\cdots$ be compact subgroups with dense union $K$ whose normalised Haar measures $m_i$ form a Lévy sequence. Let $G$ act continuously on a non-empty compact Hausdorff space $X$. We shall use that for every continuous function $f\colon X\to\mathbb{R}$ and every $\delta>0$ there is $r>0$ with

$$
|f(gx)-f(x)|\leq\delta\qquad\text{for all }x\in X\text{ and all }g\in G\text{ with }d(g,1)<r.
$$

This follows from the compactness of $X$. In particular the map $g\mapsto f(g\,\cdot)$ from $G$ to $C(X)$ is continuous.

*$G$ is amenable.* Let $x_0\in X$, and let $\nu_i$ be the image of $m_i$ under the map $k\mapsto kx_0$ from $K_i$ to $X$. It is invariant under $K_i$. Let $\nu$ be a cluster point of the sequence $(\nu_i)$ in the weak* topology. For $g\in K$ the measures $\nu_i$ are invariant under $g$ if $i$ is large, so $\nu$ is invariant under $g$. As $\int f(gx)\,d\nu(x)$ depends continuously on $g\in G$, the measure $\nu$ is invariant under $G$.

*Invariant measures.* Let $\nu$ be an invariant regular Borel probability measure on $X$, let $f\colon X\to[-M,M]$ be continuous, with $M>0$, and let $g\in K$. We claim that $\int_X|f(gx)-f(x)|\,d\nu(x)=0$. Let $\varepsilon>0$, let $\delta$ be the number of {prf:ref}`lem-cwa-mean`, and choose $r$ for $f$ and $\delta$ as above. There is $i$ such that $g\in K_i$ and such that every Borel set $A\subseteq K_i$ with $m_i(A)\geq1/2$ has an $r$-neighbourhood of measure at least $1-\delta$. Let $x\in X$ and consider the function $\theta(k)=f(k^{-1}x)$ on $K_i$. If $d(k,k')<r$, then $d(k^{-1}k',1)=d(k',k)<r$ and

$$
|\theta(k)-\theta(k')|=\bigl|f(k^{-1}k'\,k'^{-1}x)-f(k'^{-1}x)\bigr|\leq\delta.
$$

By {prf:ref}`lem-cwa-mean` there is a number $c$ with $\int_{K_i}|f(k^{-1}x)-c|\,dm_i(k)\leq\varepsilon$. The Haar measure of a compact group is invariant under translations and under inversion. So we also have

$$
\int_{K_i}|f(kx)-c|\,dm_i(k)\leq\varepsilon\qquad\text{and}\qquad\int_{K_i}|f(gkx)-c|\,dm_i(k)\leq\varepsilon,
$$

and therefore $\int_{K_i}|f(gkx)-f(kx)|\,dm_i(k)\leq2\varepsilon$ for every $x\in X$. We integrate over $x$ and exchange the integrals. Because $\nu$ is invariant under $k$, the integral $\int_X|f(gkx)-f(kx)|\,d\nu(x)$ does not depend on $k$ and is equal to $\int_X|f(gx)-f(x)|\,d\nu(x)$. This number is at most $2\varepsilon$, and $\varepsilon$ was arbitrary.

The function $g\mapsto\int_X|f(gx)-f(x)|\,d\nu(x)$ is continuous on $G$ and vanishes on the dense subgroup $K$. So it vanishes for all $g\in G$, and $f(gx)=f(x)$ for $\nu$-almost all $x$. By {prf:ref}`lem-cwa-fixed-points` the measure $\nu$ is supported on the set of fixed points.
:::

Whirly amenable groups are extremely amenable ({prf:ref}`lem-uvg-whirly-extremely-amenable`). So every Lévy group is extremely amenable. This is the theorem of Gromov and Milman.

:::{prf:example} The group of measurable sets
:label: ex-cwa-measurable-sets

Let $G$ and $K_n$ be the groups considered in the introduction. Assign to an element of $K_n$ the family of zeros and ones that tells which of the $2^n$ dyadic intervals belong to it. This identifies $K_n$ with $\{0,1\}^{2^n}$, the metric of $K_n$ with the normalised Hamming distance and the Haar measure with a product measure. By {prf:ref}`thm-cwa-talagrand` the groups $K_n$ form a Lévy sequence, and $G$ is a Lévy group. So $G$ is whirly amenable and extremely amenable.
:::

:::{prf:theorem} Groups without unitary representations, Remark 5.7 of {cite}`SchneiderSolecki2025`
:label: thm-cwa-exotic

Every strongly exotic topological group is exotic, and every amenable exotic topological group is whirly amenable.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exoticWhirlyImplications_holds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/NiemiecUniversalGroups260925151v1/Helpers/WhirlyAmenability.lean#L161-L162).
:::

:::{prf:proof}

Unitary operators are bounded and invertible, and a strongly continuous representation is weakly continuous. This proves the first assertion.

Let $G$ be amenable and exotic, let $G$ act continuously on a compact Hausdorff space $X$, and let $\nu$ be an invariant regular Borel probability measure on $X$. The operators

$$
(\pi(g)F)(x)=F(g^{-1}x)\qquad(g\in G,\ F\in L^2(X,\nu))
$$

form a unitary representation of $G$ on $L^2(X,\nu)$. It is strongly continuous: for $F\in C(X)$ the functions $\pi(g)F$ converge to $F$ uniformly as $g\to1$, and $C(X)$ is dense in $L^2(X,\nu)$ because $\nu$ is regular. Since $G$ is exotic, $\pi$ is trivial. So for every $g\in G$ and $f\in C(X)$ we have $f(gx)=f(x)$ for $\nu$-almost all $x$, and {prf:ref}`lem-cwa-fixed-points` applies.
:::

A non-trivial compact group is never exotic, since its regular representation is faithful. More generally no locally compact group except the trivial one is exotic. Examples of strongly exotic groups are constructed in [](#sec-pse-exotic) from submeasures that dominate no non-zero measure.

% formalisation-note
Every theorem and lemma of this entry is formalised in Lean in the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/b9f5edada1ca66a647f9cd1b7aaa380600226885/Papers/NiemiecUniversalGroups260925151v1/Helpers) (commit `b9f5eda`, Lean 4.33.0 with Mathlib). The proofs are in the files `ProductConcentration`, `LevyWhirly` and `WhirlyAmenability` of `Papers/NiemiecUniversalGroups260925151v1/Helpers`. The code contains no `sorry`, and the results depend on no axioms other than `propext`, `Classical.choice` and `Quot.sound`. In the formalisation groups are written additively, but they need not be commutative. The set $X$ of [](#sec-cwa-products) carries the $\sigma$-algebra of all subsets, and the distance to a set is described by the function $q^{h(x,A)}$, with values in $[0,\infty]$. The formal version of {prf:ref}`lem-cwa-mean` gives an explicit bound for the integral. The example is not formalised. Until December 2026 the formalisation of the paper on Niemiec's groups assumed {prf:ref}`thm-cwa-talagrand`, {prf:ref}`thm-cwa-levy` and {prf:ref}`thm-cwa-exotic`.
