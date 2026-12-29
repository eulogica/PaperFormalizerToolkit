---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-sct-scattered)=
# Scattered C*-algebras

A topological space is scattered if every nonempty subset has an isolated point. For a locally compact Hausdorff space $X$ an isolated point $x$ is the same as a projection $p$ in $C_0(X)$, the characteristic function of $\{x\}$, such that $pC_0(X)=\mathbb{C}p$. This suggests a definition for a general C*-algebra $A$: every nonzero C*-subalgebra $B$ of $A$ contains a nonzero projection $p$ with $pBp=\mathbb{C}p$ ({prf:ref}`def-lim-constructions`). The compact operators on a Hilbert space have this property, and the algebra $C([0,1])$ does not. How can one recognise a scattered C*-algebra without looking at all its subalgebras?

It suffices to look at spectra of self-adjoint elements: the algebra is scattered if and only if all these spectra are countable. This is one of several characterisations collected by Hida and Koszmider (Theorem 2.2 of {cite}`HidaKoszmider2020`). The proof of one direction constructs, from projections that can be split again and again, a self-adjoint element whose spectrum contains a Cantor set. The proof of the other maps a Cantor set onto an interval. The criterion is used in [](#sec-lim-realisations) for the C*-algebras that realise prescribed ranks.

The spectrum $\sigma(h)$ of an element $h$ of a C*-algebra without unit is computed in the unitisation, so that $0\in\sigma(h)$. In a C*-algebra $D$ with unit $e$, the spectrum of $h\in D$ with respect to a larger C*-algebra is $\sigma_D(h)$ or $\sigma_D(h)\cup\{0\}$.

This entry contains:

- [](#sec-sct-projections): projections in algebras with countable spectra ({prf:ref}`lem-sct-projections`);

- [](#sec-sct-splitting): splitting projections and Cantor sets ({prf:ref}`lem-sct-splitting`);

- [](#sec-sct-criterion): the criterion ({prf:ref}`thm-sct-criterion`).

(sec-sct-projections)=
## Projections from countable spectra

:::{prf:lemma}
:label: lem-sct-projections

Let $A$ be a C*-algebra all of whose self-adjoint elements have countable spectrum, and let $B$ be a C*-subalgebra of $A$.

- (a) If $B\neq0$, then $B$ contains a nonzero projection.

- (b) If $p\in B$ is a nonzero projection with $pBp\neq\mathbb{C}p$, then $p=q+r$ with nonzero projections $q,r\in B$ such that $qr=0$.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.exists_idempotent_separating`](https://github.com/eulogica/PaperFormalizerToolkit/blob/846924398b2452b11d0236d641fa1370df594e3f/Papers/LiminaryCharacterization20261113/Helpers/ScatteredCriterion.lean#L240-L286); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.exists_isStarProjection_mem`](https://github.com/eulogica/PaperFormalizerToolkit/blob/846924398b2452b11d0236d641fa1370df594e3f/Papers/LiminaryCharacterization20261113/Helpers/ScatteredCriterion.lean#L303-L328); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.exists_isStarProjection_lt`](https://github.com/eulogica/PaperFormalizerToolkit/blob/846924398b2452b11d0236d641fa1370df594e3f/Papers/LiminaryCharacterization20261113/Helpers/ScatteredCriterion.lean#L334-L426).
:::

:::{prf:proof}

Let $K\subseteq\mathbb{R}$ be countable and $\lambda,\mu\in\mathbb{R}$ with $\lambda\neq\mu$. Since $K$ is countable, there is an open interval $J$ with end points outside $K$ such that $\lambda\in J$ and $\mu\notin J$. Its characteristic function $1_J$ is continuous on $K$, and it takes the value $1$ at $\lambda$ and $0$ at $\mu$.

(a) Let $h\in B$ be self-adjoint and nonzero. Then $\sigma(h)$ is countable and contains some $\lambda\neq0$. With $K=\sigma(h)$ and $\mu=0$ we obtain a projection $1_J(h)$, which belongs to $B$ because $1_J(0)=0$, and which is nonzero because $1_J(\lambda)=1$.

(b) The C*-algebra $pBp$ has the unit $p$, and it contains a self-adjoint element $h$ that is not a multiple of $p$, because it is spanned by its self-adjoint elements. The spectrum of $h$ in $pBp$ is countable and contains two different points $\lambda$ and $\mu$; otherwise $h$ would be a multiple of $p$ by the functional calculus. Let $q=1_J(h)$ be computed in $pBp$. It is a projection in $pBp$, nonzero as $1_J(\lambda)=1$ and different from $p$ as $1_J(\mu)=0$. Put $r=p-q$.
:::

(sec-sct-splitting)=
## Splitting projections

:::{prf:lemma} Splitting projections and Cantor sets
:label: lem-sct-splitting

Let $\mathcal{P}$ be a nonempty set of nonzero projections of a C*-algebra $A$ such that every $p\in\mathcal{P}$ is the sum of two orthogonal members of $\mathcal{P}$. Then $A$ contains a self-adjoint element with uncountable spectrum.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.exists_not_countable_quasispectrum_of_splitting`](https://github.com/eulogica/PaperFormalizerToolkit/blob/846924398b2452b11d0236d641fa1370df594e3f/Papers/LiminaryCharacterization20261113/Helpers/ScatteredCriterion.lean#L57-L234).
:::

:::{prf:proof}

Choose projections $p_w\in\mathcal{P}$ for all finite sequences $w$ of zeros and ones, starting with the empty sequence, such that $p_w=p_{w0}+p_{w1}$ and $p_{w0}p_{w1}=0$. For each $n$ the projections $p_w$ with $|w|=n$ are mutually orthogonal, and $p_wp_{w'}=p_{w'}$ if $w'$ extends $w$. Let

$$
h_n=\sum_{|w|=n-1}p_{w1}\quad(n\geq1),\qquad h=\sum_{n=1}^\infty4^{-n}h_n .
$$

The $h_n$ are projections, so the series converges and $h$ is self-adjoint. Let $x=(x_1,x_2,\dots)$ be a sequence of zeros and ones and $x|N=(x_1,\dots,x_N)$. For $n\leq N$ the projection $p_{x|N}$ lies below $p_{x|n}$, and so $h_np_{x|N}=x_np_{x|N}$. With $C(x)=\sum_{n=1}^\infty4^{-n}x_n$ we get

$$
\|hp_{x|N}-C(x)p_{x|N}\|\leq\sum_{n>N}4^{-n}\|(h_n-x_n)p_{x|N}\|\leq2\sum_{n>N}4^{-n}\longrightarrow0\qquad(N\to\infty).
$$

As $\|p_{x|N}\|=1$ for all $N$, the element $h-C(x)1$ of the unitisation of $A$ is not invertible. So $C(x)\in\sigma(h)$ for every $x$. The map $C$ is injective, because $\sum_{n>N}4^{-n}<4^{-N}$, and there are uncountably many sequences.
:::

(sec-sct-criterion)=
## The criterion

:::{prf:theorem} Hida–Koszmider, Theorem 2.2, (iii) and (vii) of {cite}`HidaKoszmider2020`
:label: thm-sct-criterion

A C*-algebra is scattered if and only if every self-adjoint element of it has countable spectrum.

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.isScattered_of_countable_quasispectrum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/846924398b2452b11d0236d641fa1370df594e3f/Papers/LiminaryCharacterization20261113/Helpers/ScatteredCriterion.lean#L430-L443); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.countable_quasispectrum_of_isScattered`](https://github.com/eulogica/PaperFormalizerToolkit/blob/846924398b2452b11d0236d641fa1370df594e3f/Papers/LiminaryCharacterization20261113/Helpers/ScatteredCriterion.lean#L447-L519); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.isScattered_iff_countable_quasispectrum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/846924398b2452b11d0236d641fa1370df594e3f/Papers/LiminaryCharacterization20261113/Helpers/ScatteredCriterion.lean#L524-L526); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.isScattered_iff_countable_spectrum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/846924398b2452b11d0236d641fa1370df594e3f/Papers/LiminaryCharacterization20261113/Helpers/ScatteredCriterion.lean#L530-L535).
:::

:::{prf:proof}

Suppose that every self-adjoint element of $A$ has countable spectrum, and that $B$ is a nonzero C*-subalgebra of $A$ such that $pBp\neq\mathbb{C}p$ for every nonzero projection $p\in B$. By {prf:ref}`lem-sct-projections` the set of nonzero projections of $B$ satisfies the hypothesis of {prf:ref}`lem-sct-splitting`. So $A$ contains a self-adjoint element with uncountable spectrum, a contradiction.

Conversely let $A$ be scattered, and suppose that $h=h^*\in A$ has uncountable spectrum. An uncountable compact subset of $\mathbb{R}$ contains a nonempty perfect subset and hence a homeomorphic copy $K$ of the Cantor set, and $K$ has a continuous map onto $[0,1]$. By the Tietze extension theorem there is a continuous $F\colon\mathbb{R}\to[0,1]$ with $F(K)=[0,1]$. Let $f(r)=|F(r)-F(0)|$ and $d=\max(F(0),1-F(0))\geq\frac12$. Then $f(0)=0$ and $f(\sigma(h))=[0,d]$. So $y=f(h)$ is an element of $A$ with $\sigma(y)=[0,d]$, and the functional calculus identifies the C*-subalgebra $B$ generated by $y$ with $C_0((0,d])$. A projection in $C_0((0,d])$ is a continuous function with values in $\{0,1\}$ on a connected space, and it tends to $0$ at $0$; so it is zero. The nonzero C*-algebra $B$ contains no nonzero projection, which contradicts the hypothesis.
:::

:::{prf:example}
:label: ex-sct-examples

A compact self-adjoint operator has countable spectrum, so the C*-algebra of compact operators on a Hilbert space is scattered, and so is its unitisation. Quotients of scattered C*-algebras are scattered: a self-adjoint element of a quotient $A/I$ is the image of a self-adjoint $h\in A$, and its spectrum is contained in $\sigma(h)\cup\{0\}$. If $X$ is a locally compact Hausdorff space and $C_0(X)$ is scattered, then no real function in $C_0(X)$ has a nondegenerate interval as its range. So $C([0,1])$ is not scattered, and neither is $C_0(X)$ for the Cantor set $X$, although this algebra has many projections.
:::

% formalisation-note
The three results are proved in Lean in the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/846924398b2452b11d0236d641fa1370df594e3f) (commit `8469243`, Lean 4.33.0 with Mathlib), in the file `ScatteredCriterion` of `Papers/LiminaryCharacterization20261113/Helpers`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The formal criterion is stated for C*-algebras whose underlying set belongs to the lowest universe, as the definition of scattered algebras there is, and it uses the real quasispectrum, which is the set $\sigma(h)\cup\{0\}$. The element with uncountable spectrum is constructed in Lean by a recursion on the projections, with the values of Mathlib's Cantor function of ratio $\frac14$ in place of $C(x)$. {prf:ref}`ex-sct-examples` is not formalised.
