---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-bgc-c-star-algebras-operators)=
# C*-algebras and operators on Hilbert space

A C*-algebra is a complex Banach algebra with an involution $a\mapsto a^*$ satisfying $\|a^*a\|=\|a\|^2$ for every element $a$; the bounded operators on a Hilbert space, with the adjoint as involution, form the basic example.
Conversely, every C*-algebra is isometrically $*$-isomorphic to a norm-closed self-adjoint algebra of operators on a Hilbert space (Theorem I.9.12 of {cite}`Davidson1996`), so that the theory of C*-algebras and the theory of operators on Hilbert space are two views of one subject. For example, the algebra $M_n(\mathbb{C})$ of complex $n\times n$ matrices, with the conjugate transpose as involution and the operator norm of $\mathbb{C}^n$, is a unital C*-algebra in which the norm of a self-adjoint matrix is the largest absolute value of its eigenvalues ({prf:ref}`thm-bgc-spectral-radius-norm`); the compact operators on the space $\ell^2$ of square-summable sequences form a C*-algebra without unit ({prf:ref}`prop-bgc-bounded-operators-c-star`).

This entry collects the definitions and results on C*-algebras and on operators on Hilbert space that three formalised papers of the PaperFormalizer toolkit take from Mathlib and from Tau Ceti. Lupini's characterisation of liminary and preliminary C*-algebras {cite}`LupiniPreliminary2026` works with representations of separable C*-algebras by operators, with compact and rank-one operators, with hereditary subalgebras, closed ideals and their quotients, and with approximate units and the functional calculus. The preprint of LogicArtificialis with Alessandro Codenotti and Francesco Milizia on the Pedersen and Fell ranks of Moore groups {cite}`CodenottiLupiniMilizia2026` obtains the full C*-algebra of a locally compact group as the completion of its $L^1$ algebra for a C*-seminorm, uses the Gelfand–Naimark–Segal construction for tensor products of C*-algebras, and keeps the Hilbert spaces of its representations in one universe through a bound on the size of orthonormal bases. Lupini's solution of Dixmier's problem on spectra of C*-algebras {cite}`LupiniDixmierSpectra2026` uses irreducible representations of separable C*-algebras, unitary equivalence and square roots of positive operators. The paper pages of the three papers state the results that the toolkit proves on top of this material, such as the closure of the compact operators under the adjoint.

Inner products are linear in the first variable, as in the other entries of ModernMath; Mathlib's inner products are linear in the second variable, and the formal links say how each statement translates. Algebras need not have a unit; Mathlib has one class for C*-algebras in general and another for unital ones.

This entry contains:

- [](#sec-bgc-hilbert-spaces): inner products, orthogonal projections and orthonormal bases, with the bound on the size of an orthonormal basis that keeps a Hilbert space in a fixed universe ({prf:ref}`lem-bgc-small-closure` and {prf:ref}`prop-bgc-small-orthonormal-basis`);

- [](#sec-bgc-bounded-operators): bounded operators, the Riesz–Fréchet theorem and the adjoint, unitary, positive, rank-one and compact operators;

- [](#sec-bgc-c-star-algebras): C*-algebras and their examples, $*$-homomorphisms, which are contractive ({prf:ref}`thm-bgc-star-homomorphism-contractive`), C*-subalgebras and the unitisation;

- [](#sec-bgc-spectrum-functional-calculus): the spectrum, the equality of norm and spectral radius for normal elements, and the continuous functional calculus;

- [](#sec-bgc-positivity): positive elements, square roots, the order and the norm, positive operators, and approximate units;

- [](#sec-bgc-ideals-quotients): closed ideals and quotients;

- [](#sec-bgc-gns): positive functionals and the Gelfand–Naimark–Segal construction;

- [](#sec-bgc-c-star-completion): the completion of a $*$-algebra for a C*-seminorm ({prf:ref}`thm-bgc-c-star-completion`).

Most statements are formalised in Lean, in Mathlib or in Tau Ceti, and each formalised statement links to its declaration. The quotient of a C*-algebra by a closed ideal ({prf:ref}`thm-bgc-quotient-c-star-algebra`), which Mathlib does not contain at the commit used by the toolkit, is constructed in the toolkit itself.

(sec-bgc-hilbert-spaces)=
## Hilbert spaces

Hilbert spaces are the spaces on which the operators of this entry act. Besides the projection theorem and orthonormal bases, this section bounds the size of an orthonormal basis: the formalisations need this bound to place the Hilbert spaces of their representations in a fixed universe ({prf:ref}`rem-bgc-universes`).

:::{prf:definition} Inner products and Hilbert spaces
:label: def-bgc-hilbert-space

An *inner product* on a complex vector space $H$ is a map $\langle\cdot,\cdot\rangle\colon H\times H\to\mathbb{C}$ that is linear in the first variable and satisfies $\langle y,x\rangle=\overline{\langle x,y\rangle}$ and $\langle x,x\rangle>0$ for $x\neq0$; it is conjugate linear in the second variable. The formula $\|x\|=\langle x,x\rangle^{1/2}$ defines a norm, which satisfies the Cauchy–Schwarz inequality $|\langle x,y\rangle|\leq\|x\|\,\|y\|$, and a *Hilbert space* is an inner product space that is complete for this norm (Section 2.3 of {cite}`Davidson2025`), (Section 5.1 of {cite}`Brezis2011`). An *isometric isomorphism* of Hilbert spaces $H$ and $K$ is a linear bijection $U\colon H\to K$ with $\|Ux\|=\|x\|$ for all $x\in H$; by the polarisation identity it satisfies $\langle Ux,Uy\rangle=\langle x,y\rangle$ for all $x,y\in H$ (Section 2.3 of {cite}`Davidson2025`).

Defined in Mathlib as [`InnerProductSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Defs.lean#L107-L116); Defined in Mathlib as [`LinearIsometryEquiv`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Operator/LinearIsometry.lean#L416-L422); Defined in Mathlib as [`LinearIsometryEquiv.inner_map_map`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/LinearMap.lean#L120-L121).
:::

:::{prf:example}
:label: ex-bgc-hilbert-spaces

For a set $I$, the space $\ell^2(I)$ of families $(x_i)_{i\in I}$ of complex numbers with $\sum_i|x_i|^2<\infty$ is a Hilbert space for the inner product $\langle x,y\rangle=\sum_ix_i\overline{y_i}$; it is the space $L^2$ of the counting measure on $I$ (Example 2.1.5 of {cite}`Davidson2025`). For $I=\{1,\dots,n\}$ it is $\mathbb{C}^n$ with its standard inner product, and for $I=\mathbb{N}$ it is the space $\ell^2$. A closed subspace of a Hilbert space is a Hilbert space for the restricted inner product.

Formalised in part in Mathlib as [`lp`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Lp/lpSpace.lean#L371-L377); Formalised in part in Mathlib as [`lp.instInnerProductSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L117-L152); Formalised in part in Mathlib as [`lp.completeSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Lp/lpSpace.lean#L1361-L1370); Formalised in part in Mathlib as [`EuclideanSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/PiL2.lean#L113-L114); Formalised in part in Mathlib as [`Submodule.innerProductSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Subspace.lean#L36-L37).
:::

:::{prf:definition} Orthogonal complement
:label: def-bgc-orthogonality

Vectors $x$ and $y$ of a Hilbert space $H$ are *orthogonal* if $\langle x,y\rangle=0$. The *orthogonal complement* of a subset $S$ of $H$ is the closed subspace

$$
S^\perp=\{x\in H:\langle x,y\rangle=0\text{ for all }y\in S\}
$$

(Section 2.3 of {cite}`Davidson2025`).

Defined in Mathlib as [`Submodule.orthogonal`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Orthogonal.lean#L43-L50).
:::

:::{prf:theorem} Orthogonal projections
:label: thm-bgc-orthogonal-projection

Let $M$ be a closed subspace of a Hilbert space $H$.

- (a) Every $x\in H$ has a unique decomposition $x=y+z$ with $y\in M$ and $z\in M^\perp$, and $y$ is the point of $M$ nearest to $x$. The map $P_M\colon x\mapsto y$, the *orthogonal projection* onto $M$, is linear, satisfies $\|P_Mx\|\leq\|x\|$, $P_M^2=P_M$ and $\langle P_Mx,x'\rangle=\langle x,P_Mx'\rangle$ for $x,x'\in H$, and has range $M$ and kernel $M^\perp$.

- (b) For every linear subspace $N$ of $H$, $N^{\perp\perp}$ is the closure of $N$.

The nearest point, its characterisation by $x-y\perp M$ and the linearity of $P_M$ are in (Theorem 5.2, Proposition 5.3, Corollary 5.4 and Proposition 11.26 of {cite}`Brezis2011`).

Formalised in Mathlib as [`Submodule.starProjection`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L124-L125); Formalised in Mathlib as [`Submodule.starProjection_minimal`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L220-L223); Formalised in Mathlib as [`Submodule.isCompl_orthogonal`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L89-L93); Formalised in Mathlib as [`Submodule.range_starProjection`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L252-L256); Formalised in Mathlib as [`Submodule.ker_starProjection`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L285-L288); Formalised in Mathlib as [`Submodule.norm_starProjection_apply_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L361-L362); Formalised in Mathlib as [`Submodule.isIdempotentElem_starProjection`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L248-L251); Formalised in Mathlib as [`Submodule.starProjection_isSymmetric`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L608-L610); Formalised in Mathlib as [`Submodule.orthogonal_orthogonal_eq_closure`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Projection/Submodule.lean#L87-L92).
:::

:::{prf:proof}

In (a), $z=x-P_Mx$ lies in $M^\perp$ by the characterisation of the nearest point, and if $x=y'+z'$ is a second decomposition, then $y-y'=z'-z$ lies in $M\cap M^\perp=\{0\}$. Since $\|x\|^2=\|P_Mx\|^2+\|x-P_Mx\|^2$, $P_M$ is contractive; uniqueness of the decomposition gives the range, the kernel and $P_M^2=P_M$, and $\langle P_Mx,x'\rangle=\langle P_Mx,P_Mx'\rangle=\langle x,P_Mx'\rangle$ because $x-P_Mx$ and $x'-P_Mx'$ lie in $M^\perp$. For (b), $N^\perp$ equals the orthogonal complement of the closure of $N$ by continuity of the inner product, so we may assume that $N$ is closed. Then $N\subseteq N^{\perp\perp}$, and for $x\in N^{\perp\perp}$ the vector $x-P_Nx$ lies in $N^\perp\cap N^{\perp\perp}=\{0\}$, so $x\in N$.
:::

:::{prf:definition} Orthonormal bases
:label: def-bgc-orthonormal-basis

A family $(e_i)_{i\in I}$ in a Hilbert space $H$ is *orthonormal* if $\langle e_i,e_j\rangle$ is $1$ for $i=j$ and $0$ for $i\neq j$, and it is an *orthonormal basis* of $H$ if moreover its linear span is dense in $H$ (Definitions 2.3.1 and 2.3.4 of {cite}`Davidson2025`). For an orthonormal basis, every $x\in H$ is the sum of the unconditionally convergent series $\sum_i\langle x,e_i\rangle e_i$, and $x\mapsto(\langle x,e_i\rangle)_{i\in I}$ is an isometric isomorphism of $H$ onto $\ell^2(I)$ (Theorem 2.3.3 of {cite}`Davidson2025`).

Defined in Mathlib as [`Orthonormal`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Orthonormal.lean#L49-L50); Defined in Mathlib as [`HilbertBasis`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L378-L382); Defined in Mathlib as [`HilbertBasis.mk`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L540-L541); Defined in Mathlib as [`HilbertBasis.orthonormal`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L421-L427); Defined in Mathlib as [`HilbertBasis.dense_span`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L450-L460); Defined in Mathlib as [`HilbertBasis.hasSum_repr`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L446-L449).
:::

:::{prf:theorem}
:label: thm-bgc-orthonormal-basis-existence

Every orthonormal subset of a Hilbert space $H$ is contained in an orthonormal basis of $H$. In particular, $H$ has an orthonormal basis, which may be taken to be a subset $E$ of $H$ indexed by itself (Proposition 2.3.5 of {cite}`Davidson2025`).

Formalised in Mathlib as [`Orthonormal.exists_hilbertBasis_extension`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L582-L589); Formalised in Mathlib as [`exists_hilbertBasis`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L594-L596).
:::

:::{prf:proof}

By Zorn's lemma, a given orthonormal set is contained in a maximal one, $E$. If the closure $M$ of the span of $E$ were not $H$, a unit vector of $M^\perp$, which is non-zero by {prf:ref}`thm-bgc-orthogonal-projection`, could be added to $E$. So $E$ is an orthonormal basis.
:::

:::{prf:remark} Universes
:label: rem-bgc-universes

Set-theoretic size enters the formalisations because Lean stratifies its types into universes, and a construction that ranges over Hilbert spaces, such as the set of irreducible representations of a group up to unitary equivalence, has to fix the universe in which these spaces live. A universe of types behaves like a *Grothendieck universe*: a transitive set $U$ such that $\{x,y\}$, the power set of $x$ and $\bigcup_{i\in I}x_i$ belong to $U$ whenever $x$, $y$, $I$ and all $x_i$ do. We assume that $\omega\in U$. Then $U$ is closed under subsets, finite products and function sets; in particular $S^{\mathbb{N}}\in U$ and $\mathbb{C}$ is in bijection with an element of $U$. A set is *$U$-small* if it is in bijection with an element of $U$; subsets and images of $U$-small sets are $U$-small. If a $U$-small group $G$ acts on a Hilbert space $H$ by bounded operators, then the linear span of an orbit $Gx$ is $U$-small. {prf:ref}`lem-bgc-small-closure` and {prf:ref}`prop-bgc-small-orthonormal-basis` show that its closure, the closed invariant subspace generated by $x$, is $U$-small and has an orthonormal basis indexed by an element $I$ of $U$, so that it is isometrically isomorphic to $\ell^2(I)$ with $I\in U$.

Defined in Mathlib as [`Small`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Logic/Small/Defs.lean#L37-L39).
:::

:::{prf:lemma}
:label: lem-bgc-small-closure

Let $X$ be a Hausdorff topological space in which every point of the closure of a set is the limit of a sequence in that set (a *Fréchet–Urysohn* space; every metric space is one). Then every subset $S$ of $X$ satisfies $|\overline{S}|\leq|S|^{\aleph_0}$. In particular, if $S$ is $U$-small for a Grothendieck universe $U$ containing $\omega$, then so is $\overline{S}$.

Formalised in part in Tau Ceti as [`Set.small_closure`](https://github.com/TauCetiProject/TauCeti/blob/7550358f47732d3a41117cdb6dc90d7aae03dcad/TauCeti/Topology/Sequences/Small.lean#L33-L39).
:::

:::{prf:proof}

Every point of $\overline{S}$ is the limit of a sequence in $S$, and this limit is unique because $X$ is Hausdorff. So the map that sends a convergent sequence in $S$ to its limit is a surjection from a subset of $S^{\mathbb{N}}$ onto $\overline{S}$, which gives both assertions ({prf:ref}`rem-bgc-universes`).
:::

:::{prf:proposition}
:label: prop-bgc-small-orthonormal-basis

Let $U$ be a Grothendieck universe containing $\omega$, and let $H$ be a Hilbert space that is $U$-small. Then $H$ has an orthonormal basis indexed by an element of $U$.

Formalised in Tau Ceti as [`TauCeti.exists_hilbertBasis_of_small`](https://github.com/TauCetiProject/TauCeti/blob/7550358f47732d3a41117cdb6dc90d7aae03dcad/TauCeti/Analysis/InnerProductSpace/HilbertBasis/Small.lean#L30-L37).
:::

:::{prf:proof}

By {prf:ref}`thm-bgc-orthonormal-basis-existence`, $H$ has an orthonormal basis $E\subseteq H$. As a subset of a $U$-small set, $E$ is $U$-small, so there are $I\in U$ and a bijection $\beta\colon I\to E$, and $(\beta(i))_{i\in I}$ is an orthonormal basis of $H$.
:::

(sec-bgc-bounded-operators)=
## Bounded operators

Every bounded operator between Hilbert spaces has an adjoint, which the Riesz–Fréchet theorem provides. Rank-one operators, built from two vectors, are the simplest compact operators, and the compact operators on a Hilbert space form the C*-algebra $\mathcal{K}(H)$ of [](#sec-bgc-c-star-algebras).

:::{prf:definition} Operators
:label: def-bgc-bounded-operator

For normed spaces $X$ and $Y$, an *operator* $T\colon X\to Y$ is a bounded linear map, and $B(X,Y)$ is the space of operators from $X$ to $Y$ with the *operator norm* $\|T\|=\sup\{\|Tx\|:\|x\|\leq1\}$; it is a Banach space when $Y$ is complete, and $\|ST\|\leq\|S\|\,\|T\|$ for composable operators. We write $B(X)=B(X,X)$ (Definition 2.2.2 and Proposition 2.2.3 of {cite}`Davidson2025`). An operator has *finite rank* if its range is finite-dimensional.

Defined in Mathlib as [`ContinuousLinearMap`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Basic.lean#L61-L73); Defined in Mathlib as [`ContinuousLinearMap.opNorm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Operator/Basic.lean#L173-L174); Defined in Mathlib as [`ContinuousLinearMap.completeSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/Module/Spaces/ContinuousLinearMap.lean#L172-L175); Defined in Mathlib as [`ContinuousLinearMap.opNorm_comp_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Operator/Basic.lean#L395-L398).
:::

:::{prf:theorem} Riesz–Fréchet representation theorem, Theorem 2.3.6 of {cite}`Davidson2025`
:label: thm-bgc-riesz-frechet

Let $H$ be a Hilbert space. For every continuous linear functional $f$ on $H$ there is a unique $y\in H$ such that $f(x)=\langle x,y\rangle$ for all $x\in H$, and $\|f\|=\|y\|$. See also (Theorem 5.5 and Proposition 11.27 of {cite}`Brezis2011`).

Formalised in Mathlib as [`InnerProductSpace.toDual`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Dual.lean#L135-L169).
:::

:::{prf:theorem} Adjoint
:label: thm-bgc-adjoint

Let $H$, $K$ and $L$ be Hilbert spaces. For every $T\in B(H,K)$ there is a unique $T^*\in B(K,H)$, the *adjoint* of $T$, such that

$$
\langle Tx,y\rangle=\langle x,T^*y\rangle\qquad(x\in H,\ y\in K).
$$

The map $T\mapsto T^*$ is conjugate linear and isometric, $T^{**}=T$, $(ST)^*=T^*S^*$ for $S\in B(K,L)$, and $\|T^*T\|=\|T\|^2$.

Formalised in Mathlib as [`ContinuousLinearMap.adjoint`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L114-L119); Formalised in Mathlib as [`ContinuousLinearMap.adjoint_inner_left`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L123-L124); Formalised in Mathlib as [`ContinuousLinearMap.adjoint_inner_right`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L127-L128); Formalised in Mathlib as [`ContinuousLinearMap.adjoint_adjoint`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L132-L133); Formalised in Mathlib as [`ContinuousLinearMap.adjoint_comp`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L138-L141); Formalised in Mathlib as [`ContinuousLinearMap.norm_adjoint_comp_self`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L283-L300).
:::

:::{prf:proof}

For fixed $y\in K$, the functional $x\mapsto\langle Tx,y\rangle$ is continuous and linear, of norm at most $\|T\|\,\|y\|$, so {prf:ref}`thm-bgc-riesz-frechet` gives a unique vector $T^*y$ with $\langle Tx,y\rangle=\langle x,T^*y\rangle$ for all $x$, and $\|T^*y\|\leq\|T\|\,\|y\|$. Uniqueness makes $T^*$ linear, and the defining identity gives the conjugate linearity of $T\mapsto T^*$, $T^{**}=T$ and $(ST)^*=T^*S^*$. Hence $\|T^*\|\leq\|T\|=\|T^{**}\|\leq\|T^*\|$. Finally $\|Tx\|^2=\langle T^*Tx,x\rangle\leq\|T^*T\|\,\|x\|^2$, so that $\|T\|^2\leq\|T^*T\|\leq\|T^*\|\,\|T\|=\|T\|^2$.
:::

:::{prf:proposition}
:label: prop-bgc-range-kernel-adjoint

For every operator $T\in B(H,K)$ between Hilbert spaces, $(TH)^\perp=\ker T^*$, the closure of $TH$ is $(\ker T^*)^\perp$, and $\ker(T^*T)=\ker T$.

Formalised in Mathlib as [`ContinuousLinearMap.orthogonal_range`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L201-L203); Formalised in Mathlib as [`ContinuousLinearMap.ker_adjoint_comp_self`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L231-L234); Formalised in Mathlib as [`Submodule.orthogonal_orthogonal_eq_closure`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Projection/Submodule.lean#L87-L92).
:::

:::{prf:proof}

A vector $y\in K$ is orthogonal to $TH$ if and only if $\langle x,T^*y\rangle=0$ for all $x\in H$, that is, if and only if $T^*y=0$. Taking orthogonal complements and applying {prf:ref}`thm-bgc-orthogonal-projection`(b) gives the second assertion. If $T^*Tx=0$, then $\|Tx\|^2=\langle T^*Tx,x\rangle=0$.
:::

:::{prf:definition} Classes of operators
:label: def-bgc-operator-classes

An operator $T\in B(H)$ on a Hilbert space is *self-adjoint* if $T^*=T$, *normal* if $T^*T=TT^*$, *unitary* if $T^*T=TT^*=1$, a *projection* if $T=T^*=T^2$, and *positive* if $\langle Tx,x\rangle\geq0$ for every $x\in H$. By {prf:ref}`thm-bgc-orthogonal-projection`, the orthogonal projection onto a closed subspace is a projection.

Defined in Mathlib as [`IsSelfAdjoint`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Star/SelfAdjoint.lean#L50-L51); Defined in Mathlib as [`IsStarNormal`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Star/SelfAdjoint.lean#L55-L61); Defined in Mathlib as [`unitary`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Star/Unitary.lean#L35-L47); Defined in Mathlib as [`IsStarProjection`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Star/StarProjection.lean#L27-L32); Defined in Mathlib as [`ContinuousLinearMap.IsPositive`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Positive.lean#L266-L267); Defined in Mathlib as [`ContinuousLinearMap.isPositive_iff_complex`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Positive.lean#L450-L452); Defined in Mathlib as [`ContinuousLinearMap.star_eq_adjoint`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L274-L275).
:::

:::{prf:proposition} Unitary operators
:label: prop-bgc-unitary-operators

Let $H$ and $K$ be Hilbert spaces.

- (a) A linear bijection $U\colon H\to K$ is an isometric isomorphism if and only if it is bounded and $U^*=U^{-1}$. In particular, the unitary operators on $H$ are exactly the isometric isomorphisms of $H$ onto itself.

- (b) If $U\colon H\to K$ is an isometric isomorphism, then $T\mapsto UTU^*$ is a bijection of $B(H)$ onto $B(K)$ that preserves sums, scalar multiples, products, adjoints and norms.

Formalised in Mathlib as [`LinearIsometryEquiv.adjoint_eq_symm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L859-L866); Formalised in Mathlib as [`Unitary.linearIsometryEquiv`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L966-L985); Formalised in Mathlib as [`Unitary.norm_map`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L957-L958); Formalised in Mathlib as [`Unitary.inner_map_map`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L960-L962); Formalised in Mathlib as [`LinearIsometryEquiv.conjStarAlgEquiv`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L902-L904); Formalised in Mathlib as [`StarAlgEquiv.isometry`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/Spectrum.lean#L311-L312).
:::

:::{prf:proof}

If $U$ is an isometric isomorphism, then $\langle x,U^*Uy\rangle=\langle Ux,Uy\rangle=\langle x,y\rangle$ for all $x$ and $y$ ({prf:ref}`def-bgc-hilbert-space`), so $U^*U=1$, and $U^*=U^{-1}$ because $U$ is bijective. Conversely, if $U^*=U^{-1}$, then $\|Ux\|^2=\langle U^*Ux,x\rangle=\|x\|^2$. For (b), $T\mapsto UTU^*$ is linear, it is multiplicative because $U^*U=1$, it has the inverse $S\mapsto U^*SU$, it preserves adjoints by {prf:ref}`thm-bgc-adjoint`, and $\|UTU^*\|\leq\|T\|=\|U^*(UTU^*)U\|\leq\|UTU^*\|$.
:::

:::{prf:definition} Rank-one operators
:label: def-bgc-rank-one-operator

For vectors $x$ of a Hilbert space $K$ and $y$ of a Hilbert space $H$, the *rank-one operator* $\theta_{x,y}\in B(H,K)$ is

$$
\theta_{x,y}(z)=\langle z,y\rangle x\qquad(z\in H).
$$

Its range is contained in $\mathbb{C}x$, and $\|\theta_{x,y}\|\leq\|x\|\,\|y\|$ by the Cauchy–Schwarz inequality.

Defined in Mathlib as [`InnerProductSpace.rankOne`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/LinearMap.lean#L307-L308); Defined in Mathlib as [`InnerProductSpace.rankOne_apply`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/LinearMap.lean#L326-L326).
:::

:::{prf:proposition}
:label: prop-bgc-rank-one-calculus

Let $H$, $K$ and $L$ be Hilbert spaces, $x\in K$ and $y\in H$.

- (a) $\theta_{x,y}^*=\theta_{y,x}$.

- (b) $S\theta_{x,y}=\theta_{Sx,y}$ for $S\in B(K,L)$, and $\theta_{x,y}T=\theta_{x,T^*y}$ for $T\in B(L,H)$.

- (c) $\theta_{x,y}\theta_{u,v}=\langle u,y\rangle\theta_{x,v}$ for $u\in H$ and $v\in L$.

- (d) If $e_1,\dots,e_n$ is an orthonormal basis of a finite-dimensional subspace $M$ of $H$, then $P_M=\sum_{i=1}^n\theta_{e_i,e_i}$.

Formalised in Mathlib as [`InnerProductSpace.adjoint_rankOne`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L333-L335); Formalised in Mathlib as [`InnerProductSpace.comp_rankOne`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/LinearMap.lean#L328-L330); Formalised in Mathlib as [`InnerProductSpace.rankOne_comp`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L337-L343); Formalised in Mathlib as [`InnerProductSpace.rankOne_comp_rankOne`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/LinearMap.lean#L340-L342); Formalised in Mathlib as [`OrthonormalBasis.starProjection_eq_sum_rankOne`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/PiL2.lean#L574-L577).
:::

:::{prf:proof}

For (a), $\langle\theta_{x,y}z,w\rangle=\langle z,y\rangle\langle x,w\rangle=\langle z,\langle w,x\rangle y\rangle=\langle z,\theta_{y,x}w\rangle$. For (b), $S(\langle z,y\rangle x)=\langle z,y\rangle Sx$ and $\langle Tz,y\rangle x=\langle z,T^*y\rangle x$. For (c), $\theta_{x,y}(\langle z,v\rangle u)=\langle z,v\rangle\langle u,y\rangle x$. For (d), the vector $Qz=\sum_i\langle z,e_i\rangle e_i$ lies in $M$, and $z-Qz$ is orthogonal to every $e_j$, hence to $M$; so $Qz=P_Mz$ by {prf:ref}`thm-bgc-orthogonal-projection`.
:::

:::{prf:definition} Compact operators
:label: def-bgc-compact-operator

An operator $T\colon X\to Y$ between Banach spaces is *compact* if the image under $T$ of the closed unit ball of $X$ has compact closure in $Y$ (Definition 5.1.1 of {cite}`Davidson2025`). We write $\mathcal{K}(H)$ for the set of compact operators on a Hilbert space $H$.

Defined in Mathlib as [`IsCompactOperator`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Operator/Compact/Basic.lean#L71-L73); Defined in Mathlib as [`isCompactOperator_iff_isCompact_closure_image_closedBall`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Operator/Compact/Basic.lean#L196-L201); Defined in Mathlib as [`compactOperator`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Operator/Compact/Basic.lean#L261-L266).
:::

:::{prf:proposition}
:label: prop-bgc-compact-operators-ideal

Let $W$, $X$, $Y$ and $Z$ be Banach spaces. The compact operators form a norm-closed linear subspace of $B(X,Y)$ that contains the operators of finite rank (Theorem 5.1.2 and Example 5.1.3 of {cite}`Davidson2025`). If $T\in B(X,Y)$ is compact, $R\in B(W,X)$ and $S\in B(Y,Z)$, then $STR$ is compact.

Formalised in Mathlib as [`isClosed_setOfPred_isCompactOperator`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Operator/Compact/Basic.lean#L418-L455); Formalised in Mathlib as [`IsCompactOperator.add`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Operator/Compact/Basic.lean#L242-L247); Formalised in Mathlib as [`IsCompactOperator.smul`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Operator/Compact/Basic.lean#L214-L219); Formalised in Mathlib as [`IsCompactOperator.clm_comp`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Operator/Compact/Basic.lean#L290-L293); Formalised in Mathlib as [`IsCompactOperator.comp_clm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Operator/Compact/Basic.lean#L276-L281); Formalised in Mathlib as [`isCompactOperator_of_locallyCompactSpace_dom`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Operator/Compact/Basic.lean#L296-L298).
:::

:::{prf:proof}

Let $B_W$ and $B_X$ be the closed unit balls. Since $TR(B_W)\subseteq\|R\|\,T(B_X)$, the operator $TR$ is compact. If $T'$ is a compact operator with domain $W$, then the image under $S$ of the compact closure of $T'(B_W)$ is a compact set that contains $ST'(B_W)$, so $ST'$ is compact. Taking $T'=TR$ shows that $STR$ is compact.
:::

:::{prf:theorem} Riesz, Theorem 6.5 of {cite}`Brezis2011`
:label: thm-bgc-compact-identity

The closed unit ball of a normed space $X$ is compact, that is, the identity operator of $X$ is compact, if and only if $X$ is finite-dimensional. See also (Proposition 2.2.17 of {cite}`Davidson2025`).

Formalised in Mathlib as [`isCompactOperator_id_iff_finiteDimensional`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Operator/Compact/FiniteDimension.lean#L26-L29); Formalised in Mathlib as [`FiniteDimensional.of_isCompactOperator_id`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Operator/Compact/FiniteDimension.lean#L33-L39).
:::

(sec-bgc-c-star-algebras)=
## C*-algebras

C*-algebras need not have a unit: the compact operators on an infinite-dimensional Hilbert space ({prf:ref}`prop-bgc-bounded-operators-c-star`) and the algebra $C_0(X)$ of a non-compact locally compact space have none. Every C*-algebra sits in a unital one as an ideal of codimension one ({prf:ref}`prop-bgc-unitisation`), and many statements about general C*-algebras reduce in this way to unital ones.

:::{prf:definition} C*-algebra
:label: def-bgc-c-star-algebra

A *Banach algebra* is a complex algebra $A$, not necessarily unital, with a complete norm such that $\|ab\|\leq\|a\|\,\|b\|$ for all $a,b\in A$; a *Banach $*$-algebra* is a Banach algebra with a conjugate linear involution $a\mapsto a^*$ such that $(ab)^*=b^*a^*$ and $a^{**}=a$. A *C*-algebra* is a Banach $*$-algebra $A$ such that

$$
\|a^*a\|=\|a\|^2\qquad(a\in A)
$$

(Section I.1 of {cite}`Davidson1996`). Its involution is isometric. An element $a$ of $A$ is *self-adjoint* if $a^*=a$ and *normal* if $a^*a=aa^*$; if $A$ has a unit $1$, then $1^*=1$, and $u\in A$ is *unitary* if $u^*u=uu^*=1$ (Section I.1 of {cite}`Davidson1996`).

Defined in Mathlib as [`NonUnitalCStarAlgebra`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/Classes.lean#L30-L31); Defined in Mathlib as [`CStarAlgebra`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/Classes.lean#L38-L39); Defined in Mathlib as [`CStarRing`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/Basic.lean#L109-L113); Defined in Mathlib as [`NormedStarGroup`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/Basic.lean#L46-L47); Defined in Mathlib as [`IsSelfAdjoint`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Star/SelfAdjoint.lean#L50-L51); Defined in Mathlib as [`IsStarNormal`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Star/SelfAdjoint.lean#L55-L61); Defined in Mathlib as [`unitary`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Star/Unitary.lean#L35-L47).
:::

:::{prf:proposition}
:label: prop-bgc-bounded-operators-c-star

For a Hilbert space $H$, the algebra $B(H)$, with the operator norm and the adjoint as involution, is a unital C*-algebra, and $\mathcal{K}(H)$ is a norm-closed two-sided ideal of $B(H)$ closed under the adjoint, hence a C*-algebra (Examples I.1.1 and I.1.2 of {cite}`Davidson1996`). The C*-algebra $\mathcal{K}(H)$ has a unit if and only if $H$ is finite-dimensional, and then $\mathcal{K}(H)=B(H)$.

Formalised in part in Mathlib as [`ContinuousLinearMap.norm_adjoint_comp_self`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L283-L300); Formalised in part in Mathlib as [`ContinuousLinearMap.star_eq_adjoint`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L274-L275); Formalised in part in Mathlib as [`compactOperator`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Operator/Compact/Basic.lean#L261-L266); Formalised in part in Mathlib as [`isClosed_setOfPred_isCompactOperator`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Operator/Compact/Basic.lean#L418-L455); Formalised in part in Mathlib as [`isCompactOperator_id_iff_finiteDimensional`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Operator/Compact/FiniteDimension.lean#L26-L29).
:::

:::{prf:proof}

{prf:ref}`thm-bgc-adjoint` gives the properties of the involution and the C*-identity $\|T^*T\|=\|T\|^2$, and {prf:ref}`prop-bgc-compact-operators-ideal` shows that $\mathcal{K}(H)$ is a closed two-sided ideal; for its closure under the adjoint we refer to Davidson. If $E$ is a unit of $\mathcal{K}(H)$, then for $x\neq0$ the identity $E\theta_{x,x}x=\theta_{x,x}x$ reads $\|x\|^2Ex=\|x\|^2x$, so $E$ is the identity operator, which is then compact, and $H$ is finite-dimensional by {prf:ref}`thm-bgc-compact-identity`. Conversely, if $H$ is finite-dimensional, every operator on $H$ has finite rank, so $\mathcal{K}(H)=B(H)$ by {prf:ref}`prop-bgc-compact-operators-ideal`.
:::

:::{prf:example}
:label: ex-bgc-c-star-algebras

The following are C*-algebras.

- (a) For a locally compact Hausdorff space $X$ and a C*-algebra $A$, the algebra $C_0(X,A)$ of continuous functions $f\colon X\to A$ vanishing at infinity, with pointwise operations and the norm $\|f\|=\sup_{x\in X}\|f(x)\|$. For $A=\mathbb{C}$ this is the commutative C*-algebra $C_0(X)$ (Examples I.1.1 and I.1.2 of {cite}`Davidson1996`).

- (b) For a family $(A_i)_{i\in I}$ of C*-algebras, the algebra $\prod_{i\in I}A_i$ of bounded families $(a_i)_{i\in I}$, with coordinatewise operations and the norm $\|(a_i)\|=\sup_i\|a_i\|$, and its closed ideal $\bigoplus_{i\in I}A_i$ of the families with $\lim_i\|a_i\|=0$.

- (c) For a C*-algebra $A$ and $n\geq1$, the algebra $M_n(A)$ of $n\times n$ matrices over $A$, with the matrix operations, the involution $[a_{ij}]^*=[a_{ji}^*]$ and the norm of $[a_{ij}]$ as an operator by matrix multiplication on the Hilbert $A$-module $A^n$. For $A=\mathbb{C}$ this is $B(\mathbb{C}^n)$ with the operator norm.

Formalised in part in Mathlib as [`ZeroAtInftyContinuousMap`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/ContinuousMap/ZeroAtInfty.lean#L44-L53); Formalised in part in Mathlib as [`ZeroAtInftyContinuousMap.instCStarRing`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/ContinuousMap/ZeroAtInfty.lean#L561-L562); Formalised in part in Mathlib as [`lp.inftyCStarRing`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Lp/lpSpace.lean#L895-L900); Formalised in part in Mathlib as [`CStarMatrix`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/CStarMatrix.lean#L44-L44); Formalised in part in Mathlib as [`CStarMatrix.instNonUnitalCStarAlgebra`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/CStarMatrix.lean#L800-L803); Formalised in part in Mathlib as [`CStarMatrix.instCStarAlgebra`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/CStarMatrix.lean#L826-L826).
:::

:::{prf:definition} $*$-homomorphisms and representations
:label: def-bgc-star-homomorphism

A *$*$-homomorphism* $\varphi\colon A\to B$ between $*$-algebras is a linear map with $\varphi(ab)=\varphi(a)\varphi(b)$ and $\varphi(a^*)=\varphi(a)^*$ for all $a,b\in A$; if $A$ and $B$ are unital, it is *unital* if $\varphi(1)=1$, and a *$*$-isomorphism* is a bijective $*$-homomorphism. A *representation* of a C*-algebra $A$ on a Hilbert space $H$ is a $*$-homomorphism $\pi\colon A\to B(H)$, and representations $\pi_1$ on $H_1$ and $\pi_2$ on $H_2$ are *unitarily equivalent* if there is an isometric isomorphism $U\colon H_1\to H_2$ with $U\pi_1(a)U^*=\pi_2(a)$ for every $a\in A$ (Section I.9 of {cite}`Davidson1996`).

Defined in Mathlib as [`NonUnitalStarAlgHom`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Star/StarAlgHom.lean#L55-L63); Defined in Mathlib as [`StarAlgHom`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Star/StarAlgHom.lean#L286-L293); Defined in Mathlib as [`StarAlgEquiv`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Star/StarAlgHom.lean#L630-L637); Defined in Mathlib as [`LinearIsometryEquiv.conjStarAlgEquiv`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L902-L904).
:::

:::{prf:definition} C*-subalgebras
:label: def-bgc-star-subalgebra

A *$*$-subalgebra* of a $*$-algebra $A$ is a subalgebra $B$ with $b^*\in B$ for every $b\in B$, and a *C*-subalgebra* of a C*-algebra is a norm-closed $*$-subalgebra. For a subset $S$ of a C*-algebra $A$, the $*$-subalgebra generated by $S$ is the linear span of the finite products of elements of $S\cup S^*$, and its closure $C^*(S)$ is the *C*-subalgebra generated by $S$*; if $A$ is unital, $C^*(S\cup\{1\})$ is the unital C*-subalgebra generated by $S$ (Examples I.1.1 and I.1.2 of {cite}`Davidson1996`).

Defined in Mathlib as [`NonUnitalStarSubalgebra`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Star/NonUnitalSubalgebra.lean#L101-L105); Defined in Mathlib as [`StarSubalgebra`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Star/Subalgebra.lean#L26-L29); Defined in Mathlib as [`NonUnitalStarAlgebra.adjoin`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Star/NonUnitalSubalgebra.lean#L663-L667); Defined in Mathlib as [`StarAlgebra.adjoin`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Star/Subalgebra.lean#L433-L437); Defined in Mathlib as [`NonUnitalStarSubalgebra.topologicalClosure`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/NonUnitalStarAlgebra.lean#L49-L52); Defined in Mathlib as [`StarSubalgebra.topologicalClosure`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/StarSubalgebra.lean#L64-L69).
:::

:::{prf:theorem} Theorem I.5.5 of {cite}`Davidson1996`
:label: thm-bgc-star-homomorphism-contractive

Every $*$-homomorphism $\varphi\colon A\to B$ between C*-algebras satisfies $\|\varphi(a)\|\leq\|a\|$ for all $a\in A$, and it is isometric if it is injective. Its range is a C*-subalgebra of $B$.

Formalised in part in Mathlib as [`NonUnitalStarAlgHom.norm_apply_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/Spectrum.lean#L285-L286); Formalised in part in Mathlib as [`NonUnitalStarAlgHom.norm_map`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/Hom.lean#L55-L72); Formalised in part in Mathlib as [`NonUnitalStarAlgHom.isometry`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/Hom.lean#L78-L79).
:::

:::{prf:proposition}
:label: prop-bgc-closed-star-subalgebra

Let $A$ be a C*-algebra and $S\subseteq A$.

- (a) The closure of a $*$-subalgebra of $A$ is a $*$-subalgebra; hence $C^*(S)$ is the smallest C*-subalgebra of $A$ that contains $S$.

- (b) Every C*-subalgebra of $A$, with the restricted operations and norm, is a C*-algebra.

- (c) Two $*$-homomorphisms from $C^*(S)$ to a C*-algebra that agree on $S$ are equal.

Formalised in part in Mathlib as [`NonUnitalStarSubalgebra.topologicalClosure`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/NonUnitalStarAlgebra.lean#L49-L52); Formalised in part in Mathlib as [`NonUnitalStarSubalgebra.isClosed_topologicalClosure`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/NonUnitalStarAlgebra.lean#L57-L58); Formalised in part in Mathlib as [`NonUnitalStarSubalgebra.topologicalClosure_minimal`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/NonUnitalStarAlgebra.lean#L60-L65); Formalised in part in Mathlib as [`StarSubalgebra.topologicalClosure_minimal`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/StarSubalgebra.lean#L92-L96); Formalised in part in Mathlib as [`NonUnitalStarSubalgebra.nonUnitalCStarAlgebra`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/Classes.lean#L63-L67); Formalised in part in Mathlib as [`StarSubalgebra.cstarAlgebra`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/Classes.lean#L50-L54); Formalised in part in Mathlib as [`StarAlgHom.ext_topologicalClosure`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/StarSubalgebra.lean#L146-L155); Formalised in part in Mathlib as [`StarAlgHom.ext_adjoin`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Star/Subalgebra.lean#L777-L787).
:::

:::{prf:proof}

(a) Addition, multiplication, scalar multiplication and the involution are continuous, so they map the closure of a $*$-subalgebra into itself. (b) A closed subspace of a Banach space is complete, and the C*-identity is inherited. (c) Two $*$-homomorphisms that agree on $S$ agree on the $*$-subalgebra generated by $S$, which is dense in $C^*(S)$; they are continuous by {prf:ref}`thm-bgc-star-homomorphism-contractive`, so they agree on $C^*(S)$.
:::

:::{prf:proposition} Unitisation
:label: prop-bgc-unitisation

Let $A$ be a C*-algebra. The vector space $\widetilde{A}=A\oplus\mathbb{C}$ with the product $(a,\lambda)(b,\mu)=(ab+\lambda b+\mu a,\lambda\mu)$, the involution $(a,\lambda)^*=(a^*,\overline{\lambda})$ and the norm

$$
\|(a,\lambda)\|=\max\bigl\{|\lambda|,\ \sup\{\|ab+\lambda b\|:b\in A,\ \|b\|\leq1\}\bigr\}
$$

is a unital C*-algebra with unit $(0,1)$, and $a\mapsto(a,0)$ embeds $A$ isometrically in $\widetilde{A}$ as a closed two-sided ideal of codimension one. If $A$ has no unit, the norm equals $\sup\{\|ab+\lambda b\|:\|b\|\leq1\}$, and $\widetilde{A}$ is the unitisation of (Proposition I.1.3 of {cite}`Davidson1996`) and (Proposition 1.1.3 of {cite}`Pedersen2018`). Every $*$-homomorphism $\varphi$ from $A$ to a unital $*$-algebra $B$ extends uniquely to a unital $*$-homomorphism $\widetilde{\varphi}\colon\widetilde{A}\to B$, namely $\widetilde{\varphi}(a,\lambda)=\varphi(a)+\lambda1$.

Formalised in Mathlib as [`Unitization`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Algebra/Unitization.lean#L69-L69); Formalised in Mathlib as [`Unitization.norm_def`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Algebra/Unitization.lean#L135-L136); Formalised in Mathlib as [`Unitization.instCStarRing`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/Unitization.lean#L132-L176); Formalised in Mathlib as [`Unitization.instCStarAlgebra`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/Unitization.lean#L182-L183); Formalised in Mathlib as [`Unitization.isometry_inr`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Algebra/Unitization.lean#L256-L259); Formalised in Mathlib as [`Unitization.norm_inr`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Algebra/Unitization.lean#L250-L251); Formalised in Mathlib as [`Unitization.starLift`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Algebra/Unitization.lean#L804-L811).
:::

:::{prf:proof}

The product and the involution make $\widetilde{A}$ a unital $*$-algebra in which $A$ is the kernel of the $*$-homomorphism $\chi(a,\lambda)=\lambda$. Suppose first that $A$ has no unit. By the cited propositions, $\widetilde{A}$ is a C*-algebra for the norm $\|(a,\lambda)\|'=\sup\{\|ab+\lambda b\|:\|b\|\leq1\}$, and $\chi$ is contractive for this norm by {prf:ref}`thm-bgc-star-homomorphism-contractive`, that is, $|\lambda|\leq\|(a,\lambda)\|'$; so the two norms agree. Suppose next that $A$ has a unit $e$, and $A\neq0$ (the case $A=0$ is trivial). Then $(a,\lambda)\mapsto(a+\lambda e,\lambda)$ is a $*$-isomorphism of $\widetilde{A}$ onto the C*-algebra $A\oplus\mathbb{C}$ of {prf:ref}`ex-bgc-c-star-algebras`(b), and it is isometric because $\sup\{\|ab+\lambda b\|:\|b\|\leq1\}=\|a+\lambda e\|$, as $\|e\|=1$. In both cases $\|(a,0)\|=\sup\{\|ab\|:\|b\|\leq1\}=\|a\|$, the supremum being attained at $b=a^*/\|a\|$ by the C*-identity. The formula for $\widetilde{\varphi}$ defines a unital $*$-homomorphism extending $\varphi$, and every such extension must be given by it.
:::

(sec-bgc-spectrum-functional-calculus)=
## Spectrum and continuous functional calculus

The C*-identity ties the norm to the spectrum: the norm of a normal element is its spectral radius. The continuous functional calculus, the main tool for computing with single elements, follows from this and from the commutative Gelfand–Naimark theorem.

:::{prf:definition} Spectrum
:label: def-bgc-spectrum

Let $A$ be a Banach algebra with unit $1$. The *spectrum* of $a\in A$ is

$$
\sigma(a)=\{\lambda\in\mathbb{C}:\lambda1-a\text{ is not invertible in }A\},
$$

and its *spectral radius* is $r(a)=\sup\{|\lambda|:\lambda\in\sigma(a)\}$ (Section I.2 of {cite}`Davidson1996`). For an element $a$ of a C*-algebra $A$ without unit, $\sigma(a)$ is the spectrum of $a$ in the unitisation $\widetilde{A}$ of {prf:ref}`prop-bgc-unitisation`; it contains $0$ (1.1.4 of {cite}`Pedersen2018`).

Defined in Mathlib as [`spectrum`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Algebra/Spectrum/Basic.lean#L72-L73); Defined in Mathlib as [`quasispectrum`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Algebra/Spectrum/Quasispectrum.lean#L252-L253); Defined in Mathlib as [`Unitization.quasispectrum_eq_spectrum_inr`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Algebra/Spectrum/Quasispectrum.lean#L350-L357); Defined in Mathlib as [`spectralRadius`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Algebra/Spectrum.lean#L55-L57).
:::

:::{prf:theorem} Theorem I.2.1 of {cite}`Davidson1996`
:label: thm-bgc-spectrum-compact

In a non-zero Banach algebra $A$ with unit $1$ of norm one, the spectrum of every element $a$ is a non-empty compact subset of $\{\lambda\in\mathbb{C}:|\lambda|\leq\|a\|\}$.

Formalised in Mathlib as [`spectrum.isCompact`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Algebra/Spectrum.lean#L151-L154); Formalised in Mathlib as [`spectrum.nonempty`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Algebra/GelfandFormula.lean#L146-L158); Formalised in Mathlib as [`spectrum.subset_closedBall_norm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Algebra/Spectrum.lean#L143-L146).
:::

:::{prf:theorem} 1.1.4 of {cite}`Pedersen2018`
:label: thm-bgc-spectral-radius-norm

Every normal element $a$ of a C*-algebra satisfies $\|a\|=r(a)$. In particular $\|a\|^2=\|a^*a\|=r(a^*a)$ for every element $a$, so that the norm of a C*-algebra is determined by its $*$-algebra structure. See also (Corollary I.3.4 of {cite}`Davidson1996`).

Formalised in part in Mathlib as [`IsStarNormal.spectralRadius_eq_nnnorm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/Spectrum.lean#L135-L149); Formalised in part in Mathlib as [`IsSelfAdjoint.spectralRadius_eq_nnnorm`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/Spectrum.lean#L117-L126).
:::

:::{prf:theorem} Continuous functional calculus, Corollaries I.3.2 and I.3.3 of {cite}`Davidson1996`
:label: thm-bgc-functional-calculus

Let $a$ be a normal element of a unital C*-algebra $A$. There is an isometric $*$-isomorphism $f\mapsto f(a)$ of $C(\sigma(a))$ onto the unital C*-subalgebra $C^*(a,1)$ generated by $a$ ({prf:ref}`def-bgc-star-subalgebra`) that sends the identity function $z$ to $a$. It satisfies $\sigma(f(a))=f(\sigma(a))$, and $g(f(a))=(g\circ f)(a)$ for every continuous function $g$ on $f(\sigma(a))$. If $A$ has no unit, the same holds with $C(\sigma(a))$ replaced by the algebra $C_0(\sigma(a)\setminus\{0\})$ of continuous functions on $\sigma(a)$ that vanish at $0$, with $C^*(a,1)$ replaced by the C*-subalgebra $C^*(a)$ generated by $a$, and with the functions $g$ in the composition rule vanishing at $0$. See also (Proposition 1.1.8 of {cite}`Pedersen2018`).

Formalised in Mathlib as [`continuousFunctionalCalculus`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Basic.lean#L129-L132); Formalised in Mathlib as [`StarAlgebra.elemental`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/Algebra/StarSubalgebra.lean#L185-L186); Formalised in Mathlib as [`cfcHom`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Unital.lean#L239-L242); Formalised in Mathlib as [`cfcHom_map_spectrum`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Unital.lean#L254-L256); Formalised in Mathlib as [`cfcHom_comp`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Unital.lean#L269-L281); Formalised in Mathlib as [`isometry_cfcHom`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Isometric.lean#L45-L50); Formalised in Mathlib as [`IsStarNormal.instContinuousFunctionalCalculus`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Basic.lean#L151-L168); Formalised in Mathlib as [`IsStarNormal.instIsometricContinuousFunctionalCalculus`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Basic.lean#L177-L181); Formalised in part in Mathlib as [`cfcₙHom`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/NonUnital.lean#L138-L141); Formalised in part in Mathlib as [`cfcₙHom_map_quasispectrum`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/NonUnital.lean#L152-L154); Formalised in part in Mathlib as [`isometry_cfcₙHom`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Isometric.lean#L234-L239); Formalised in part in Mathlib as [`IsStarNormal.instNonUnitalContinuousFunctionalCalculus`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Basic.lean#L196-L200); Formalised in part in Mathlib as [`IsStarNormal.instNonUnitalIsometricContinuousFunctionalCalculus`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Basic.lean#L208-L217).
:::

(sec-bgc-positivity)=
## Positivity and approximate units

The positive elements of a C*-algebra form a convex cone that orders the self-adjoint elements. That every element $b^*b$ is positive is the deepest of the elementary facts; together with square roots it identifies the positive elements with the elements $b^*b$, which is the form in which the formalised papers use positivity. Approximate units, increasing nets of positive contractions, replace a unit in algebras without one.

:::{prf:definition} Positive elements
:label: def-bgc-positive-element

An element $a$ of a C*-algebra $A$ is *positive*, written $a\geq0$, if $a$ is self-adjoint and $\sigma(a)\subseteq[0,\infty)$; we write $A_+$ for the set of positive elements, and $a\leq b$ for self-adjoint $a,b\in A$ with $b-a\geq0$ (Sections I.1 and I.4 of {cite}`Davidson1996`).

Defined in Mathlib as [`CStarAlgebra.spectralOrder`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Basic.lean#L382-L399); Defined in Mathlib as [`CStarAlgebra.spectralOrderedRing`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Basic.lean#L403-L429); Defined in Mathlib as [`StarOrderedRing`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Order/Star/Basic.lean#L79-L82); Defined in Mathlib as [`CStarAlgebra.nonneg_TFAE`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Rpow/Basic.lean#L353-L373).
:::

:::{prf:corollary} Square roots, Corollary I.4.1 of {cite}`Davidson1996`
:label: cor-bgc-square-root

Every positive element $a$ of a C*-algebra $A$ has a unique positive square root, a positive element $a^{1/2}$ with $(a^{1/2})^2=a$; it lies in $C^*(a)$.

Formalised in Mathlib as [`CFC.sqrt`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Rpow/Basic.lean#L236-L238); Formalised in Mathlib as [`CFC.sqrt_nonneg`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Rpow/Basic.lean#L239-L241); Formalised in Mathlib as [`CFC.sqrt_mul_sqrt_self`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Rpow/Basic.lean#L265-L268); Formalised in Mathlib as [`CFC.sqrt_unique`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Rpow/Basic.lean#L283-L285).
:::

:::{prf:proof}

Let $f(t)=t^{1/2}$ on $\sigma(a)\subseteq[0,\infty)$. Since $f$ is real and $f(0)=0$, the element $b=f(a)$ is self-adjoint and lies in $C^*(a)$, and {prf:ref}`thm-bgc-functional-calculus` gives $\sigma(b)=f(\sigma(a))\subseteq[0,\infty)$ and $b^2=a$. If $c$ is another positive square root of $a$, then $a=g(c)$ for the function $g(t)=t^2$ on $\sigma(c)\subseteq[0,\infty)$, and the composition rule of {prf:ref}`thm-bgc-functional-calculus`, applied to $c$, gives $b=f(g(c))=(f\circ g)(c)=c$, since $f\circ g$ is the identity function on $\sigma(c)$.
:::

:::{prf:theorem} Theorem I.4.5 of {cite}`Davidson1996`
:label: thm-bgc-positive-elements

Let $A$ be a C*-algebra.

- (a) An element $a$ of $A$ is positive if and only if $a=b^*b$ for some $b\in A$. In particular $x^*x\geq0$ for every $x\in A$, and $|x|=(x^*x)^{1/2}$ is the *absolute value* of $x$.

- (b) $A_+$ is a convex cone with $A_+\cap(-A_+)=\{0\}$, so $\leq$ is a partial order on the self-adjoint elements.

- (c) If $a\leq b$ are self-adjoint and $x\in A$, then $x^*ax\leq x^*bx$.

The equivalence in (a), the cone in (b) and the inequality in (c) are (Theorem I.4.5, Corollary I.4.4 and Corollary I.4.6 of {cite}`Davidson1996`).

Formalised in Mathlib as [`CStarAlgebra.nonneg_iff_eq_star_mul_self`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Rpow/Basic.lean#L381-L382); Formalised in Mathlib as [`CStarAlgebra.nonneg_TFAE`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Rpow/Basic.lean#L353-L373); Formalised in Mathlib as [`CFC.abs`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Abs.lean#L46-L48); Formalised in Mathlib as [`star_left_conjugate_le_conjugate`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Order/Star/Basic.lean#L257-L262); Formalised in Mathlib as [`CStarAlgebra.spectralOrder`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Basic.lean#L382-L399).
:::

:::{prf:proof}

In (a), if $a\geq0$, then $a=(a^{1/2})^*a^{1/2}$ by {prf:ref}`cor-bgc-square-root`; the converse is the cited theorem. In (b), if $a$ and $-a$ are positive, then $\sigma(a)\subseteq[0,\infty)\cap(-\infty,0]=\{0\}$, so $\|a\|=r(a)=0$ by {prf:ref}`thm-bgc-spectral-radius-norm`; reflexivity and transitivity of $\leq$ follow from $0\in A_+$ and $A_++A_+\subseteq A_+$.
:::

:::{prf:proposition}
:label: prop-bgc-order-norm

Let $A$ be a C*-algebra.

- (a) If $A$ is unital, $a\in A$ is positive and $t\geq0$, then $\|a\|\leq t$ if and only if $a\leq t1$.

- (b) If $0\leq a\leq b$ in $A$, then $\|a\|\leq\|b\|$.

Formalised in Mathlib as [`CStarAlgebra.norm_le_iff_le_algebraMap`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Order.lean#L232-L238); Formalised in Mathlib as [`CStarAlgebra.norm_le_norm_of_nonneg_of_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Order.lean#L449-L458).
:::

:::{prf:proof}

(a) Under the functional calculus of $a$, the element $t1-a$ corresponds to the function $t-z$, so $\sigma(t1-a)=t-\sigma(a)$ by {prf:ref}`thm-bgc-functional-calculus`. Hence $a\leq t1$ if and only if $\sigma(a)\subseteq[0,t]$, that is, if and only if $r(a)\leq t$, and $r(a)=\|a\|$ by {prf:ref}`thm-bgc-spectral-radius-norm`. (b) If $A$ has no unit, then $A$ lies isometrically in $\widetilde{A}$ ({prf:ref}`prop-bgc-unitisation`), where its positive elements are defined, so we may assume that $A$ is unital. Then $b\leq\|b\|1$ by (a), so $a\leq\|b\|1$ by {prf:ref}`thm-bgc-positive-elements`(b), and $\|a\|\leq\|b\|$ by (a).
:::

:::{prf:proposition} Positive operators
:label: prop-bgc-positive-operators

An operator $T$ on a Hilbert space $H$ is positive in the C*-algebra $B(H)$ ({prf:ref}`def-bgc-positive-element`) if and only if $\langle Tx,x\rangle\geq0$ for every $x\in H$.

Formalised in Mathlib as [`ContinuousLinearMap.nonneg_iff_isPositive`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Positive.lean#L474-L475); Formalised in Mathlib as [`ContinuousLinearMap.instStarOrderedRing`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/StarOrder.lean#L78-L80); Formalised in Mathlib as [`ContinuousLinearMap.isPositive_iff_complex`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Positive.lean#L450-L452); Formalised in Mathlib as [`ContinuousLinearMap.IsPositive.spectrumRestricts`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/StarOrder.lean#L34-L54); Formalised in Mathlib as [`CStarAlgebra.nonneg_TFAE`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Rpow/Basic.lean#L353-L373).
:::

:::{prf:proof}

If $T\geq0$, then $T=S^*S$ for some $S\in B(H)$ by {prf:ref}`thm-bgc-positive-elements`, and $\langle Tx,x\rangle=\|Sx\|^2\geq0$. Conversely, suppose that $\langle Tx,x\rangle\geq0$ for all $x$. Then $\langle(T-T^*)x,x\rangle=\langle Tx,x\rangle-\overline{\langle Tx,x\rangle}=0$ for all $x$, and the polarisation identity gives $T=T^*$. Let $\lambda\in\mathbb{C}\setminus[0,\infty)$ and $d=\operatorname{dist}(\lambda,[0,\infty))>0$. For $x\neq0$ the number $s=\langle Tx,x\rangle/\|x\|^2$ is non-negative, so

$$
\|(T-\lambda1)x\|\,\|x\|\geq|\langle(T-\lambda1)x,x\rangle|=|s-\lambda|\,\|x\|^2\geq d\|x\|^2,
$$

and the same bound holds for $(T-\lambda1)^*=T-\overline{\lambda}1$. Thus $T-\lambda1$ is injective with closed range, and its range is dense because its orthogonal complement is $\ker(T-\overline{\lambda}1)=\{0\}$ ({prf:ref}`prop-bgc-range-kernel-adjoint`). So $T-\lambda1$ is a bijection whose inverse has norm at most $1/d$, and $\sigma(T)\subseteq[0,\infty)$.
:::

:::{prf:definition} Approximate unit
:label: def-bgc-approximate-unit

An *approximate unit* of a C*-algebra $A$ is an increasing net $(e_\lambda)_{\lambda\in\Lambda}$ of positive elements of norm at most $1$ such that $\lim_\lambda\|e_\lambda a-a\|=\lim_\lambda\|ae_\lambda-a\|=0$ for every $a\in A$ (Section I.4 of {cite}`Davidson1996`).

Defined in Mathlib as [`Filter.IsApproximateUnit`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/ApproximateUnit.lean#L29-L36); Defined in Mathlib as [`Filter.IsIncreasingApproximateUnit`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/ApproximateUnit.lean#L142-L144).
:::

:::{prf:theorem} Theorem I.4.8 of {cite}`Davidson1996`
:label: thm-bgc-approximate-unit-existence

Every C*-algebra $A$ has an approximate unit; one may take the net of all positive elements of norm less than $1$, ordered by the order of $A$. If $A$ is separable, there is an approximate unit that is an increasing sequence (Corollary I.4.9 of {cite}`Davidson1996`).

Formalised in part in Mathlib as [`CStarAlgebra.approximateUnit`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/ApproximateUnit.lean#L212-L213); Formalised in part in Mathlib as [`CStarAlgebra.increasingApproximateUnit`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/ApproximateUnit.lean#L319-L334).
:::

(sec-bgc-ideals-quotients)=
## Ideals and quotients

Closed ideals of C*-algebras are self-adjoint, and the quotient by a closed ideal is again a C*-algebra. Mathlib provides the quotient as a Banach space; the formalised papers add the C*-algebra structure themselves.

:::{prf:definition} Ideals
:label: def-bgc-ideal

A *two-sided ideal* of an algebra $A$ is a linear subspace $J$ with $aj\in J$ and $ja\in J$ for all $a\in A$ and $j\in J$. In a C*-algebra, an *ideal* is usually a norm-closed two-sided ideal (Section I.5 of {cite}`Davidson1996`). The kernel of a $*$-homomorphism between C*-algebras is a closed two-sided ideal, since the $*$-homomorphism is continuous ({prf:ref}`thm-bgc-star-homomorphism-contractive`).

Defined in Mathlib as [`TwoSidedIdeal`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/RingTheory/TwoSidedIdeal/Basic.lean#L38-L42); Defined in Mathlib as [`TwoSidedIdeal.ker`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/RingTheory/TwoSidedIdeal/Kernel.lean#L33-L41).
:::

:::{prf:proposition} Quotient spaces
:label: prop-bgc-quotient-banach-space

Let $M$ be a closed subspace of a Banach space $X$. Then $\|x+M\|=\inf\{\|x-m\|:m\in M\}$ is a norm on $X/M$ for which $X/M$ is a Banach space, and the quotient map $x\mapsto x+M$ is a bounded linear surjection with kernel $M$ (Definition 2.2.8, Propositions 2.2.9 and 2.2.10 of {cite}`Davidson2025`).

Formalised in Mathlib as [`Submodule.Quotient.normedAddCommGroup`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Group/Quotient.lean#L430-L432); Formalised in Mathlib as [`Submodule.Quotient.completeSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Group/Quotient.lean#L434-L435); Formalised in Mathlib as [`Submodule.Quotient.normedSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Group/Quotient.lean#L463-L465); Formalised in Mathlib as [`Submodule.Quotient.norm_mk_le`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Normed/Group/Quotient.lean#L443-L444).
:::

:::{prf:theorem} Theorem I.5.4 of {cite}`Davidson1996`
:label: thm-bgc-quotient-c-star-algebra

Let $J$ be a closed two-sided ideal of a C*-algebra $A$. Then $J$ is self-adjoint (Lemma I.5.1 of {cite}`Davidson1996`), and the quotient Banach space $A/J$, with the product $(a+J)(b+J)=ab+J$ and the involution $(a+J)^*=a^*+J$, is a C*-algebra; the quotient map is a $*$-homomorphism with kernel $J$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.star_mem_closedTwoSidedIdeal`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/ClosedIdealStructure.lean#L43-L102); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.closedIdealQuotient_nonUnitalCStarAlgebra`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/ClosedIdealQuotient.lean#L175-L176); Formalised in the PaperFormalizer toolkit as [`Toolkit.Tricks.Analysis.Normed.closedIdealQuotientMap`](https://github.com/eulogica/PaperFormalizerToolkit/blob/909e9825a302c75a5a0ea5bf61f01043202c3649/Toolkit/Staging/PedersenFellMooreRanksALemPrimitiveDualFellSpace/ClosedIdealQuotient.lean#L180-L186).
:::

:::{prf:proof}

This is {prf:ref}`thm-prm-quotient`, where the ideal is not even assumed to be a linear subspace.
:::

(sec-bgc-gns)=
## Positive functionals and the GNS construction

A positive functional on a C*-algebra defines a semi-inner product on the algebra, and completing gives a representation by left multiplication. This is the Gelfand–Naimark–Segal (GNS) construction, which represents every C*-algebra on a Hilbert space.

:::{prf:definition} Positive functionals and states
:label: def-bgc-positive-functional

A linear functional $f$ on a C*-algebra $A$ is *positive* if $f(a)\geq0$ for every $a\geq0$, and a *state* if moreover $\|f\|=1$ (Section I.9 of {cite}`Davidson1996`).

Defined in Mathlib as [`PositiveLinearMap`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Order/Module/PositiveLinearMap.lean#L31-L33).
:::

:::{prf:theorem} Gelfand–Naimark–Segal construction, Theorem I.9.6 of {cite}`Davidson1996`
:label: thm-bgc-gns

Let $f$ be a positive linear functional on a C*-algebra $A$. There are a representation $\pi_f$ of $A$ on a Hilbert space $H_f$ and a cyclic vector $x_f\in H_f$, that is, a vector with $\pi_f(A)x_f$ dense in $H_f$, such that $\|x_f\|^2=\|f\|$ and $f(a)=\langle\pi_f(a)x_f,x_f\rangle$ for all $a\in A$. Here $H_f$ is the Hausdorff completion of $A$ for the positive semidefinite form $\langle a,b\rangle_f=f(b^*a)$, and $\pi_f(a)$ is the continuous extension of left multiplication by $a$; $\pi_f$ is unital if $A$ is unital.

Formalised in part in Mathlib as [`PositiveLinearMap.PreGNS`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/GelfandNaimarkSegal.lean#L53-L56); Formalised in part in Mathlib as [`PositiveLinearMap.GNS`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/GelfandNaimarkSegal.lean#L102-L102); Formalised in part in Mathlib as [`PositiveLinearMap.gnsNonUnitalStarAlgHom`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/GelfandNaimarkSegal.lean#L151-L171); Formalised in part in Mathlib as [`PositiveLinearMap.gnsStarAlgHom`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/CStarAlgebra/GelfandNaimarkSegal.lean#L198-L201).
:::

(sec-bgc-c-star-completion)=
## The C*-completion of a $*$-algebra

A $*$-algebra with a seminorm that satisfies the C*-identity becomes a C*-algebra after the null vectors are divided out and the quotient is completed. The full C*-algebra of a locally compact group arises in this way from its $L^1$ algebra and the supremum of the seminorms defined by its unitary representations (II.10.2.3 of {cite}`Blackadar2006`); Tau Ceti proves the passage of the C*-identity to the completion.

:::{prf:definition} C*-seminorm
:label: def-bgc-c-star-seminorm

A *C*-seminorm* on a complex $*$-algebra $B$ is a seminorm $p$ on $B$ such that

$$
p(xy)\leq p(x)p(y),\qquad p(x^*)=p(x),\qquad p(x^*x)=p(x)^2\qquad(x,y\in B).
$$
:::

:::{prf:theorem} C*-completion
:label: thm-bgc-c-star-completion

Let $p$ be a C*-seminorm on a complex $*$-algebra $B$, and let $N=\{x\in B:p(x)=0\}$. Then $N$ is a self-adjoint two-sided ideal of $B$, the quotient $B/N$ is a normed $*$-algebra for the norm $\|x+N\|=p(x)$, and its completion, with the continuous extensions of the operations, is a C*-algebra that contains $B/N$ as a dense $*$-subalgebra.

Formalised in part in Tau Ceti as [`UniformSpace.Completion.cstarRing`](https://github.com/TauCetiProject/TauCeti/blob/7550358f47732d3a41117cdb6dc90d7aae03dcad/TauCeti/Analysis/CStarAlgebra/Completion.lean#L51-L57); Formalised in part in Tau Ceti as [`UniformSpace.Completion.instNormedStarGroup`](https://github.com/TauCetiProject/TauCeti/blob/7550358f47732d3a41117cdb6dc90d7aae03dcad/TauCeti/Analysis/CStarAlgebra/Completion.lean#L40-L45); Formalised in part in Tau Ceti as [`UniformSpace.Completion.instNonUnitalNormedRing`](https://github.com/TauCetiProject/TauCeti/blob/7550358f47732d3a41117cdb6dc90d7aae03dcad/TauCeti/Analysis/Normed/Ring/Completion.lean#L70-L77); Formalised in part in Tau Ceti as [`UniformSpace.Completion.instStarRing`](https://github.com/TauCetiProject/TauCeti/blob/7550358f47732d3a41117cdb6dc90d7aae03dcad/TauCeti/Topology/Algebra/UniformRing.lean#L361-L365); Formalised in part in Mathlib as [`UniformSpace.Completion`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/UniformSpace/Completion.lean#L291-L291); Formalised in part in Mathlib as [`UniformSpace.Completion.completeSpace`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/UniformSpace/Completion.lean#L301-L302); Formalised in part in Mathlib as [`UniformSpace.Completion.denseRange_coe`](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/UniformSpace/Completion.lean#L325-L327).
:::

:::{prf:proof}

The set $N$ is a linear subspace; the inequality $p(xy)\leq p(x)p(y)$ shows that it is a two-sided ideal, and $p(x^*)=p(x)$ that it is self-adjoint. So $p$ induces a norm on the $*$-algebra $B/N$ with $\|xy\|\leq\|x\|\,\|y\|$, $\|x^*\|=\|x\|$ and $\|x^*x\|=\|x\|^2$. These inequalities make multiplication uniformly continuous on bounded sets and the involution isometric, so both extend continuously to the completion $C$ of $B/N$, and the algebraic identities, the submultiplicativity of the norm, the isometry of the involution and the C*-identity pass from the dense subalgebra $B/N$ to $C$ by continuity.
:::

% formalisation-note
The statements of this entry link to Mathlib at commit db584cd6d46c92f209a44c0f1c829460d327499d, the commit pinned by the PaperFormalizer toolkit (commit 909e9825a302c75a5a0ea5bf61f01043202c3649, Lean v4.33.0), and to Tau Ceti at commit 7550358f47732d3a41117cdb6dc90d7aae03dcad; both libraries are released under the Apache License 2.0. The toolkit vendors the Tau Ceti files used here, with their licence and copyright notices, in `Papers/PedersenFellMooreRanks/Helpers/External/TauCeti`: the files on small closures and small Hilbert bases ({prf:ref}`lem-bgc-small-closure` and {prf:ref}`prop-bgc-small-orthonormal-basis`) unchanged, and the four files on completions of $*$-rings ({prf:ref}`thm-bgc-c-star-completion`) with changes to import paths and documentation only; the links point to the upstream files at commit 7550358f47732d3a41117cdb6dc90d7aae03dcad, where the declarations have the same names. The quotient of a C*-algebra by a closed ideal ({prf:ref}`thm-bgc-quotient-c-star-algebra`) and C*-seminorms ({prf:ref}`def-bgc-c-star-seminorm`) are not in Mathlib at this commit; the link for the quotient is to its construction in the toolkit, and the C*-completions are in the helper files of the formalised papers, which the paper pages link. The remark on universes has no Lean statement (its notion of a small set corresponds to Lean's `Small`). Several statements are formalised only in part, as the link notes say: Mathlib states the equality of norm and spectral radius for unital algebras, describes approximate units by a filter rather than a net, does not contain the closure of the compact operators under the adjoint or the cyclic vector of the GNS construction, and provides several C*-algebra structures as unnamed instances. Mathlib and the Tau Ceti files used here declare no axioms of their own; their results rest only on Lean's standard axioms (propositional extensionality, the soundness of quotients and the axiom of choice).
