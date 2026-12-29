---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-hom-homogeneous)=
# Homogeneous C*-algebras

Let $X$ be a locally compact Hausdorff space and $n\geq1$. Every irreducible representation of $C_0(X,M_n(\mathbb{C}))$ is, up to equivalence, the evaluation at a point of $X$, so all of them have dimension $n$. Is every C*-algebra whose irreducible representations all have dimension $n$ of this form?

Not globally. The sections of a bundle over $X$ with fibre $M_n(\mathbb{C})$ and structure group the automorphisms of $M_n(\mathbb{C})$ also form such an algebra, and the bundle need not be trivial. But locally the answer is yes. This is a theorem of Fell (Theorem 3.2 of {cite}`Fell1961`). The entry gives a proof that constructs the isomorphism from finitely many elements of the algebra and does not use separability. The theorem is used in [](#sec-lim-fell) and [](#sec-fmr-fell-constraints), where it turns information about the dimensions of representations into the existence of continuous matrix-valued functions.

Inner products are linear in the first variable. A C*-algebra is *$n$-homogeneous* if all its irreducible representations have dimension $n$ ({prf:ref}`def-lim-classes`). We write $\pi_t$ for a representation in the class $t\in\widehat A$ and $H_t$ for its space, and $\theta_{x,y}$ for the operator $z\mapsto\langle z,y\rangle x$. The ideal $I_U$ of an open set $U\subseteq\widehat A$ is that of {prf:ref}`def-lim-ideals-hereditary`.

This entry contains:

- [](#sec-hom-hausdorff): the spectrum is Hausdorff and the functions $t\mapsto\|\pi_t(a)\|$ are continuous ({prf:ref}`thm-hom-hausdorff`);

- [](#sec-hom-frames): local frames ({prf:ref}`lem-hom-frame`);

- [](#sec-hom-local-triviality): local triviality ({prf:ref}`thm-hom-local-triviality`) and its version for open sets of constant dimension ({prf:ref}`cor-hom-open-set`).

(sec-hom-hausdorff)=
## The spectrum of a homogeneous algebra

:::{prf:theorem}
:label: thm-hom-hausdorff

Let $n\geq1$ and let $A$ be an $n$-homogeneous C*-algebra. Then $\widehat A$ is a locally compact Hausdorff space. For every $a\in A$ the function $t\mapsto\|\pi_t(a)\|$ is continuous on $\widehat A$ and vanishes at infinity.

Formalised in part in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.t2Space_of_isHomogeneous`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/SpectrumNorms.lean#L79-L98); Formalised in part in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.continuous_norm_out`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/SpectrumNorms.lean#L102-L110); Formalised in part in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.isOpen_norm_out_gt`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/SpectrumNorms.lean#L45-L49); Formalised in part in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.isCompact_norm_out_ge`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/SpectrumNorms.lean#L53-L59).
:::

:::{prf:proof}

If a net in $\widehat A$ converged to two different points, {prf:ref}`thm-tre-dimensions` would give $n+n\leq n$. So limits of nets are unique and $\widehat A$ is Hausdorff. By {prf:ref}`thm-prm-finite-dimensional` and {prf:ref}`thm-prm-type-one` the kernel map $\widehat A\to\operatorname{Prim}(A)$ is a homeomorphism. So $\widehat A$ is locally compact by {prf:ref}`thm-prm-topology`, and by {prf:ref}`prop-prm-norm-functions` and {prf:ref}`thm-prm-ideals-open-sets`(c) the sets $\{t:\|\pi_t(a)\|>r\}$ are open for $r\geq0$ and the sets $\{t:\|\pi_t(a)\|\geq r\}$ are compact for $r>0$. Compact subsets of a Hausdorff space are closed.
:::

(sec-hom-frames)=
## Local frames

To write the operators $\pi_t(a)$ as matrices we need orthonormal bases of the spaces $H_t$ that vary continuously with $t$. The spaces are not subspaces of a common space, so continuity has to be expressed through elements of $A$.

:::{prf:lemma} Local frames
:label: lem-hom-frame

Let $A$ be an $n$-homogeneous C*-algebra, $n\geq1$, $t_0\in\widehat A$ and $U$ an open neighbourhood of $t_0$. There are an open set $V$ with $t_0\in V\subseteq U$, elements $y_1,\dots,y_n\in A$, and for every $t\in V$ a unit vector $\xi_t\in H_t$ and an orthonormal basis $b_{t,1},\dots,b_{t,n}$ of $H_t$, such that for all $t\in V$

$$
\pi_t(y_i)=N_i(t)\,\theta_{b_{t,i},\xi_t},\quad N_i(t)=\|\pi_t(y_i)\|>1\qquad(1\leq i\leq n).
$$

Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.exists_orthogonal_family`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/LocalFrames.lean#L188-L278); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.exists_unit_vector_of_orthogonal_family`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/LocalFrames.lean#L34-L87); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.exists_orthonormalBasis_of_orthogonal_family`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/LocalFrames.lean#L92-L142); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.LocalFrame`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/LocalFrames.lean#L291-L298); Formalised in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.exists_localFrame`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/LocalFrames.lean#L303-L333).
:::

:::{prf:proof}

Let $e_1,\dots,e_n$ be an orthonormal basis of $H_{t_0}$. By {prf:ref}`thm-prm-finite-dimensional`, $\pi_{t_0}(A)=B(H_{t_0})$. So there is $h=h^*\in A$ with $\pi_{t_0}(h)e_i=ie_i$ for $1\leq i\leq n$; replace a preimage by its real part. Let $f_i(r)=\max(0,\frac14-|r-i|)$, a continuous function on $\mathbb{R}$ with $f_i(0)=0$, and $p_i=f_i(h)\in A_+$. Since $f_if_j=0$ for $i\neq j$, $p_ip_j=0$, and $\pi_{t_0}(p_i)=\frac14\theta_{e_i,e_i}$. Choose $x_i\in A$ with $\pi_{t_0}(x_i)=32\,\theta_{e_i,e_1}$ and put $y_i=p_ix_ip_1$. Then $\pi_{t_0}(y_i)=2\,\theta_{e_i,e_1}$ has norm $2$. Let

$$
V=\{t\in U:\|\pi_t(y_i)\|>1\text{ for }1\leq i\leq n\},
$$

an open set that contains $t_0$ by {prf:ref}`prop-prm-norm-functions`.

Let $t\in V$. The operators $\pi_t(p_1),\dots,\pi_t(p_n)$ are positive, not zero, and have product zero in pairs. So their ranges are $n$ nonzero, mutually orthogonal subspaces of the $n$-dimensional space $H_t$. Each of them is one dimensional, and they span $H_t$. Let $\xi_t$ be a unit vector in the range of $\pi_t(p_1)$. The operator $\pi_t(y_i)=\pi_t(p_i)\pi_t(x_i)\pi_t(p_1)$ vanishes on the orthogonal complement of $\xi_t$, and its range is contained in that of $\pi_t(p_i)$. So $b_{t,i}=N_i(t)^{-1}\pi_t(y_i)\xi_t$ is a unit vector that spans the range of $\pi_t(p_i)$, and $\pi_t(y_i)=N_i(t)\theta_{b_{t,i},\xi_t}$.
:::

(sec-hom-local-triviality)=
## Local triviality

:::{prf:theorem} Fell, Theorem 3.2 of {cite}`Fell1961`
:label: thm-hom-local-triviality

Let $A$ be an $n$-homogeneous C*-algebra, $n\geq1$, $t_0\in\widehat A$ and $U$ an open neighbourhood of $t_0$. There is an open set $V$ with $t_0\in V\subseteq U$ such that $I_V$ is isomorphic to $C_0(V,M_n(\mathbb{C}))$. The isomorphism can be chosen so that for every $t\in V$ the evaluation at $t$ corresponds to a representation that is unitarily equivalent to the restriction of $\pi_t$.

Formalised in part in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.LocalFrame.continuous_matrix_apply`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/LocalFrames.lean#L434-L503); Formalised in part in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.LocalFrame.chart`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/HomogeneousLocalTriviality.lean#L131-L174); Formalised in part in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.LocalFrame.chart_apply`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/HomogeneousLocalTriviality.lean#L177-L179); Formalised in part in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.LocalFrame.chart_injective`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/HomogeneousLocalTriviality.lean#L182-L191); Formalised in part in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.LocalFrame.chart_surjective`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/HomogeneousLocalTriviality.lean#L226-L361); Formalised in part in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.Helpers.eq_top_of_separates`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/SpectrumNorms.lean#L115-L200); Formalised in part in the PaperFormalizer toolkit as [`Papers.LiminaryCharacterization20261113.fellHomogeneousLocalTriviality`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/LiminaryCharacterization20261113/Helpers/HomogeneousLocalTriviality.lean#L377-L391).
:::

:::{prf:proof}

Let $V$, $y_i$, $\xi_t$, $b_{t,i}$ and $N_i$ be as in {prf:ref}`lem-hom-frame`. For $a\in I_V$ and $t\in V$ let $\Phi(a)(t)$ be the matrix of $\pi_t(a)$ in the basis $b_{t,1},\dots,b_{t,n}$, with entries $\Phi(a)(t)_{ij}=\langle\pi_t(a)b_{t,j},b_{t,i}\rangle$. We show that $\Phi$ is an isomorphism of $I_V$ onto $C_0(V,M_n(\mathbb{C}))$. The norm functions $t\mapsto\|\pi_t(a)\|$, among them $N_i$, are continuous by {prf:ref}`thm-hom-hausdorff`.

*Continuity.* For $z\in A$ put $\omega_z(t)=\langle\pi_t(z)\xi_t,\xi_t\rangle$, $t\in V$. If $z$ is such that $\pi_t(z)$ is a multiple of $\theta_{\xi_t,\xi_t}$ for every $t\in V$, then $\omega_z$ is continuous on $V$: for $p=y_1^*y_1$ we have $\pi_t(p)=q(t)\theta_{\xi_t,\xi_t}$ with $q(t)=N_1(t)^2>0$, so the operator $\pi_t(z+i^kp)$ is $(\omega_z(t)+i^kq(t))\theta_{\xi_t,\xi_t}$, and

$$
4\,\omega_z(t)\,q(t)=\sum_{k=0}^3i^k|\omega_z(t)+i^kq(t)|^2=\sum_{k=0}^3i^k\|\pi_t(z+i^kp)\|^2 .
$$

For $a\in A$ and $z=y_i^*ay_j$ we have $\pi_t(z)=N_i(t)N_j(t)\langle\pi_t(a)b_{t,j},b_{t,i}\rangle\theta_{\xi_t,\xi_t}$, and $N_i$, $N_j$ are positive and continuous. So the entries $\Phi(a)(t)_{ij}=\omega_z(t)/(N_i(t)N_j(t))$ are continuous on $V$.

*Isometry.* The entries of $\Phi(a)(t)$ are bounded by $\|\pi_t(a)\|$. For $a\in I_V$ and $r>0$ the set $\{t\in\widehat A:\|\pi_t(a)\|\geq r\}$ is compact and contained in $V$. So $\Phi(a)\in C_0(V,M_n(\mathbb{C}))$. Clearly $\Phi$ is a $*$-homomorphism. As $\pi_t(a)=0$ for $t\notin V$, {prf:ref}`thm-prm-norm-attained` gives $\|\Phi(a)\|=\sup_{t\in\widehat A}\|\pi_t(a)\|=\|a\|$. So the range of $\Phi$ is closed.

*Surjectivity.* Let $E_{ij}$ be the matrix units, and let $Z_{ij}$ be the set of $\varphi\in C_0(V)$ such that $\varphi E_{ij}$ belongs to the range of $\Phi$. These are closed subspaces with $Z_{ij}Z_{jk}\subseteq Z_{ik}$ and $\overline{Z_{ij}}=Z_{ji}$; in particular $Z_{ii}$ is a closed $*$-subalgebra of $C_0(V)$, and $Z_{ii}Z_{ij}\subseteq Z_{ij}$. For $a\in I_V$ the element $y_iay_j^*$ belongs to $I_V$, and

$$
\pi_t(y_iay_j^*)=N_i(t)N_j(t)\,\theta_{b_{t,i},\xi_t}\pi_t(a)\theta_{\xi_t,b_{t,j}}=N_i(t)N_j(t)\,\omega_a(t)\,\theta_{b_{t,i},b_{t,j}} .
$$

So $N_iN_j\omega_a\in Z_{ij}$ for every $a\in I_V$.

Let $s\in V$, and let $V'\subseteq V$ be an open set that contains $s$. By {prf:ref}`thm-prm-ideals-open-sets`, $\pi_s$ does not vanish on $I_{V'}$. So $\pi_s(I_{V'})$ is a nonzero ideal of $\pi_s(A)=B(H_s)$, hence equal to $B(H_s)$, and there is $a\in I_{V'}$ with $\omega_a(s)=1$. Taking $V'=V$ we see that the functions in $Z_{ij}$ have no common zero. For $y\in V$ with $y\neq s$, the set $V'=V\setminus\{y\}$ is open because $\widehat A$ is Hausdorff, and then $\omega_a(y)=0$. So $Z_{ii}$ separates the points of $V$. By the Stone–Weierstrass theorem $Z_{ii}=C_0(V)$. Then $Z_{ij}$ is a closed ideal of $C_0(V)$ without common zeros, and $Z_{ij}=C_0(V)$. So the range of $\Phi$ contains $\varphi E_{ij}$ for all $\varphi\in C_0(V)$ and all $i,j$, and $\Phi$ is surjective.

By construction $\Phi(a)(t)$ is the matrix of $\pi_t(a)$ in an orthonormal basis of $H_t$, which proves the last claim.
:::

:::{prf:corollary} Open sets of constant dimension
:label: cor-hom-open-set

Let $A$ be a C*-algebra, $n\geq1$, and $W\subseteq\widehat A$ an open set such that $\dim\pi_t=n$ for every $t\in W$. Every point of $W$ has an open neighbourhood $V\subseteq W$ such that $I_V$ is isomorphic to $C_0(V,M_n(\mathbb{C}))$.

Formalised in part in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.exists_locallyTrivial_ideal`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/PedersenFellMooreRanks/Helpers/HomogeneousLocalForm.lean#L82-L181); Formalised in part in the PaperFormalizer toolkit as [`Papers.PedersenFellMooreRanks.fellHomogeneousLocalFormStatement`](https://github.com/eulogica/PaperFormalizerToolkit/blob/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf/Papers/PedersenFellMooreRanks/Helpers/CitedHomogeneous.lean#L397-L417).
:::

:::{prf:proof}

The ideal $I_W$ is a hereditary C*-subalgebra of $A$. For $t\in W$ the subspace of $H_t$ spanned by $\pi_t(I_W)H_t$ is invariant under $\pi_t(A)$ and not zero, so it is dense; hence the irreducible representation of $I_W$ attached to $\pi_t$ by {prf:ref}`thm-her-dual` is the restriction of $\pi_t$ and has dimension $n$. By that theorem these are all the irreducible representations of $I_W$, and restriction is a homeomorphism of $W$ onto the spectrum of $I_W$. So $I_W$ is $n$-homogeneous. Apply {prf:ref}`thm-hom-local-triviality` to it. For an open set $V\subseteq W$ the ideal of $I_W$ belonging to $V$ is $I_V$, since every element of $I_V$ belongs to $I_W$.
:::

% formalisation-note
The results are formalised in the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/bb588eeb0e0e33dbae9a941716b0f7b05ad21adf) (commit `bb588ee`, Lean 4.33.0 with Mathlib), in the files `SpectrumNorms`, `LocalFrames` and `HomogeneousLocalTriviality` of `Papers/LiminaryCharacterization20261113/Helpers` and in the file `Helpers/HomogeneousLocalForm` of `Papers/PedersenFellMooreRanks`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In Lean the algebras of {prf:ref}`thm-hom-hausdorff` and {prf:ref}`thm-hom-local-triviality` and of {prf:ref}`cor-hom-open-set` are separable. The only step that uses this is that the spectrum is Hausdorff, where the formal proof works with sequences. The last sentence of {prf:ref}`thm-hom-local-triviality` is contained in the formal construction of the isomorphism (`chart_apply`) and not in the statement of the theorem.
