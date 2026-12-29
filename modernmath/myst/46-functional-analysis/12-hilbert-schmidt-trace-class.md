---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-hst-hilbert-schmidt-trace-class)=
# Hilbert–Schmidt and trace-class operators

A bounded operator $T$ on a Hilbert space with orthonormal basis $(e_i)$ is described by the vectors $Te_i$. The operators for which $\sum_i\|Te_i\|^2$ is finite, the Hilbert–Schmidt operators, form a Hilbert space whose inner product extends that of matrices of finite size. Products of two Hilbert–Schmidt operators have a trace. They form the trace class, a Banach space whose dual is the space of all bounded operators. The trace class plays the part of $\ell^1$, the Hilbert–Schmidt class that of $\ell^2$, and $B(H)$ that of $\ell^\infty$.

Two features of the noncommutative situation need care. The first is that the sum $\sum_i\|Te_i\|^2$ and the trace must be shown to be independent of the basis. The second is the triangle inequality for the norm $\operatorname{Tr}|T|$ of the trace class, which is not evident, because $|S+T|$ is not bounded by $|S|+|T|$ in general. Here the norm is defined by duality, which makes the triangle inequality trivial, and the formula $\operatorname{Tr}|T|$ is proved afterwards. The facts are classical; see (Section 9.1 of {cite}`Palmer2001`). The last section proves the inequality of Powers and St{\o}rmer {cite}`PowersStormer1970`, a noncommutative form of the elementary inequality $|\sqrt s-\sqrt t|^2\leq|s-t|$ for $s,t\geq0$.

Inner products are linear in the first variable, $H$ is a separable complex Hilbert space, and $\theta_{x,y}$ is the operator $z\mapsto\langle z,y\rangle x$ of {prf:ref}`def-bgc-rank-one-operator`.

This entry contains:

- [](#sec-hst-eigenbasis): orthonormal bases of eigenvectors of compact self-adjoint operators ({prf:ref}`thm-hst-eigenbasis`);

- [](#sec-hst-hilbert-schmidt): Hilbert–Schmidt operators ({prf:ref}`thm-hst-hilbert-schmidt`);

- [](#sec-hst-trace-class): the trace, the trace norm and the trace class ({prf:ref}`thm-hst-trace-norm` and {prf:ref}`thm-hst-trace-class`);

- [](#sec-hst-duality): the dual of the trace class ({prf:ref}`thm-hst-duality`);

- [](#sec-hst-powers-stormer): the inequality of Powers and St{\o}rmer ({prf:ref}`thm-hst-powers-stormer`).

(sec-hst-eigenbasis)=
## Eigenvectors of compact self-adjoint operators

:::{prf:theorem} Spectral theorem for compact self-adjoint operators
:label: thm-hst-eigenbasis

Let $T$ be a compact self-adjoint operator on a Hilbert space $K$, separable or not. Then $K$ has an orthonormal basis $(e_i)$ of eigenvectors of $T$, and the eigenvalues $\lambda_i$ with $Te_i=\lambda_ie_i$ are real.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.exists_hilbertBasis_eigenvectors`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/CompactEigenbasis.lean#L26-L75).
:::

:::{prf:proof}

If $Tx=\lambda x$ and $\|x\|=1$, then $\lambda=\langle Tx,x\rangle$ is real because $T$ is self-adjoint. If also $Ty=\mu y$ with $\mu\neq\lambda$, then $\lambda\langle x,y\rangle=\langle Tx,y\rangle=\langle x,Ty\rangle=\mu\langle x,y\rangle$, so $\langle x,y\rangle=0$. Eigenspaces for different eigenvalues are therefore orthogonal, and the union of orthonormal bases of the eigenspaces is an orthonormal basis of the closed subspace $L$ that they span. We show that $L=K$.

The subspace $L^\perp$ is invariant under $T$, since $L$ is. Let $S$ be the restriction of $T$ to $L^\perp$, a compact self-adjoint operator without eigenvectors, and suppose that $L^\perp\neq0$. Then $S\neq0$. Choose unit vectors $x_n$ in $L^\perp$ with $\|Sx_n\|\to\|S\|$. We have

$$
\bigl\|S^2x_n-\|S\|^2x_n\bigr\|^2=\|S^2x_n\|^2-2\|S\|^2\|Sx_n\|^2+\|S\|^4\leq\|S\|^4-\|S\|^2\|Sx_n\|^2\longrightarrow0 .
$$

As $S^2$ is compact, a subsequence of $(S^2x_n)$ converges, and then so does the same subsequence of $(x_n)$. Its limit $x$ is a unit vector with $S^2x=\|S\|^2x$, that is, $(S-\|S\|)(S+\|S\|)x=0$. Either $(S+\|S\|)x$ is an eigenvector of $S$, or it is zero and $x$ is one, a contradiction.
:::

(sec-hst-hilbert-schmidt)=
## Hilbert–Schmidt operators

:::{prf:lemma} Square sums
:label: lem-hst-square-sum

Let $(e_i)$ and $(f_j)$ be orthonormal bases of $H$ and $T\in B(H)$. Then, in $[0,\infty]$,

$$
\sum_i\|Te_i\|^2=\sum_j\|T^*f_j\|^2=\sum_j\|Tf_j\|^2 .
$$

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.basisSum_adjoint`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/HilbertSchmidt.lean#L49-L56); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.basisSum_congr`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/HilbertSchmidt.lean#L59-L61).
:::

:::{prf:proof}

By Parseval's identity $\sum_i\|Te_i\|^2=\sum_i\sum_j|\langle Te_i,f_j\rangle|^2=\sum_j\sum_i|\langle T^*f_j,e_i\rangle|^2=\sum_j\|T^*f_j\|^2$. This is the first equality, for any two bases. Applied to $T^*$ and the basis $(f_j)$ in both places, it gives the second.
:::

:::{prf:definition} Hilbert–Schmidt operators
:label: def-hst-hilbert-schmidt

An operator $T\in B(H)$ is a *Hilbert–Schmidt operator* if $\|T\|_2=\bigl(\sum_i\|Te_i\|^2\bigr)^{1/2}$ is finite for an orthonormal basis $(e_i)$ of $H$. The number does not depend on the basis, by {prf:ref}`lem-hst-square-sum`. We write $\mathcal{S}_2(H)$ for the set of Hilbert–Schmidt operators.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.IsHilbertSchmidt`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/SchattenInterface.lean#L35-L37); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.basisSum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/HilbertSchmidt.lean#L31-L32).
:::

:::{prf:theorem} The Hilbert–Schmidt class, Theorem 9.1.32 of {cite}`Palmer2001`
:label: thm-hst-hilbert-schmidt

- (a) $\mathcal{S}_2(H)$ is a Hilbert space with the inner product $\langle S,T\rangle_2=\sum_i\langle Se_i,Te_i\rangle$, which does not depend on the basis $(e_i)$.

- (b) For $T\in\mathcal{S}_2(H)$ and $A\in B(H)$ the operators $T^*$, $AT$ and $TA$ are Hilbert–Schmidt operators, with $\|T\|\leq\|T\|_2=\|T^*\|_2$, $\|AT\|_2\leq\|A\|\,\|T\|_2$ and $\|TA\|_2\leq\|T\|_2\,\|A\|$. Moreover $\langle S^*,T^*\rangle_2=\langle T,S\rangle_2$ and $\langle AS,T\rangle_2=\langle S,A^*T\rangle_2$ for $S,T\in\mathcal{S}_2(H)$.

- (c) The operators of finite rank are dense in $\mathcal{S}_2(H)$, and every Hilbert–Schmidt operator is compact.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.hilbertSchmidtIdeal`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/HilbertSchmidt.lean#L270-L272); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.HilbertSchmidtIdeal.hasSum_inner`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L150-L153); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.HilbertSchmidtIdeal.inner_adjoint_adjoint`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L172-L189); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.HilbertSchmidtIdeal.inner_leftMultiply`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L192-L198); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.HilbertSchmidtIdeal.isCompactOperator`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/PowersStormer.lean#L32-L43).
:::

:::{prf:proof}

Fix an orthonormal basis $(e_i)_{i\in I}$ and consider the Hilbert space $\ell^2(I,H)$ of families $x=(x_i)$ in $H$ with $\|x\|^2=\sum_i\|x_i\|^2<\infty$. For such $x$ and $z\in H$ the series $T_xz=\sum_i\langle z,e_i\rangle x_i$ converges absolutely, and $\|T_xz\|\leq\|z\|\,\|x\|$ by the Cauchy–Schwarz inequality. So $T_x$ is a bounded operator with $\|T_x\|\leq\|x\|$ and $T_xe_i=x_i$. Since a bounded operator is determined by its values on the basis, $x\mapsto T_x$ is a linear bijection from $\ell^2(I,H)$ onto $\mathcal{S}_2(H)$ that carries the norm to $\|\cdot\|_2$ and the inner product to $\langle\cdot,\cdot\rangle_2$. This proves (a), the independence of the basis following from that of the norm by polarisation, and also $\|T\|\leq\|T\|_2$.

By {prf:ref}`lem-hst-square-sum`, $\|T^*\|_2=\|T\|_2$. The estimate for $AT$ is clear from the definition, and that for $TA=(A^*T^*)^*$ follows. The form $(S,T)\mapsto\langle T^*,S^*\rangle_2$ is linear in $S$ and conjugate-linear in $T$, and for $S=T$ it is $\|T\|_2^2$; so it is $\langle S,T\rangle_2$ by polarisation. The last formula in (b) holds term by term.

The families with finitely many nonzero entries are dense in $\ell^2(I,H)$, and they correspond to operators of finite rank. By $\|T\|\leq\|T\|_2$ a Hilbert–Schmidt operator is a limit in the operator norm of operators of finite rank, so it is compact by {prf:ref}`prop-bgc-compact-operators-ideal`.
:::

:::{prf:example}
:label: ex-hst-rank-one

The operator $\theta_{x,y}$ is a Hilbert–Schmidt operator with $\|\theta_{x,y}\|_2=\|x\|\,\|y\|$, because $\sum_i|\langle e_i,y\rangle|^2=\|y\|^2$. The operators $\theta_{e_i,e_j}$ form an orthonormal basis of $\mathcal{S}_2(H)$.
:::

(sec-hst-trace-class)=
## The trace class

:::{prf:lemma} Polar decomposition
:label: lem-hst-polar

For $T\in B(H)$ let $|T|=(T^*T)^{1/2}$. There is $U\in B(H)$ with $\|U\|\leq1$, $U|T|=T$ and $U^*T=|T|$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.exists_polar`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L72-L104).
:::

:::{prf:proof}

We have $\bigl\||T|x\bigr\|^2=\langle T^*Tx,x\rangle=\|Tx\|^2$ for every $x\in H$. So $|T|x\mapsto Tx$ is a well-defined isometry from the range of $|T|$ into $H$. Extend it to the closure $L$ of the range, and let $U$ be the composition of the extension with the orthogonal projection onto $L$. Then $\|U\|\leq1$ and $U|T|=T$. If $z=|T|x$, then $\|Uz\|=\|z\|$, and

$$
\|U^*Uz-z\|^2=\|U^*Uz\|^2-2\|Uz\|^2+\|z\|^2\leq0 .
$$

Hence $U^*Tx=U^*U|T|x=|T|x$.
:::

:::{prf:definition} Trace-class operators
:label: def-hst-trace-class

The *trace class* $\mathcal{S}_1(H)$ is the linear span of the products $ST$ with $S,T\in\mathcal{S}_2(H)$. The *trace* of $T\in\mathcal{S}_1(H)$ is $\operatorname{Tr}T=\sum_i\langle Te_i,e_i\rangle$, where $(e_i)$ is an orthonormal basis of $H$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.traceSubmodule`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L213-L215); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.diagSum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L306-L306).
:::

By {prf:ref}`thm-hst-hilbert-schmidt`(b), $\mathcal{S}_1(H)$ is a two-sided ideal of $B(H)$ and contains the adjoints of its elements.

:::{prf:lemma} Properties of the trace
:label: lem-hst-trace

- (a) The series for $\operatorname{Tr}T$ converges absolutely for $T\in\mathcal{S}_1(H)$, and its sum does not depend on the basis. For $S,T\in\mathcal{S}_2(H)$ one has $\operatorname{Tr}(ST)=\langle T,S^*\rangle_2$.

- (b) $\operatorname{Tr}(AT)=\operatorname{Tr}(TA)$ for $A\in B(H)$ and $T\in\mathcal{S}_1(H)$.

- (c) $|\operatorname{Tr}(AST)|\leq\|A\|\,\|S\|_2\,\|T\|_2$ for $A\in B(H)$ and $S,T\in\mathcal{S}_2(H)$.

- (d) $\operatorname{Tr}(\theta_{u,v}T)=\langle Tu,v\rangle$ for $T\in\mathcal{S}_1(H)$ and $u,v\in H$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.HilbertSchmidtIdeal.hasSum_diag`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L202-L206); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.diagSum_congr`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L335-L340); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.diagSum_cyclic`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L348-L368); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.norm_diagSum_mul_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L371-L382); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.traceFunctional_rankOne`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L456-L466).
:::

:::{prf:proof}

For $S,T\in\mathcal{S}_2(H)$ we have $\langle STe_i,e_i\rangle=\langle Te_i,S^*e_i\rangle$, which gives (a) for products by {prf:ref}`thm-hst-hilbert-schmidt`(a), and (a) for all of $\mathcal{S}_1(H)$ by linearity. It suffices to prove (b) for a product $ST$. By {prf:ref}`thm-hst-hilbert-schmidt`(b)

$$
\operatorname{Tr}(STA)=\langle TA,S^*\rangle_2=\langle S,A^*T^*\rangle_2=\langle AS,T^*\rangle_2=\langle T,(AS)^*\rangle_2=\operatorname{Tr}(AST).
$$

Part (c) follows from $\operatorname{Tr}(AST)=\langle T,(AS)^*\rangle_2$ and the Cauchy–Schwarz inequality. For (d), $\theta_{u,v}T=\theta_{u,T^*v}$, and $\operatorname{Tr}\theta_{u,w}=\sum_i\langle e_i,w\rangle\langle u,e_i\rangle=\langle u,w\rangle$ by Parseval's identity.
:::

:::{prf:definition} Trace norm
:label: def-hst-trace-norm

For $T\in\mathcal{S}_1(H)$ let $\|T\|_1=\sup\{|\operatorname{Tr}(AT)|:A\in B(H),\ \|A\|\leq1\}$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.TraceSpace`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L397-L400); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.traceFunctional`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L426-L441).
:::

This number is finite by {prf:ref}`lem-hst-trace`(c). It is a norm on $\mathcal{S}_1(H)$, since {prf:ref}`lem-hst-trace`(d), with $v=Tu$, gives $\|Tu\|^2\leq\|T\|_1\|\theta_{u,Tu}\|\leq\|T\|_1\|u\|\,\|Tu\|$, that is,

$$
\|T\|\leq\|T\|_1\qquad(T\in\mathcal{S}_1(H)).
$$

The next two lemmas compare the trace norm with finite sums of matrix coefficients. Such sums are continuous for the operator norm, and this is what the proof of completeness needs.

:::{prf:lemma} Finite sums
:label: lem-hst-finite-sums

Let $T\in\mathcal{S}_1(H)$, let $(e_i)$ be an orthonormal basis and $F$ a finite set of indices. Then $\bigl|\sum_{i\in F}\langle Te_i,Ve_i\rangle\bigr|\leq\|T\|_1$ for every $V\in B(H)$ with $\|V\|\leq1$, and $\sum_{i\in F}|\langle Te_i,e_i\rangle|\leq\|T\|_1$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.TraceSpace.norm_sum_inner_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L557-L582); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.TraceSpace.sum_norm_diag_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L586-L616).
:::

:::{prf:proof}

Let $P=\sum_{i\in F}\theta_{e_i,e_i}$, a projection, and $A=PV^*=\sum_{i\in F}\theta_{e_i,Ve_i}$. Then $\|A\|\leq1$, and $\operatorname{Tr}(AT)=\sum_{i\in F}\langle Te_i,Ve_i\rangle$ by {prf:ref}`lem-hst-trace`(d). For the second inequality let $V$ be the operator with $Ve_i=c_ie_i$ for $i\in F$ and $Ve_i=0$ otherwise, where $|c_i|\leq1$ and $\overline{c_i}\langle Te_i,e_i\rangle=|\langle Te_i,e_i\rangle|$.
:::

:::{prf:lemma} A criterion for the trace class
:label: lem-hst-criterion

Let $S\in B(H)$, let $(e_i)$ be an orthonormal basis and $C\geq0$. If $\bigl|\sum_{i\in F}\langle Se_i,Ve_i\rangle\bigr|\leq C$ for all $V\in B(H)$ with $\|V\|\leq1$ and all finite sets $F$ of indices, then $S\in\mathcal{S}_1(H)$ and $\|S\|_1\leq C$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.exists_traceSpace_of_sum_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L531-L553).
:::

:::{prf:proof}

Let $U$ be as in {prf:ref}`lem-hst-polar` for $S$, and let $r=|S|^{1/2}$. Then $\langle Se_i,Ue_i\rangle=\langle|S|e_i,e_i\rangle=\|re_i\|^2$. The hypothesis for $V=U$ says that the finite sums of the numbers $\|re_i\|^2$ are at most $C$. So $r$ is a Hilbert–Schmidt operator with $\|r\|_2^2\leq C$. Now $S=U|S|=(Ur)r$ belongs to $\mathcal{S}_1(H)$, and $|\operatorname{Tr}(AS)|=|\operatorname{Tr}(AUrr)|\leq\|AU\|\,\|r\|_2^2\leq C$ if $\|A\|\leq1$, by {prf:ref}`lem-hst-trace`(c).
:::

:::{prf:theorem} The trace norm
:label: thm-hst-trace-norm

- (a) If $T\in\mathcal{S}_1(H)$ is positive, then $T^{1/2}\in\mathcal{S}_2(H)$ and $\|T^{1/2}\|_2^2=\operatorname{Tr}T$.

- (b) If $T\in\mathcal{S}_1(H)$, then $|T|\in\mathcal{S}_1(H)$ and $\|T\|_1=\operatorname{Tr}|T|$.

- (c) Every $T\in\mathcal{S}_1(H)$ is a product $T=xy$ of two Hilbert–Schmidt operators with $\|x\|_2\|y\|_2\leq\|T\|_1$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.exists_sqrt`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L626-L635); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.TraceSpace.absOp_mem`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L619-L622); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.TraceSpace.norm_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L639-L658); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.TraceSpace.exists_factorisation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L708-L720).
:::

:::{prf:proof}

Part (a) holds because $\langle Te_i,e_i\rangle=\|T^{1/2}e_i\|^2$ and the series of these numbers converges. Let $U$ be as in {prf:ref}`lem-hst-polar`. Then $|T|=U^*T$ is in $\mathcal{S}_1(H)$, and $\operatorname{Tr}|T|=\operatorname{Tr}(U^*T)\leq\|T\|_1$. By (a), $r=|T|^{1/2}$ is a Hilbert–Schmidt operator with $\|r\|_2^2=\operatorname{Tr}|T|$, and $T=(Ur)r$. By {prf:ref}`lem-hst-trace`(c) $\|T\|_1\leq\|Ur\|_2\|r\|_2\leq\|r\|_2^2=\operatorname{Tr}|T|$. This proves (b), and (c) holds with $x=Ur$ and $y=r$.
:::

:::{prf:theorem} The trace class, Theorem 9.1.35 of {cite}`Palmer2001`
:label: thm-hst-trace-class

- (a) $\mathcal{S}_1(H)$ is a Banach space for the trace norm.

- (b) For $T\in\mathcal{S}_1(H)$ and $A\in B(H)$ one has $\|T^*\|_1=\|T\|_1$, $\|AT\|_1\leq\|A\|\,\|T\|_1$, $\|TA\|_1\leq\|T\|_1\,\|A\|$ and $|\operatorname{Tr}T|\leq\|T\|_1$. For $S,T\in\mathcal{S}_2(H)$ one has $\|ST\|_1\leq\|S\|_2\,\|T\|_2$.

- (c) The operators of finite rank are dense in $\mathcal{S}_1(H)$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.traceClassIdeal`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L815-L847); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.TraceSpace.norm_op_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L490-L497); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.TraceSpace.finiteRank_dense`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L751-L762); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.TraceClassIdeal.equivTraceSpace`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceClass.lean#L895-L902).
:::

:::{prf:proof}

Let $(T_n)$ be a Cauchy sequence for the trace norm. As $\|T\|\leq\|T\|_1$, it converges in the operator norm to some $S\in B(H)$. Fix $\varepsilon>0$ and $n$ with $\|T_m-T_n\|_1\leq\varepsilon$ for $m\geq n$. For $\|V\|\leq1$ and a finite set $F$ of indices, {prf:ref}`lem-hst-finite-sums` gives $\bigl|\sum_{i\in F}\langle(T_m-T_n)e_i,Ve_i\rangle\bigr|\leq\varepsilon$, and in the limit $m\to\infty$ the same bound for $S-T_n$. By {prf:ref}`lem-hst-criterion`, $S-T_n\in\mathcal{S}_1(H)$ and $\|S-T_n\|_1\leq\varepsilon$. So $S\in\mathcal{S}_1(H)$ and $T_n\to S$ for the trace norm.

In (b), $|\operatorname{Tr}(BT^*)|=|\operatorname{Tr}(TB^*)|=|\operatorname{Tr}(B^*T)|$ for $B\in B(H)$ gives the first formula, and the estimates for $AT$ and $TA$ follow from $\operatorname{Tr}(BTA)=\operatorname{Tr}(ABT)$. The remaining two are the case $A=1$ of the definition and {prf:ref}`lem-hst-trace`(c). For (c) write $T=xy$ with $x,y\in\mathcal{S}_2(H)$ and choose operators $x_n$ of finite rank with $\|x_n-x\|_2\to0$, by {prf:ref}`thm-hst-hilbert-schmidt`(c). The operators $x_ny$ have finite rank, and $\|x_ny-T\|_1\leq\|x_n-x\|_2\|y\|_2\to0$.
:::

(sec-hst-duality)=
## Trace duality

:::{prf:theorem} The dual of the trace class, Theorem 9.1.39 of {cite}`Palmer2001`
:label: thm-hst-duality

For $A\in B(H)$ let $\varphi_A(T)=\operatorname{Tr}(TA)$ for $T\in\mathcal{S}_1(H)$. The map $A\mapsto\varphi_A$ is an isometric isomorphism of $B(H)$ onto the dual space of $\mathcal{S}_1(H)$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.traceDualIsometry`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceDuality.lean#L147-L155); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.norm_tracePairing`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceDuality.lean#L131-L144); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.exists_tracePairing_eq`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/TraceDuality.lean#L159-L202).
:::

:::{prf:proof}

By {prf:ref}`lem-hst-trace`(b) and the definition of the trace norm $\|\varphi_A\|\leq\|A\|$. Let $u,v\in H$ and let $e$ be a unit vector. Then $\theta_{u,v}=\theta_{u,e}\theta_{e,v}$, so that $\|\theta_{u,v}\|_1\leq\|u\|\,\|v\|$ by {prf:ref}`thm-hst-trace-class`(b) and {prf:ref}`ex-hst-rank-one`. Since $\operatorname{Tr}(\theta_{u,v}A)$ is the diagonal sum of $\theta_{u,A^*v}$, it is $\langle Au,v\rangle$. So $|\langle Au,v\rangle|\leq\|\varphi_A\|\,\|u\|\,\|v\|$, which gives $\|A\|\leq\|\varphi_A\|$.

Let $\varphi$ be a bounded linear functional on $\mathcal{S}_1(H)$. The form $(u,v)\mapsto\varphi(\theta_{u,v})$ is linear in $u$, conjugate-linear in $v$ and bounded, so there is $A\in B(H)$ with $\varphi(\theta_{u,v})=\langle Au,v\rangle$ by the Riesz–Fréchet theorem. Hence $\varphi=\varphi_A$ on the operators of rank one, on their linear combinations, which are the operators of finite rank, and on all of $\mathcal{S}_1(H)$ by density.
:::

(sec-hst-powers-stormer)=
## The inequality of Powers and St{\o}rmer

:::{prf:theorem} Powers–St{\o}rmer, Lemma 4.1 of {cite}`PowersStormer1970`
:label: thm-hst-powers-stormer

Let $S$ and $T$ be positive trace-class operators on $H$. Then

$$
\|S^{1/2}-T^{1/2}\|_2^2\leq\|S-T\|_1 .
$$

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Schatten.powersStormer`](https://github.com/eulogica/PaperFormalizerToolkit/blob/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator/PowersStormer.lean#L100-L108).
:::

:::{prf:proof}

Let $a=S^{1/2}$ and $b=T^{1/2}$, which are Hilbert–Schmidt operators by {prf:ref}`thm-hst-trace-norm`(a). The operator $a-b$ is self-adjoint, and compact by {prf:ref}`thm-hst-hilbert-schmidt`(c). By {prf:ref}`thm-hst-eigenbasis` there is an orthonormal basis $(e_i)$ of $H$ with $(a-b)e_i=\lambda_ie_i$, $\lambda_i\in\mathbb{R}$. Put $p_i=\langle ae_i,e_i\rangle$ and $q_i=\langle be_i,e_i\rangle$. These numbers are nonnegative, and $\lambda_i=p_i-q_i$. From $ae_i=be_i+\lambda_ie_i$ we get

$$
\langle(S-T)e_i,e_i\rangle=\|ae_i\|^2-\|be_i\|^2=\lambda_i^2+2\lambda_iq_i=\lambda_i(p_i+q_i).
$$

Since $|\lambda_i|\leq p_i+q_i$, this yields $\|(a-b)e_i\|^2=\lambda_i^2\leq|\langle(S-T)e_i,e_i\rangle|$. Now sum over $i$ and apply {prf:ref}`lem-hst-finite-sums`.
:::

The original statement of Powers and St{\o}rmer is more general: $S$ and $T$ need not be trace-class operators themselves if $S-T$ is. The special case implies the continuity of the square root from the positive cone of $\mathcal{S}_1(H)$ to $\mathcal{S}_2(H)$, stated as {prf:ref}`lem-dsp-square-root-continuity`.

% formalisation-note
Every theorem and lemma of this entry is proved in Lean in the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/4a4a2a5b2acaa535ee9a344829d4d9de0f4c9806/Toolkit/Foundations/Operator) (commit `4a4a2a5`, Lean 4.33.0 with Mathlib), in the files `CompactEigenbasis`, `HilbertSchmidt`, `TraceClass`, `TraceDuality` and `PowersStormer` of `Toolkit/Foundations/Operator`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In Lean inner products are linear in the second variable. The two classes are described there by structures that list their properties, `HilbertSchmidtIdeal` and `TraceClassIdeal`, and the theorems on them are constructions of such structures, for a separable Hilbert space; it is also proved that the trace class is determined by the listed properties. Mathlib proves that the eigenvectors of a compact self-adjoint operator span a dense subspace; the toolkit derives the orthonormal basis from it. The constructions replace axioms of an earlier version of the formalisation of {cite}`LupiniDixmierSpectra2026`, where they are used in {prf:ref}`thm-dsp-schatten-ideals`, {prf:ref}`thm-dsp-powers-stormer` and {prf:ref}`lem-dsp-square-root-continuity`.
