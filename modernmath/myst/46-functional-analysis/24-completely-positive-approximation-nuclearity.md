---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-cpa-approximation-nuclearity)=
# Nuclearity and the completely positive approximation property

A C*-algebra $A$ is nuclear if the algebraic tensor product of $A$ and any other C*-algebra has only one C*-norm. This is a condition on all C*-algebras at once. Choi and Effros {cite}`ChoiEffros1978` and Kirchberg {cite}`Kirchberg1977` proved that it is equivalent to an internal property of $A$: on finite sets, the identity map of $A$ is approximated by completely positive contractions that factor through matrix algebras. See also (Theorem 3.8.7 of {cite}`BrownOzawa2008`).

This entry proves the theorem for all C*-algebras, with or without unit. One direction is a computation with positive functionals on the algebraic tensor product. For the other direction suppose that the identity is not approximated on some finite set. A functional then separates it from the convex cone of all maps that factor through matrix algebras. Finitely many functionals on $A$ are always given by operators in the commutant of one cyclic representation. So the separating functional is a vector functional of a representation of $A\odot D$, where $D$ is a commutant, and a comparison of two C*-norms on $A\odot D$ leads to a contradiction. The proof uses neither biduals nor extension theorems for completely positive maps.

The theorem connects the entries on tensor norms ([](#sec-tnn-tensor-norms-nuclearity)) and on spectra of nuclear C*-algebras ([](#sec-ncc-nuclear-car)). At the end the theorems on spectra are stated for nuclear C*-algebras.

Inner products are linear in the first variable, and $\odot$ denotes the algebraic tensor product over $\mathbb{C}$. We write $M_n$ for the algebra of complex $n\times n$ matrices, with the matrix units $e_{st}$. Quasi-states are positive functionals of norm at most one ({prf:ref}`def-prm-pure-state`).

This entry contains:

- [](#sec-cpa-functionals): functionals on tensor products ({prf:ref}`lem-cpa-quasi-states` and {prf:ref}`lem-cpa-positive`);

- [](#sec-cpa-uniqueness): the approximation property implies nuclearity ({prf:ref}`thm-cpa-unique`);

- [](#sec-cpa-commutants): functionals and commutants ({prf:ref}`prop-cpa-commutant` and {prf:ref}`lem-cpa-transfer`);

- [](#sec-cpa-matrices): maps that factor through matrix algebras ({prf:ref}`lem-cpa-cone`, {prf:ref}`lem-cpa-norm` and {prf:ref}`lem-cpa-normalisation`);

- [](#sec-cpa-equivalence): the equivalence ({prf:ref}`thm-cpa-equivalence`), examples ({prf:ref}`cor-cpa-examples`) and spectra of nuclear C*-algebras ({prf:ref}`thm-cpa-spectra`).

(sec-cpa-functionals)=
## Functionals on tensor products

:::{prf:lemma} Functionals and quasi-states
:label: lem-cpa-quasi-states

Every continuous linear functional on a C*-algebra $A$ is a linear combination of quasi-states.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.mem_span_quasiStateSpace`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/CStarTensorNorms/PositiveFunctional.lean#L90-L140).
:::

:::{prf:proof}

Let $S$ be the set of functionals $f_1-f_2+i(f_3-f_4)$ with quasi-states $f_1,\ldots,f_4$. It is convex and weak* compact, because the set of quasi-states is. We show that $S$ contains every functional $g$ with $\|g\|\leq\frac14$. If $g\notin S$, the Hahn–Banach theorem gives $a\in A$ and $r>0$ with $\operatorname{Re}f(a)<r<\operatorname{Re}g(a)$ for all $f\in S$. If $f$ is a quasi-state, then $\pm f$ and $\pm if$ belong to $S$, so $|f(a)|\leq2r$. The vector functionals of unit vectors are quasi-states. So the numerical radius of $a$ in every representation is at most $2r$, and $\|a\|\leq4r$. But then $|g(a)|\leq\frac14\|a\|\leq r$, a contradiction.
:::

For functionals $f$ on $A$ and $g$ on $D$ let $f\otimes g$ be the functional on $A\odot D$ with $(f\otimes g)(a\otimes d)=f(a)g(d)$. A linear functional $F$ on $A\odot D$ is *positive* if $F(y^*y)\geq0$ for all $y\in A\odot D$, and it is *bounded* for a seminorm $p$ if there is a constant $C$ with $|F(y)|\leq C\,p(y)$ for all $y$.

:::{prf:lemma} Bounded and positive functionals
:label: lem-cpa-positive

Let $A$ and $D$ be C*-algebras and $p$ a C*-seminorm on $A\odot D$.

- (a) If $p$ is a norm, then $f\otimes g$ is bounded for $p$, for all continuous functionals $f$ on $A$ and $g$ on $D$.

- (b) Let $F$ be a positive functional on $A\odot D$ that is bounded for $p$, with $|F(a\otimes d)|\leq\|a\|\,\|d\|$ for $a\in A$ and $d\in D$. Then $|F(y)|\leq p(y)$ for all $y\in A\odot D$.

- (c) For every $z\in A\odot D$ there is a positive functional $F$ on $A\odot D$ with $|F(y)|\leq p(y)$ for all $y$ and $F(z^*z)=p(z)^2$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.functionalTensor_mem`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/CStarTensorNorms/PositiveFunctional.lean#L160-L186); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.norm_le_of_positive`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/CStarTensorNorms/PositiveFunctional.lean#L258-L331); Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.exists_positive_functional`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/NuclearCompressions/ApproximationUniqueness.lean#L39-L58).
:::

:::{prf:proof}

(a) By {prf:ref}`lem-cpa-quasi-states` we may assume that $f$ and $g$ are quasi-states. They are vector functionals of representations $\pi$ and $\rho$ and of vectors $\xi$ and $\eta$ of norm at most one. So $(f\otimes g)(z)=\langle(\pi\otimes\rho)(z)(\xi\otimes\eta),\xi\otimes\eta\rangle$, and its absolute value is at most $\|z\|_{\pi,\rho}\leq p(z)$ by {prf:ref}`thm-tnn-takesaki`.

(b) The form $(x,y)\mapsto F(x^*y)$ is positive semidefinite. Let $u\in A$ and $v\in D$ be positive contractions and $e=u\otimes v$. The Cauchy–Schwarz inequality gives

$$
|F(ey)|^2\leq F(e^2)\,F(y^*y)\leq F(y^*y),
$$

since $F(e^2)=F(u^2\otimes v^2)\leq1$. Let $u$ and $v$ run through approximate units. Then $p(ey-y)\to0$ because $p$ is a cross seminorm ({prf:ref}`thm-tnn-cross-norm`), and as $F$ is bounded for $p$ we obtain $|F(y)|^2\leq F(y^*y)$ for all $y$. Iterating this inequality with the self-adjoint elements $(y^*y)^{2^k}$ we find

$$
|F(y)|^{2^{k+1}}\leq F\bigl((y^*y)^{2^k}\bigr)\leq C\,p\bigl((y^*y)^{2^k}\bigr)=C\,p(y)^{2^{k+1}} .
$$

Take roots and let $k\to\infty$.

(c) We may assume $p(z)>0$. Let $E$ be the C*-completion of $A\odot D$ for $p$ and $h\in E$ the image of $z^*z$. It is positive with $\|h\|=p(z)^2$. Evaluation at the point $\|h\|$ of the spectrum of $h$ is a functional of norm one on the commutative C*-algebra generated by $h$ and $1$ in the unitisation of $E$. Extend it to a functional of norm one on the unitisation. It is positive, because its value at $1$ is one. Its composition with the map $A\odot D\to E$ is the required functional $F$.
:::

(sec-cpa-uniqueness)=
## From approximations to uniqueness

:::{prf:theorem}
:label: thm-cpa-unique

Let $A$ be a C*-algebra with the completely positive approximation property and $D$ any C*-algebra. If $p$ is a C*-seminorm and $q$ is a C*-norm on $A\odot D$, then $p\leq q$. Consequently $A$ is nuclear.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.le_of_completelyPositiveApproximation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/NuclearCompressions/ApproximationUniqueness.lean#L130-L171); Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.hasUniqueCStarTensorNorm_of_completelyPositiveApproximation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/NuclearCompressions/ApproximationUniqueness.lean#L175-L181).
:::

:::{prf:proof}

Let $z\in A\odot D$, let $z^*z=\sum_ia_i\otimes d_i$ and $\varepsilon>0$. Choose $F$ for $p$ and $z$ as in {prf:ref}`lem-cpa-positive`(c), and completely positive contractions $\varphi\colon A\to M_n$ and $\psi\colon M_n\to A$ such that $S=\psi\circ\varphi$ satisfies $\|S(a_i)-a_i\|\leq\varepsilon$ for all $i$. We show that the functional $F_S=F\circ(S\otimes\mathrm{id})$ satisfies the assumptions of {prf:ref}`lem-cpa-positive`(b) for the norm $q$.

It is positive. For let $y=\sum_ib_i\otimes c_i$. The matrix $[b_i^*b_j]_{ij}$ over $A$ is positive, and so is $[S(b_i^*b_j)]_{ij}$. Hence there are $g_{ri}\in A$ with $S(b_i^*b_j)=\sum_rg_{ri}^*g_{rj}$ for all $i$ and $j$. With $y_r=\sum_ig_{ri}\otimes c_i$ we get $(S\otimes\mathrm{id})(y^*y)=\sum_ry_r^*y_r$ and $F_S(y^*y)\geq0$.

It is bounded for $q$. Let $\varphi_{st}(a)$ be the entries of $\varphi(a)$. Then

$$
F_S(a\otimes d)=\sum_{s,t}\varphi_{st}(a)\,F\bigl(\psi(e_{st})\otimes d\bigr),
$$

so $F_S$ is a finite sum of products of continuous functionals on $A$ and $D$, and {prf:ref}`lem-cpa-positive`(a) applies. Moreover, since $p$ is a cross seminorm, $|F_S(a\otimes d)|\leq\|S(a)\|\,\|d\|\leq\|a\|\,\|d\|$.

Therefore $|F_S(z^*z)|\leq q(z^*z)=q(z)^2$. On the other hand

$$
|F_S(z^*z)-p(z)^2|=\Bigl|\sum_iF\bigl((S(a_i)-a_i)\otimes d_i\bigr)\Bigr|\leq\varepsilon\sum_i\|d_i\| .
$$

As $\varepsilon$ is arbitrary, $p(z)\leq q(z)$. If $p$ is a norm too, then we may exchange $p$ and $q$. So there is at most one C*-norm on $A\odot D$, and there is one by {prf:ref}`thm-tnn-takesaki`.
:::

(sec-cpa-commutants)=
## Functionals and commutants

The *commutant* $\pi(A)'$ of a representation $\pi$ of $A$ on $H$ is the C*-algebra of all bounded operators on $H$ that commute with $\pi(a)$ for all $a\in A$.

:::{prf:proposition} Finitely many functionals in one representation
:label: prop-cpa-commutant

Let $g_1,\ldots,g_m$ be continuous linear functionals on a C*-algebra $A$. There are a representation $\pi$ of $A$ on a Hilbert space $H$, a vector $\xi\in H$ such that $\pi(A)\xi$ is dense in $H$, and operators $y_1,\ldots,y_m\in\pi(A)'$ with $g_i(a)=\langle y_i\pi(a)\xi,\xi\rangle$ for all $i$ and all $a\in A$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.exists_cyclic_commutant`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/CStarTensorNorms/CommutantFunctionals.lean#L97-L167).
:::

:::{prf:proof}

By {prf:ref}`lem-cpa-quasi-states` all $g_i$ are linear combinations of finitely many quasi-states $f_1,\ldots,f_n$ with $n\geq1$. The functional $\omega=\frac1n\sum_jf_j$ is a quasi-state. The Gelfand–Naimark–Segal construction gives $\pi$ and $\xi$ with $\omega(a)=\langle\pi(a)\xi,\xi\rangle$ and $\pi(A)\xi$ dense. The functionals $a\mapsto\langle y\pi(a)\xi,\xi\rangle$ with $y\in\pi(A)'$ form a vector space, so it suffices to show that it contains $f=f_j$.

Let $\rho$ and $\eta$ be the representation and the cyclic vector of $f$, on the Hilbert space $K$. Then

$$
\|\rho(a)\eta\|^2=f(a^*a)\leq n\,\omega(a^*a)=n\,\|\pi(a)\xi\|^2 .
$$

So there is a bounded operator $V\colon H\to K$ with $V\pi(a)\xi=\rho(a)\eta$ for all $a$, and $V\pi(a)=\rho(a)V$. For $a\in A$ we have $\rho(a)(V\xi-\eta)=V\pi(a)\xi-\rho(a)\eta=0$, so $V\xi-\eta$ is orthogonal to $\rho(A)\eta$, and $V\xi=\eta$. The operator $y=V^*V$ commutes with $\pi(A)$, and $\langle y\pi(a)\xi,\xi\rangle=\langle\rho(a)\eta,\eta\rangle=f(a)$.
:::

:::{prf:lemma} Transfer of positivity
:label: lem-cpa-transfer

Let $A$ be a nuclear C*-algebra, $\pi$ a representation of $A$ on $H$, $\xi\in H$ with $\pi(A)\xi$ dense in $H$, $D=\pi(A)'$, and $\lambda$ a faithful representation of $A$ on $K$. For $z=\sum_ia_i\otimes d_i$ in $A\odot D$ let

$$
\sigma(z)=\sum_i\lambda(a_i)\otimes d_i\quad\text{on }K\otimes H,\qquad\mu(z)=\sum_i\pi(a_i)d_i\quad\text{on }H .
$$

Then $\|\mu(z)\|\leq\|\sigma(z)\|$. If $\operatorname{Re}\langle\sigma(z)W,W\rangle\geq0$ for all $W\in K\otimes H$, then $\operatorname{Re}\langle\mu(z)\xi,\xi\rangle\geq0$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.norm_commutantMul_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/CStarTensorNorms/CommutantMultiplication.lean#L139-L147); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.re_inner_commutantMul_nonneg`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/CStarTensorNorms/CommutantMultiplication.lean#L178-L265).
:::

:::{prf:proof}

Both $\sigma$ and $\mu$ are $*$-homomorphisms, the second one because $\pi(A)$ and $D$ commute. Since $\lambda$ and the inclusion of $D$ are faithful, $\|\sigma(\cdot)\|$ is a C*-norm on $A\odot D$. The maximum of $\|\sigma(\cdot)\|$ and $\|\mu(\cdot)\|$ is another one. As $A$ is nuclear they are equal, and the first assertion follows.

Suppose that the real part of $\sigma(z)$ is nonnegative. Let $N=\|\sigma(z)\|$ and $s>0$. For $W\in K\otimes H$ we have

$$
\|W-s\,\sigma(z)W\|^2=\|W\|^2-2s\operatorname{Re}\langle\sigma(z)W,W\rangle+s^2\|\sigma(z)W\|^2\leq(1+s^2N^2)\|W\|^2 .
$$

Let $e\in A$ with $\|e\|\leq1$ and let $E=e\otimes1$ in $A\odot D$. We apply this inequality to $\sigma(E)W$ and obtain $\|\sigma(E-s\,zE)\|\leq(1+s^2N^2)^{1/2}$. By the first assertion

$$
\|\pi(e)\xi-s\,\mu(z)\pi(e)\xi\|=\|\mu(E-s\,zE)\xi\|\leq(1+s^2N^2)^{1/2}\|\xi\| .
$$

Let $e$ run through an approximate unit of $A$. Since $\pi(A)\xi$ is dense, $\pi(e)\xi\to\xi$, and hence $\|\xi-s\,\mu(z)\xi\|^2\leq(1+s^2N^2)\|\xi\|^2$. Therefore

$$
-2s\operatorname{Re}\langle\mu(z)\xi,\xi\rangle\leq s^2N^2\|\xi\|^2 .
$$

Divide by $s$ and let $s\to0$.
:::

(sec-cpa-matrices)=
## Maps through matrix algebras

:::{prf:definition}
:label: def-cpa-factor

A map $S\colon A\to A$ on a C*-algebra $A$ *factors through a matrix algebra* if there are a number $n$ and completely positive maps $\varphi\colon A\to M_n$ and $\psi\colon M_n\to A$ with $S=\psi\circ\varphi$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.FactorsThroughMatrices`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/NuclearCompressions/MatrixFactorization.lean#L116-L118).
:::

The maps $\varphi$ and $\psi$ need not be contractions here.

:::{prf:lemma} The cone
:label: lem-cpa-cone

Let $A$ be a C*-algebra.

- (a) Sums and nonnegative multiples of maps that factor through matrix algebras factor through matrix algebras.

- (b) Let $\lambda$ be a representation of $A$ on $K$, let $k_1,\ldots,k_n\in K$ and $b_1,\ldots,b_n\in A$. The map
$$
S(a)=\sum_{s,t}\langle\lambda(a)k_t,k_s\rangle\,b_s^*b_t
$$

factors through a matrix algebra.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.FactorsThroughMatrices.add`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/NuclearCompressions/MatrixFactorization.lean#L182-L204); Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.FactorsThroughMatrices.smul`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/NuclearCompressions/MatrixFactorization.lean#L134-L140); Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.factorsThroughMatrices_coefficient`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/NuclearCompressions/MatrixFactorization.lean#L121-L125).
:::

:::{prf:proof}

(a) Nonnegative multiples are clear. Let $S_1=\psi_1\varphi_1$ and $S_2=\psi_2\varphi_2$ with the matrix algebras $M_{n_1}$ and $M_{n_2}$. Let $\varphi(a)\in M_{n_1+n_2}$ be the block diagonal matrix with the blocks $\varphi_1(a)$ and $\varphi_2(a)$, and let $\psi(x)=\psi_1(x_{11})+\psi_2(x_{22})$, where $x_{11}$ and $x_{22}$ are the diagonal blocks of $x$. These maps are completely positive, and $\psi\varphi=S_1+S_2$.

(b) Let $T\colon\mathbb{C}^n\to K$ be the operator that maps the $t$-th basis vector to $k_t$. The map $\varphi(a)=T^*\lambda(a)T$ is completely positive, and its entries are $\langle\lambda(a)k_t,k_s\rangle$. The map $\psi(x)=\sum_{s,t}x_{st}\,b_s^*b_t$ is completely positive too. For a positive matrix over $M_n$ is a sum of matrices $[v_iv_j^*]_{ij}$ with column vectors $v_i\in\mathbb{C}^n$, and $\psi(v_iv_j^*)=c_i^*c_j$ for $c_j=\sum_t\overline{v_{j,t}}\,b_t$. Now $S=\psi\varphi$.
:::

:::{prf:lemma} The norm of a completely positive map
:label: lem-cpa-norm

Let $\varphi\colon A\to B$ be a completely positive map between C*-algebras, where $A$ is unital. Then $\|\varphi(a)\|\leq\|\varphi(1)\|\,\|a\|$ for all $a\in A$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.norm_cp_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/NuclearCompressions/MatrixFactorization.lean#L230-L261).
:::

:::{prf:proof}

The matrix with the rows $(1,a)$ and $(a^*,a^*a)$ is positive, hence so is its image in $M_2(B)$. So there are $s_1,s_2,t_1,t_2\in B$ with $\varphi(1)=\sum_rs_r^*s_r$, $\varphi(a)=\sum_rs_r^*t_r$ and $\varphi(a^*a)=\sum_rt_r^*t_r$. From the Cauchy–Schwarz inequality for columns over $B$ and from $a^*a\leq\|a\|^2$ we get

$$
\|\varphi(a)\|^2\leq\|\varphi(1)\|\,\|\varphi(a^*a)\|\leq\|\varphi(1)\|^2\,\|a\|^2 .
$$
:::

:::{prf:lemma} Normalisation
:label: lem-cpa-normalisation

Let $A$ be a C*-algebra. Suppose that for every finite set $F\subseteq A$ and every $\varepsilon>0$ there is a map $S$ that factors through a matrix algebra with $\|S(a)-a\|<\varepsilon$ for all $a\in F$. Then $A$ has the completely positive approximation property.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.completelyPositiveApproximation_of_factorization`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/NuclearCompressions/MatrixFactorization.lean#L314-L426).
:::

:::{prf:proof}

Let $F$ and $\varepsilon$ be given, let $M\geq\|a\|$ for all $a\in F$ and $\eta=\varepsilon/(4(1+M))$. From an approximate unit of $A$ we get $e\in A$ with $0\leq e\leq1$ and $\|eae-a\|<\eta$ for all $a\in F$. Let $S=\psi\varphi$ be a map as in the assumption, through $M_n$, with $\|S(e^2)-e^2\|<\eta$ and $\|S(eae)-eae\|<\eta$ for all $a\in F$.

Put $q=\varphi(e^2)$, which is a positive matrix, choose $\delta>0$ with $\delta\|\psi(1)\|\leq\eta$, and let $T=(q+\delta1)^{1/2}$, an invertible positive matrix. With $\kappa=1+2\eta$ we define

$$
\varphi'(a)=T^{-1}\varphi(eae)T^{-1},\qquad\psi'(x)=\kappa^{-1}\psi(TxT) .
$$

Both maps are completely positive. The map $\varphi'$ is the restriction to $A$ of the completely positive map $x\mapsto T^{-1}\varphi(exe)T^{-1}$ on the unitisation of $A$, whose value at the unit is $T^{-1}qT^{-1}\leq1$. By {prf:ref}`lem-cpa-norm` it is a contraction. Further $\psi'(1)=\kappa^{-1}(\psi(q)+\delta\psi(1))$, and $\psi(q)=S(e^2)$ has norm at most $1+\eta$. So $\|\psi'(1)\|\leq\kappa^{-1}(1+2\eta)=1$, and $\psi'$ is a contraction by the same lemma.

Finally $\psi'(\varphi'(a))=\kappa^{-1}S(eae)$. For $a\in F$ we have $\|S(eae)-a\|\leq2\eta$ and $1-\kappa^{-1}\leq2\eta$. Hence

$$
\|\psi'(\varphi'(a))-a\|\leq\kappa^{-1}\|S(eae)-a\|+(1-\kappa^{-1})\|a\|\leq2\eta(1+M)<\varepsilon .
$$
:::

(sec-cpa-equivalence)=
## The equivalence

:::{prf:theorem} Choi and Effros {cite}`ChoiEffros1978`, Kirchberg {cite}`Kirchberg1977`
:label: thm-cpa-equivalence

A C*-algebra is nuclear if and only if it has the completely positive approximation property.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.hasUniqueCStarTensorNorm_iff_completelyPositiveApproximation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/NuclearCompressions/UniquenessApproximation.lean#L179-L184); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.HasUniqueCStarTensorNorm.lift_universe`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/NuclearCompressions/UniquenessApproximation.lean#L187-L192).
:::

:::{prf:proof}

The approximation property implies nuclearity by {prf:ref}`thm-cpa-unique`. Let $A$ be nuclear. By {prf:ref}`lem-cpa-normalisation` it suffices to approximate the identity on a finite set $\{a_1,\ldots,a_m\}$ by maps that factor through matrix algebras. Let $C\subseteq A^m$ be the set of all tuples $(S(a_1),\ldots,S(a_m))$ for such maps $S$. By {prf:ref}`lem-cpa-cone`(a) it is a convex cone. We have to show that $(a_1,\ldots,a_m)$ is in the closure of $C$.

Suppose that it is not. By the Hahn–Banach theorem there are continuous linear functionals $g_1,\ldots,g_m$ on $A$ and a real number $r$ with

$$
\operatorname{Re}\sum_ig_i(a_i)<r<\operatorname{Re}\sum_ig_i(S(a_i))
$$

for all $S$ that factor through matrix algebras. The map $S=0$ shows that $r<0$, and since $C$ is a cone, the right-hand side is never negative.

Let $\pi$, $\xi$ and $y_1,\ldots,y_m$ be as in {prf:ref}`prop-cpa-commutant` for $g_1,\ldots,g_m$, let $D=\pi(A)'$, and let $z=\sum_ia_i\otimes y_i\in A\odot D$. Let $\lambda$ be a faithful representation of $A$ on a Hilbert space $K$, and let $\sigma$ and $\mu$ be as in {prf:ref}`lem-cpa-transfer`. Consider a vector $W=\sum_sk_s\otimes\pi(b_s)\xi$ with finitely many $k_s\in K$ and $b_s\in A$. As $y_i$ commutes with $\pi(b_s)^*$,

$$
\langle\sigma(z)W,W\rangle=\sum_i\sum_{s,t}\langle\lambda(a_i)k_t,k_s\rangle\,\langle y_i\pi(b_t)\xi,\pi(b_s)\xi\rangle=\sum_i\sum_{s,t}\langle\lambda(a_i)k_t,k_s\rangle\,g_i(b_s^*b_t)=\sum_ig_i(S(a_i)),
$$

where $S$ is the map of {prf:ref}`lem-cpa-cone`(b). So $\operatorname{Re}\langle\sigma(z)W,W\rangle\geq0$. The vectors $W$ are dense in $K\otimes H$, so this holds for all $W\in K\otimes H$. By {prf:ref}`lem-cpa-transfer`

$$
0\leq\operatorname{Re}\langle\mu(z)\xi,\xi\rangle=\operatorname{Re}\sum_i\langle y_i\pi(a_i)\xi,\xi\rangle=\operatorname{Re}\sum_ig_i(a_i)<0,
$$

a contradiction.
:::

:::{prf:corollary} Examples
:label: cor-cpa-examples

- (a) The Cuntz algebras $\mathcal{O}_n$ with $2\leq n<\infty$ are nuclear.

- (b) The full C*-algebra $C^*(G)$ of a countable amenable group $G$ is nuclear.

- (c) The reduced crossed product $B$ of {prf:ref}`def-dsp-dyadic-crossed-product` is exact, and it does not have the completely positive approximation property.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.cuntzAlgebra_nuclear`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/NuclearTheorems.lean#L193-L196); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.maximalGroupCStar_nuclear`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/NuclearTheorems.lean#L200-L205); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.sl3DyadicCrossedProduct_not_completelyPositiveApproximation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/NuclearTheorems.lean#L164-L167); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.sl3Dyadic_structural_properties`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SL3DyadicStructuralProperties.lean#L30-L39).
:::

:::{prf:proof}

The algebras in (a) and (b) have the unital approximation property by {prf:ref}`thm-cun-nuclear` and {prf:ref}`thm-ncc-group-algebras`, so they are nuclear by {prf:ref}`thm-cpa-equivalence`. By {prf:ref}`prop-dsp-simple-crossed-product` the algebra $B$ is exact and not nuclear. So (c) follows from {prf:ref}`thm-cpa-equivalence`.
:::

For a separable C*-algebra $A$ let $F_A$ be the equivalence of the Gelfand–Naimark–Segal representations on the space $P(A)$ of pure states, as in [](#sec-ncc-nuclear-car).

:::{prf:theorem} Spectra of nuclear C*-algebras, Theorems E and F, Corollaries 10.3, 10.5, 11.1 and 11.3 of {cite}`LupiniDixmierSpectra2026`
:label: thm-cpa-spectra

Let $A$ and $D$ be separable nuclear C*-algebras.

- (a) There is a classwise Borel embedding of $\widehat A$ into the spectrum of $M_{2^\infty}$ and into the spectrum of every separable C*-algebra that is not of type I.

- (b) If $A$ and $D$ are not of type I, then $\widehat A$, $\widehat D$, the spectrum of $M_{2^\infty}$ and that of $\mathcal{O}_2$ are classwise Borel isomorphic.

- (c) There is a classwise Borel embedding of $\widehat A$ into $\widehat D$ or one of $\widehat D$ into $\widehat A$. If $0$ and $A$ are the only closed ideals of $A$, then either any two irreducible representations of $A$ are unitarily equivalent, or $\widehat A$ is classwise Borel isomorphic to the spectrum of $M_{2^\infty}$.

- (d) Let $R$ be the orbit relation of an ergodic action of a countable group with property (T) by measure-preserving Borel automorphisms of a standard Borel probability space $(X,\mu)$ without atoms. Then $\mu$ collapses $R$ to $F_D$. If $D$ is not of type I, then none of $R$ and $E_\infty$ is Borel reducible to $F_D$, and $F_D$ is not Borel reducible to any of them.

- (e) For the algebra $B$ of {prf:ref}`def-dsp-dyadic-crossed-product` and a free group $F$ of countably infinite rank we have $F_D<_BF_B$ and $F_D<_BF_{C^*(F)}$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nuclear_spectrumBorelEmbeds_car`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/NuclearTheorems.lean#L42-L45); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nuclear_spectrumBorelEmbeds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/NuclearTheorems.lean#L76-L79); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nuclear_spectrumBorelEquiv`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/NuclearTheorems.lean#L57-L63); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nuclear_spectrumBorelEmbeds_or`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/NuclearTheorems.lean#L67-L72); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nuclear_simple_dichotomy`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/NuclearTheorems.lean#L85-L89); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nuclear_collapsingMeasure`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/NuclearTheorems.lean#L104-L109); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nuclear_not_borelReduces_orbit`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/NuclearTheorems.lean#L115-L122); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nuclear_not_borelReduces_paperEInfinity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/NuclearTheorems.lean#L126-L131); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nuclear_strictBorelReduces_crossedProduct`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/NuclearTheorems.lean#L148-L151); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nuclear_strictBorelReduces_freeGroup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/NuclearTheorems.lean#L155-L162).
:::

:::{prf:proof}

By {prf:ref}`thm-cpa-equivalence` the algebras have the completely positive approximation property. Now (a) and (b) are {prf:ref}`thm-ncc-spectra` and {prf:ref}`thm-cun-spectrum`, (c) is {prf:ref}`thm-ncc-comparability`, (d) is {prf:ref}`thm-ncc-collapse`, and (e) is {prf:ref}`thm-ncc-strict`(c); the relations $\approx_F$ and $F_{C^*(F)}$ are Borel reducible to each other by {prf:ref}`prop-udf-group-algebra` and {prf:ref}`prop-dsp-gns-presentation`.
:::

% formalisation-note
Every theorem of this entry is proved in Lean in the PaperFormalizer toolkit ([commit `9b008cc`](https://github.com/eulogica/PaperFormalizerToolkit/tree/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/NuclearCompressions), Lean 4.33.0 with Mathlib), in the files `PositiveFunctional`, `CommutantFunctionals` and `CommutantMultiplication` of `Toolkit/Staging/CStarTensorNorms`, `ApproximationUniqueness`, `MatrixFactorization` and `UniquenessApproximation` of `Toolkit/Staging/NuclearCompressions`, and `NuclearTheorems` of `Papers/DixmierSpectra260926319v2/Certificate`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In Lean a definition cannot quantify over the C*-algebras in all universes at once. Nuclearity of $A$ is defined there with the C*-algebras $D$ in one universe. In {prf:ref}`thm-cpa-equivalence` this is the universe of $A$, and a separate declaration deduces that $A\odot D$ has only one C*-norm for $D$ in every universe. Inner products are linear in the second variable there. Embeddings and isomorphisms of spectra come with Borel lifts in both directions, and spectra are quotients of the spaces of pure states.
