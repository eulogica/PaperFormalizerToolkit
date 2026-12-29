---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-ncc-nuclear-car)=
# Nuclear C*-algebras as compressions of the CAR algebra

A C*-algebra is nuclear if and only if its identity map is approximated, on finite sets, by completely positive contractions that factor through matrix algebras. This is a theorem of Choi and Effros {cite}`ChoiEffros1978` and of Kirchberg {cite}`Kirchberg1977`. The approximations are far from multiplicative in general. Nevertheless a suitable sequence of them can be composed to a single map, and it shows that a separable unital nuclear C*-algebra $D$ is a compression $p\,M_{2^\infty}\,p$ of the CAR algebra by a projection $p$ of the bidual, the infimum of a decreasing sequence of projections of $M_{2^\infty}$. In the language of operator systems this is a theorem of Kirchberg (Theorem 1.1 of {cite}`Kirchberg1995`): the separable nuclear operator systems are the quotients of the CAR algebra by its hereditary C*-subalgebras.

This entry gives a direct proof for C*-algebras, and it follows what happens to pure states. The pure states of $D$ become pure states of the CAR algebra, and two of them give equivalent representations of $D$ if and only if they give equivalent representations of the CAR algebra. So the spectrum of $D$ embeds in the spectrum of the CAR algebra. With Glimm's theorem it follows that all separable nuclear C*-algebras that are not of type I have the same spectrum, as a quotient of a Polish space by a Borel equivalence relation. This is a theorem of Lupini (Theorem E of {cite}`LupiniDixmierSpectra2026`). His proof goes through the Cuntz algebra $\mathcal{O}_2$, with Kirchberg's $\mathcal{O}_2$-absorption theorem and a comparison of groupoids; the proof given here does not need any of this.

The results are stated for C*-algebras with the completely positive approximation property. By the theorem quoted above, which is {prf:ref}`thm-cpa-equivalence`, these are exactly the nuclear C*-algebras of {prf:ref}`def-tnn-nuclear`. That theorem is not used here. The results for nuclear C*-algebras are collected in {prf:ref}`thm-cpa-spectra`.

This entry contains:

- [](#sec-ncc-approximation): the approximation property and its unital form ({prf:ref}`prop-ncc-unital`), and approximations that are almost multiplicative on a finite set ({prf:ref}`lem-ncc-multiplicative`);

- [](#sec-ncc-compressions): nuclear algebras as compressions of the CAR algebra ({prf:ref}`thm-ncc-compression`);

- [](#sec-ncc-states): the pure states of a compression ({prf:ref}`prop-ncc-states`) and the reduction to the CAR algebra ({prf:ref}`thm-ncc-reduction`);

- [](#sec-ncc-spectra): the common spectrum of the nuclear algebras ({prf:ref}`thm-ncc-spectra`) and the comparison of any two nuclear spectra ({prf:ref}`thm-ncc-comparability`);

- [](#sec-ncc-groups): amenable groups and their unitary duals ({prf:ref}`thm-ncc-group-algebras` and {prf:ref}`thm-ncc-amenable-duals` and {prf:ref}`cor-ncc-direct-sum`);

- [](#sec-ncc-targets): rigidity of maps into nuclear spectra, and spectra that lie strictly above all of them ({prf:ref}`thm-ncc-collapse` and {prf:ref}`thm-ncc-strict`).

We write $M_k$ for the C*-algebra of complex $k\times k$ matrices, and $M_{2^\infty}$ for the CAR algebra, the completion of the union of the algebras $M_{2^n}$, where $x\in M_{2^n}$ is identified with $x\otimes1\in M_{2^n}\otimes M_2=M_{2^{n+1}}$. For a C*-algebra $A$ let $P(A)$ be the space of pure states with the weak* topology, and let $\varphi\mathrel{F_A}\psi$ mean that the Gelfand–Naimark–Segal representations of $\varphi$ and $\psi$ are unitarily equivalent.

(sec-ncc-approximation)=
## Completely positive approximations

:::{prf:definition} Completely positive approximation property
:label: def-ncc-approximation

A linear map $\varphi\colon A\to B$ between C*-algebras is *completely positive* if for every $k$ the map $[a_{ij}]\mapsto[\varphi(a_{ij})]$ from $M_k(A)$ to $M_k(B)$ maps positive elements to positive elements. A C*-algebra $A$ has the *completely positive approximation property* if for every finite set $F\subseteq A$ and every $\varepsilon>0$ there are $l$ and completely positive contractions $\varphi\colon A\to M_l$ and $\psi\colon M_l\to A$ with $\|\psi(\varphi(a))-a\|<\varepsilon$ for all $a\in F$. A unital C*-algebra has the *unital approximation property* if the maps can be chosen with $\varphi(1)=1$ and $\psi(1)=1$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.CompletelyPositiveApproximationProperty`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Foundations/Operator/CompletelyPositiveApproximation.lean#L21-L28); Defined in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.UnitalApproximationProperty`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Staging/NuclearCompressions/UnitalApproximation.lean#L106-L110).
:::

The map $a\mapsto\sum_rs_r^*as_r$ is completely positive for all $s_1,\ldots,s_m\in A$, and so is every state. Sums and compositions of completely positive maps are completely positive.

:::{prf:lemma} Completely positive maps
:label: lem-ncc-completely-positive

Let $\varphi\colon A\to B$ be a completely positive map between unital C*-algebras with $\varphi(1)=1$, and put $D_\varphi(a,b)=\varphi(a^*b)-\varphi(a)^*\varphi(b)$.

- (a) $\varphi(a^*)=\varphi(a)^*$, $\varphi(a)^*\varphi(a)\leq\varphi(a^*a)$ and $\|\varphi(a)\|\leq\|a\|$ for all $a\in A$.

- (b) $\|D_\varphi(a,b)\|\leq2\bigl(\|D_\varphi(a,a)\|+\|D_\varphi(b,b)\|\bigr)$ for all $a,b\in A$.

- (c) If $A=M_k$ and $B=M_l$, there are finitely many $k\times l$ matrices $W_r$ with $\varphi(x)=\sum_rW_r^*xW_r$ for all $x\in M_k$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.map_star_cp`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Staging/NuclearCompressions/CompletelyPositive.lean#L145-L157); Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.star_mul_self_le_map`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Staging/NuclearCompressions/CompletelyPositive.lean#L103-L142); Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.norm_map_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Staging/NuclearCompressions/CompletelyPositive.lean#L160-L176); Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.norm_defect_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Staging/NuclearCompressions/CompletelyPositive.lean#L199-L246); Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.exists_kraus`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Staging/NuclearCompressions/Kraus.lean#L20-L89).
:::

:::{prf:proof}

For (a), positive maps preserve the involution, since every element is a linear combination of positive elements. The matrix with rows $(1,a)$ and $(a^*,a^*a)$ is of the form $X^*X$, so its image $Y=\begin{pmatrix}1&\varphi(a)\\\varphi(a)^*&\varphi(a^*a)\end{pmatrix}$ is positive. If $v$ is the column with the entries $-\varphi(a)$ and $1$, then $0\leq v^*Yv=\varphi(a^*a)-\varphi(a)^*\varphi(a)$. Since $a^*a\leq\|a\|^2$, we obtain $\|\varphi(a)\|^2=\|\varphi(a)^*\varphi(a)\|\leq\|\varphi(a^*a)\|\leq\|a\|^2$.

For (b), $D_\varphi$ is conjugate linear in the first variable and linear in the second, and $D_\varphi(a,a)\geq0$ by (a). For $c\in\mathbb{C}$ with $|c|=1$ we have

$$
D_\varphi(a+cb,a+cb)+D_\varphi(a-cb,a-cb)=2D_\varphi(a,a)+2D_\varphi(b,b).
$$

Both summands on the left are positive, so $\|D_\varphi(a+cb,a+cb)\|\leq2\|D_\varphi(a,a)+D_\varphi(b,b)\|$. By polarisation $4D_\varphi(a,b)$ is a sum of four terms $\bar c\,D_\varphi(a+cb,a+cb)$ with $c^4=1$, and (b) follows.

For (c), let $e_{ij}$ be the matrix units of $M_k$. The matrix $[e_{ij}]_{ij}=[e_{1i}^*e_{1j}]_{ij}$ is positive, hence so is $[\varphi(e_{ij})]_{ij}\in M_k(M_l)$. A positive matrix is a sum of matrices of rank one. So there are finitely many families $(v_{r,1},\ldots,v_{r,k})$ of vectors of $\mathbb{C}^l$ with $\varphi(e_{ij})=\sum_rv_{r,i}v_{r,j}^*$. Let $W_r$ be the $k\times l$ matrix with $W_r^*e_i=v_{r,i}$ for the standard basis $(e_i)$ of $\mathbb{C}^k$. Then $\sum_rW_r^*e_{ij}W_r=\varphi(e_{ij})$ for all $i$ and $j$.
:::

:::{prf:proposition} Unital approximations
:label: prop-ncc-unital

- (a) A unital C*-algebra $D\neq0$ with the completely positive approximation property has the unital approximation property.

- (b) If $A$ is a C*-algebra with the completely positive approximation property, then the C*-algebra $\widetilde A=A+\mathbb{C}1$ obtained by adjoining a unit has the unital approximation property.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.unitalApproximationProperty_of_contractive`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Staging/NuclearCompressions/UnitalApproximation.lean#L169-L182); Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.unitalApproximationProperty_unitization`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Staging/NuclearCompressions/UnitizationApproximation.lean#L301-L320).
:::

:::{prf:proof}

*(a)* Suppose more generally that for every finite set $F\subseteq D$ and every $\delta>0$ there are completely positive maps $\varphi_0\colon D\to M_l$ and $\psi_0\colon M_l\to D$ with $\varphi_0(1)\leq1$, $\psi_0(1)\leq1$ and $\|\psi_0(\varphi_0(a))-a\|\leq\delta$ for $a\in F$. Completely positive contractions have these properties. Let $F$ and $\delta<1$ be given, choose the maps for $F\cup\{1\}$, and let $\omega$ be a state of $D$. Since $\|\psi_0(\varphi_0(1))-1\|<1$ we have $l>0$, so there is a state $\tau$ of $M_l$. The maps

$$
\varphi(a)=\varphi_0(a)+\omega(a)\bigl(1-\varphi_0(1)\bigr),\qquad\psi(b)=\psi_0(b)+\tau(b)\bigl(1-\psi_0(1)\bigr)
$$

are completely positive with $\varphi(1)=1$ and $\psi(1)=1$. From $\psi_0(\varphi_0(1))\leq\psi_0(1)\leq1$ it follows that $1-\psi_0(1)$ and $\psi_0(1)-\psi_0(\varphi_0(1))$ have norm at most $\delta$. Now

$$
\psi(\varphi(a))-a=\psi_0(\varphi_0(a))-a+\omega(a)\bigl(\psi_0(1)-\psi_0(\varphi_0(1))\bigr)+\tau(\varphi(a))\bigl(1-\psi_0(1)\bigr),
$$

and for $a\in F$ this has norm at most $\delta(1+2\|a\|)$.

*(b)* Let $F\subseteq\widetilde A$ be finite and $\varepsilon>0$. An approximate unit of $A$ contains an element $h$ and then an element $g$ such that, with $0\leq g,h\leq1$, the element $h(gxg)h+\lambda(1-h^2)$ has distance at most $\varepsilon/2$ from $x$ for all $x=\lambda+a$ in $F$: choose first $h$ with $hah$ close to $a$, and then $g$ with $gh$ close to $h$ and $ga$ and $ag$ close to $a$. Let $\varphi$ and $\psi$ be completely positive contractions through $M_n$ that approximate the identity of $A$ up to $\varepsilon/2$ on the elements $gxg$ with $x\in F$. Consider the maps

$$
\Phi\colon\widetilde A\to M_n\oplus\mathbb{C},\quad\lambda+a\mapsto\bigl(\varphi(g(\lambda+a)g),\lambda\bigr),\qquad\Psi\colon M_n\oplus\mathbb{C}\to\widetilde A,\quad(b,\lambda)\mapsto h\psi(b)h+\lambda(1-h^2).
$$

They are completely positive, $\Phi(1)\leq1$ and $\Psi(1)\leq1$, and $\|\Psi(\Phi(x))-x\|\leq\varepsilon$ for $x\in F$. Finally $M_n\oplus\mathbb{C}$ is the algebra of block diagonal matrices in $M_{n+1}$. We regard $\Phi$ as a map into $M_{n+1}$ and compose $\Psi$ with the map of $M_{n+1}$ onto the block diagonal matrices that deletes the other entries. The proof of (a) shows that $\widetilde A$ has the unital approximation property.
:::

:::{prf:lemma} Approximate multiplicativity
:label: lem-ncc-multiplicative

Let $D$ have the unital approximation property. For every finite set $F\subseteq D$ and every $\varepsilon>0$ there are $l$ and completely positive maps $\varphi\colon D\to M_l$ and $\psi\colon M_l\to D$ with $\varphi(1)=1$ and $\psi(1)=1$ such that $\|\psi(\varphi(a))-a\|\leq\varepsilon$ and $\|\psi(\varphi(a)\varphi(b))-ab\|\leq\varepsilon$ for all $a,b\in F$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.exists_multiplicative_approximation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Staging/NuclearCompressions/UnitalApproximation.lean#L195-L255).
:::

:::{prf:proof}

We may assume that $F$ is closed under the involution. Let $R$ be a bound for the norms of the elements of $F$ and $\delta>0$. Choose $\varphi$ and $\psi$ that approximate the identity up to $\delta$ on $F$ and on the elements $b^*b$ with $b\in F$. For $b\in F$, {prf:ref}`lem-ncc-completely-positive`(a) for $\varphi$ and $\psi$ gives

$$
0\leq D_\psi(\varphi(b),\varphi(b))\leq\psi(\varphi(b^*b))-\psi(\varphi(b))^*\psi(\varphi(b)),
$$

and the right-hand side has norm at most $\delta(1+2R)$, because $\psi\varphi$ moves $b$ and $b^*b$ by at most $\delta$. By part (b) of that lemma, $\psi(\varphi(a)\varphi(b))-\psi(\varphi(a))\psi(\varphi(b))$ has norm at most $4\delta(1+2R)$ for $a,b\in F$. As $\psi(\varphi(a))\psi(\varphi(b))$ has distance at most $2R\delta$ from $ab$, it suffices to take $\delta$ small enough.
:::

(sec-ncc-compressions)=
## Compressions of the CAR algebra

:::{prf:lemma} Isometries at a later stage
:label: lem-ncc-stage

Let $U_1,\ldots,U_k$ be $2^n\times l$ matrices and $N\in\mathbb{N}$. There are $m\geq\max(n,N)$ and a $2^m\times l$ matrix $V$ such that $V^*xV=\sum_rU_r^*xU_r$ for all $x\in M_{2^n}\subseteq M_{2^m}$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.exists_stage_sum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/CARCompressionStage.lean#L53-L66).
:::

:::{prf:proof}

Choose $m\geq\max(n,N)$ with $2^{m-n}\geq k$, let $\epsilon_1,\epsilon_2,\ldots$ be the standard basis of $\mathbb{C}^{2^{m-n}}$, and put $V\xi=\sum_rU_r\xi\otimes\epsilon_r$. An element $x\in M_{2^n}$ acts on $\mathbb{C}^{2^m}=\mathbb{C}^{2^n}\otimes\mathbb{C}^{2^{m-n}}$ as $x\otimes1$, so $\langle xV\xi,V\eta\rangle=\sum_r\langle xU_r\xi,U_r\eta\rangle$.
:::

:::{prf:definition} Compressions
:label: def-ncc-compression

Let $A$ and $D$ be unital C*-algebras, let $e_0\geq e_1\geq\cdots$ be projections in $A$ and $\Psi\colon A\to D$ a linear contraction with $\Psi(1)=1$ and $\Psi(a^*)=\Psi(a)^*$ for all $a\in A$, whose range is dense in $D$. The pair $(\Psi,(e_n))$ *presents $D$ as a compression of $A$* if for all $a,b\in A$

- (i) $\Psi(e_n)=1$ for all $n$;

- (ii) $\inf_n\|e_nae_n\|\leq\|\Psi(a)\|$;

- (iii) $\Psi(ae_nb)\to\Psi(a)\Psi(b)$ as $n\to\infty$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.IsCompression`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Staging/NuclearCompressions/Compression.lean#L30-L40).
:::

The definition is motivated by the case in which $p$ is the infimum of the projections $e_n$ in the bidual of $A$, and $pAp$ is a C*-algebra, with $D=pAp$ and $\Psi(a)=pap$. Then $\Psi(ae_nb)=pae_nbp$ and $\Psi(a)\Psi(b)=papbp$.

:::{prf:theorem} Nuclear algebras are compressions of the CAR algebra, after Kirchberg, Theorem 1.1 of {cite}`Kirchberg1995`
:label: thm-ncc-compression

Let $D$ be a separable unital C*-algebra with the unital approximation property. There are projections $e_0\geq e_1\geq\cdots$ in $M_{2^\infty}$ and a linear map $\Psi\colon M_{2^\infty}\to D$ that present $D$ as a compression of $M_{2^\infty}$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.exists_isCompression_car`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/CARCompressionLimit.lean#L244-L249).
:::

:::{prf:proof}

A *stage* consists of numbers $n$ and $l$, an isometry $V\colon\mathbb{C}^l\to\mathbb{C}^{2^n}$ and a completely positive map $\psi\colon M_l\to D$ with $\psi(1)=1$. It defines the map

$$
T\colon M_{2^n}\to D,\qquad T(x)=\psi(V^*xV),
$$

and the projection $p=VV^*$ in $M_{2^n}$. The map $T$ is a contraction, $T(1)=1$ and $T(x^*)=T(x)^*$. Since $V^*V=1$ we have $V^*(xpy)V=(V^*xV)(V^*yV)$ for $x,y\in M_{2^n}$, and $V^*pV=1$, so $T(p)=1$. There is a stage: by the unital approximation property there is a completely positive map $\psi\colon M_l\to D$ with $\psi(1)=1$, and we take $n$ with $l\leq2^n$ and any isometry $V$.

*Step.* Let a stage $(n,l,V,\psi)$ be given, with map $T$ and projection $p$, let $\varepsilon>0$, let $G\subseteq D$ be finite and $N\in\mathbb{N}$. We claim that there is a stage $(n',l',V',\psi')$, with map $T'$ and projection $p'$, such that $n'\geq\max(n,N)$ and for all $x,y\in M_{2^n}\subseteq M_{2^{n'}}$

- (1) $p'\leq p$;

- (2) $\|T'(x)-T(x)\|\leq\varepsilon\|x\|$;

- (3) $\|T'(xp'y)-T(x)T(y)\|\leq\varepsilon\|x\|\|y\|$;

- (4) $\|p'xp'\|\leq\|T(x)\|$;

- (5) for every $d\in G$ there is $z\in M_{2^{n'}}$ with $\|z\|\leq\|d\|$ and $\|T'(z)-d\|\leq\varepsilon$.

Let $b_1,\ldots,b_s$ be a basis of $M_{2^n}$. Since the space is finite-dimensional, there is $C\geq1$ such that every linear map $R$ from $M_{2^n}$ to a normed space with $\|R(b_i)\|\leq\delta$ for all $i$ satisfies $\|R(x)\|\leq C\delta\|x\|$ for all $x$. Put $\delta=\varepsilon/C^2$. {prf:ref}`lem-ncc-multiplicative`, for the finite set $\{T(b_1),\ldots,T(b_s)\}\cup G$ and $\delta$, gives completely positive maps $\varphi\colon D\to M_{l'}$ and $\psi'\colon M_{l'}\to D$ that preserve the units. The composition $\varphi\psi\colon M_l\to M_{l'}$ is completely positive, so $\varphi(\psi(x))=\sum_rW_r^*xW_r$ with finitely many matrices $W_r$, by {prf:ref}`lem-ncc-completely-positive`(c). {prf:ref}`lem-ncc-stage`, for the matrices $U_r=VW_r$, gives $n'\geq\max(n,N)$ and a matrix $V'$ with

$$
V'^*xV'=\sum_rW_r^*V^*xVW_r=\varphi\bigl(\psi(V^*xV)\bigr)=\varphi(T(x))\qquad(x\in M_{2^n}).
$$

For $x=1$ this gives $V'^*V'=\varphi(1)=1$, so $V'$ is an isometry and $(n',l',V',\psi')$ is a stage. Moreover $T'(x)=\psi'(\varphi(T(x)))$ for $x\in M_{2^n}$.

(1) We have $V'^*pV'=\varphi(T(p))=1$. Hence $\|V'\xi-pV'\xi\|^2=\|V'\xi\|^2-\|pV'\xi\|^2=0$ for all $\xi$, so $pV'=V'$ and $pp'=p'$. (2) The linear map $x\mapsto T'(x)-T(x)$ has norm at most $\delta$ at the basis elements, so it is bounded by $C\delta\|x\|\leq\varepsilon\|x\|$. (3) Here $T'(xp'y)=\psi'\bigl(\varphi(T(x))\varphi(T(y))\bigr)$, and the difference to $T(x)T(y)$ is bilinear in $(x,y)$ and has norm at most $\delta$ at pairs of basis elements, so it is bounded by $C^2\delta\|x\|\|y\|$. (4) The element $p'xp'=V'\varphi(T(x))V'^*$ has norm at most $\|T(x)\|$. (5) For $z=V'\varphi(d)V'^*$ we have $\|z\|\leq\|d\|$ and $V'^*zV'=\varphi(d)$, so $T'(z)=\psi'(\varphi(d))$. This proves the claim.

*The limit.* Let $(d_k)$ be a dense sequence in $D$. By the claim there are stages $(n_k,l_k,V_k,\psi_k)$, with maps $T_k$ and projections $e_k$, such that the stage with index $k+1$ arises from the one with index $k$ for $\varepsilon=2^{-k}$, $G=\{d_0,\ldots,d_k\}$ and $N=k$. By (1) the projections decrease, and the union of the algebras $M_{2^{n_k}}$ is dense in $M_{2^\infty}$. If $x\in M_{2^{n_k}}$ and $j\geq i\geq k$, then $\|T_j(x)-T_i(x)\|\leq2^{1-i}\|x\|$ by (2). So $\Psi(x)=\lim_jT_j(x)$ exists, and $\Psi$ extends to a linear contraction of $M_{2^\infty}$ into $D$ with

$$
\|\Psi(x)-T_k(x)\|\leq2^{1-k}\|x\|\qquad(x\in M_{2^{n_k}}).
$$

Clearly $\Psi(1)=1$ and $\Psi(a^*)=\Psi(a)^*$. By (5) there is for $i\leq k$ an element $z\in M_{2^{n_{k+1}}}$ with $\|z\|\leq\|d_i\|$ and $\|\Psi(z)-d_i\|\leq2^{-k}\|d_i\|+2^{-k}$. Hence the range of $\Psi$ is dense.

For condition (iii) let first $a,b\in M_{2^{n_k}}$ and $j\geq k$. Then $\Psi(ae_{j+1}b)$ has distance at most $2^{-j}\|a\|\|b\|$ from $T_{j+1}(ae_{j+1}b)$, which has distance at most $2^{-j}\|a\|\|b\|$ from $T_j(a)T_j(b)$ by (3). The last product converges to $\Psi(a)\Psi(b)$. The general case follows, since the bilinear maps $(a,b)\mapsto\Psi(ae_jb)$ are bounded by $\|a\|\|b\|$. For (i) we have $e_ne_m=e_m$ for $m\geq n$, so (iii) gives

$$
\Psi(e_n)=\Psi(e_n)\Psi(1)=\lim_m\Psi(e_ne_m)=\lim_m\Psi(e_m)=\Psi(1)\Psi(1)=1 .
$$

For (ii) let $a\in M_{2^{n_k}}$. By (4), $\|e_{j+1}ae_{j+1}\|\leq\|T_j(a)\|$ for $j\geq k$, and the right-hand side converges to $\|\Psi(a)\|$. For general $a$ use that both sides of (ii) change by at most $\|a-a'\|$ if $a$ is replaced by $a'$.
:::

(sec-ncc-states)=
## Pure states of a compression

:::{prf:proposition} States of a compression
:label: prop-ncc-states

Let $\Psi\colon A\to D$ and $(e_n)$ present the unital C*-algebra $D$ as a compression of the unital C*-algebra $A$.

- (a) The map $\varphi\mapsto\varphi\circ\Psi$ is a bijection from the states of $D$ to the states $f$ of $A$ with $f(e_n)=1$ for all $n$.

- (b) If $\varphi$ is a pure state of $D$, then $\varphi\circ\Psi$ is a pure state of $A$.

- (c) For pure states $\varphi$ and $\psi$ of $D$ we have $\varphi\mathrel{F_D}\psi$ if and only if $(\varphi\circ\Psi)\mathrel{F_A}(\psi\circ\Psi)$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.IsCompression.pull_mem`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Staging/NuclearCompressions/Compression.lean#L61-L68); Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.IsCompression.exists_eq_pull`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Staging/NuclearCompressions/Compression.lean#L83-L89); Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.IsCompression.isPureState_pull`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Staging/NuclearCompressions/Compression.lean#L92-L135); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.pureStateGNSEquivalent_pullPure_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/NuclearSpectra.lean#L46-L60).
:::

:::{prf:proof}

We use that a functional $f$ on a unital C*-algebra with $\|f\|\leq1$ and $f(1)=1$ is a state, and that $f(ea)=f(a)=f(ae)$ for all $a$ if $f$ is a state and $e$ a projection with $f(e)=1$. The second fact follows from the Cauchy–Schwarz inequality.

*(a)* The functional $\varphi\circ\Psi$ is a state with value $1$ at all $e_n$, and it determines $\varphi$, since $\Psi$ has dense range. Conversely let $f$ be a state of $A$ with $f(e_n)=1$ for all $n$. Then $f(a)=f(e_nae_n)$, so $|f(a)|\leq\inf_n\|e_nae_n\|\leq\|\Psi(a)\|$. Hence $f=\varphi\circ\Psi$ for a functional $\varphi$ of norm at most $1$ on the range of $\Psi$. Its continuous extension to $D$ has the value $1$ at $1$ and is a state.

*(b)* Suppose that $\varphi\circ\Psi=sf_1+tf_2$ with quasi-states $f_1$ and $f_2$, $s,t>0$ and $s+t=1$. The left-hand side has the value $1$ at the contractions $1$ and $e_n$, hence so have $f_1$ and $f_2$. By (a), $f_i=\varphi_i\circ\Psi$ with states $\varphi_i$ of $D$. Then $\varphi=s\varphi_1+t\varphi_2$ on the dense range of $\Psi$, so $\varphi_1=\varphi_2=\varphi$ because $\varphi$ is pure.

*(c)* We use the following description of $F_D$, valid for every C*-algebra: $\varphi\mathrel{F_D}\psi$ if and only if there is $d\in D$ with $\varphi(x)=\psi(d^*xd)$ for all $x\in D$. Indeed, let $(\pi,H,\xi)$ be the Gelfand–Naimark–Segal representation of $\psi$. If $\varphi\mathrel{F_D}\psi$, then $\varphi$ is the vector functional of some $\eta\in H$, and $\eta=\pi(d)\xi$ for some $d\in D$ by {prf:ref}`cor-kte-algebraic`. Conversely, if there is $d$, then $\varphi$ is the vector functional of $\pi(d)\xi$ in the irreducible representation $\pi$, so the representation of $\varphi$ is equivalent to $\pi$.

Let $\varphi\mathrel{F_D}\psi$ and choose $d\in D$ with $\varphi(x)=\psi(d^*xd)$. Let $(\pi,H,\xi)$ be the representation of $\psi\circ\Psi$, which is irreducible by (b). For $c\in A$ and $n\leq m$ the element $e_n-e_m$ is a projection, so

$$
\|\pi(e_nc)\xi-\pi(e_mc)\xi\|^2=\psi(\Psi(c^*e_nc))-\psi(\Psi(c^*e_mc)) .
$$

By (iii) of {prf:ref}`def-ncc-compression` the numbers $\psi(\Psi(c^*e_nc))$ converge. So the limit $\eta_c=\lim_n\pi(e_nc)\xi$ exists. For $a\in A$ we obtain, with (iii) applied twice,

$$
\langle\pi(a)\eta_c,\eta_c\rangle=\lim_n\lim_m\psi\bigl(\Psi(c^*e_nae_mc)\bigr)=\lim_n\psi\bigl(\Psi(c^*e_na)\Psi(c)\bigr)=\psi\bigl(\Psi(c)^*\Psi(a)\Psi(c)\bigr) .
$$

In particular $\|\eta_c\|\leq\|\Psi(c)\|$, and $c\mapsto\eta_c$ is linear. Choose $c_k\in A$ with $\Psi(c_k)\to d$. The vectors $\eta_{c_k}$ form a Cauchy sequence. Its limit $\eta$ satisfies $\langle\pi(a)\eta,\eta\rangle=\psi(d^*\Psi(a)d)=\varphi(\Psi(a))$. So $\varphi\circ\Psi$ is a vector functional of the irreducible representation $\pi$, and therefore $(\varphi\circ\Psi)\mathrel{F_A}(\psi\circ\Psi)$.

Conversely let $(\varphi\circ\Psi)\mathrel{F_A}(\psi\circ\Psi)$ and choose $c\in A$ with $\varphi(\Psi(a))=\psi(\Psi(c^*ac))$ for all $a\in A$. Since $\varphi\circ\Psi$ has the value $1$ at the projections,

$$
\varphi(\Psi(a))=\varphi(\Psi(e_nae_m))=\psi(\Psi(c^*e_nae_mc))
$$

for all $n$ and $m$. Letting $m\to\infty$ and then $n\to\infty$ we obtain $\varphi(\Psi(a))=\psi(\Psi(c)^*\Psi(a)\Psi(c))$. As $\Psi$ has dense range, $\varphi(x)=\psi(\Psi(c)^*x\Psi(c))$ for all $x\in D$, and $\varphi\mathrel{F_D}\psi$.
:::

:::{prf:theorem} Reduction to the CAR algebra
:label: thm-ncc-reduction

Let $D$ be a separable unital C*-algebra with the unital approximation property. There is a continuous map $\Phi\colon P(D)\to P(M_{2^\infty})$ such that $\varphi\mathrel{F_D}\psi$ if and only if $\Phi(\varphi)\mathrel{F_{M_{2^\infty}}}\Phi(\psi)$, for all $\varphi,\psi\in P(D)$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.exists_continuous_reduction_car`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/NuclearSpectra.lean#L67-L74).
:::

:::{prf:proof}

Let $\Psi$ be as in {prf:ref}`thm-ncc-compression` and put $\Phi(\varphi)=\varphi\circ\Psi$. This is a pure state by {prf:ref}`prop-ncc-states`(b), and it depends continuously on $\varphi$, since $\Phi(\varphi)(a)=\varphi(\Psi(a))$ for each $a$. The equivalence is {prf:ref}`prop-ncc-states`(c).
:::

(sec-ncc-spectra)=
## Spectra of nuclear algebras

For equivalence relations on standard Borel spaces, $E\leq_BF$ means that $E$ is Borel reducible to $F$, and $E<_BF$ that moreover $F\not\leq_BE$.

:::{prf:lemma} Reductions and embeddings of spectra
:label: lem-ncc-classwise

Let $A$ and $D$ be separable C*-algebras with $F_A\leq_BF_D$. Then there is a classwise Borel embedding of $\widehat A$ into $\widehat D$. If also $F_D\leq_BF_A$, then $\widehat A$ and $\widehat D$ are classwise Borel isomorphic.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.spectrumBorelEmbeds_of_borelReduces`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/NuclearComparability.lean#L63-L70); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.SpectrumBorelEmbeds.antisymm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/UniversalSimpleSpectrum.lean#L109-L113).
:::

:::{prf:proof}

We may assume $A\neq0$. By {prf:ref}`lem-dsp-pure-state-fsigma` the relation $F_A$ is Borel and the orbit relation of a continuous action of a Polish group, so it is strongly idealistic. Let $f$ be a Borel reduction of $F_A$ to $F_D$. By {prf:ref}`thm-dsp-kechris-macdonald` the saturation $W$ of the range of $f$ is Borel, and there is a Borel map $g\colon W\to P(A)$ with $f(g(\psi))\mathrel{F_D}\psi$ for all $\psi\in W$. Therefore $f$ and $g$ induce mutually inverse bijections between $P(A)/F_A$ and the measurable subset $W/F_D$ of $P(D)/F_D$. By {prf:ref}`prop-dsp-gns-presentation` these quotients are classwise Borel isomorphic to the spectra. The last assertion follows from {prf:ref}`lem-dsp-measurable-cantor-bernstein`.
:::

:::{prf:theorem} The common spectrum of nuclear algebras, Theorem E, Theorems 10.1 and 10.2, Corollary 10.5 of {cite}`LupiniDixmierSpectra2026`
:label: thm-ncc-spectra

Let $A$ and $B$ be separable C*-algebras, unital or not, with the completely positive approximation property.

- (a) There is a classwise Borel embedding of $\widehat A$ into the spectrum of $M_{2^\infty}$.

- (b) If $A$ is not of type I, then $\widehat A$ is classwise Borel isomorphic to the spectrum of $M_{2^\infty}$.

- (c) If neither $A$ nor $B$ is of type I, then $\widehat A$ and $\widehat B$ are classwise Borel isomorphic.

- (d) For every separable C*-algebra $D$ that is not of type I there is a classwise Borel embedding of $\widehat A$ into $\widehat D$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.spectrumBorelEmbeds_car_of_nuclear`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/NuclearSpectra.lean#L94-L98); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.spectrumBorelEquiv_car_of_nuclear`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/NuclearSpectra.lean#L103-L105); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.spectrumBorelEquiv_of_nuclear`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/NuclearSpectra.lean#L110-L114); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.spectrumBorelEmbeds_of_nuclear`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/NuclearSpectra.lean#L119-L122).
:::

:::{prf:proof}

We may assume $A\neq0$. If $A$ is unital, it has the unital approximation property by {prf:ref}`prop-ncc-unital`(a), and $F_A\leq_BF_{M_{2^\infty}}$ by {prf:ref}`thm-ncc-reduction`. If $A$ is not unital, then $\widetilde A$ has the unital approximation property by {prf:ref}`prop-ncc-unital`(b), so $F_{\widetilde A}\leq_BF_{M_{2^\infty}}$. Each pure state of $A$ extends uniquely to a state of $\widetilde A$. The extension is pure and depends continuously on the state, and two pure states of $A$ have equivalent representations if and only if their extensions have. So $F_A\leq_BF_{\widetilde A}\leq_BF_{M_{2^\infty}}$. Now (a) follows from {prf:ref}`lem-ncc-classwise`.

If $D$ is a separable C*-algebra that is not of type I, then $F_{M_{2^\infty}}\leq_BF_D$ by {prf:ref}`thm-gdi-reduction`. For $D=A$ this and the first part give (b), by {prf:ref}`lem-ncc-classwise`. Part (c) follows from (b), and (d) from $F_A\leq_BF_{M_{2^\infty}}\leq_BF_D$.
:::

In particular the spectrum of the CAR algebra is the least one among the spectra of the separable C*-algebras that are not of type I, and the greatest one among those of the separable nuclear C*-algebras.

:::{prf:theorem} Comparability, Corollary 10.3 of {cite}`LupiniDixmierSpectra2026`
:label: thm-ncc-comparability

Let $A$ and $B$ be separable C*-algebras with the completely positive approximation property.

- (a) There is a classwise Borel embedding of $\widehat A$ into $\widehat B$ or one of $\widehat B$ into $\widehat A$.

- (b) If $A$ is of type I, then there is no classwise Borel embedding of the spectrum of $M_{2^\infty}$ into $\widehat A$.

- (c) If $0$ and $A$ are the only closed ideals of $A$, then either any two irreducible representations of $A$ are unitarily equivalent, or $\widehat A$ is classwise Borel isomorphic to the spectrum of $M_{2^\infty}$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.spectrumBorelEmbeds_or_of_nuclear`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/NuclearComparability.lean#L123-L132); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.not_spectrumBorelEmbeds_car_of_isTypeI`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/NuclearComparability.lean#L115-L117); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.simple_nuclear_dichotomy`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/NuclearComparability.lean#L153-L159).
:::

:::{prf:proof}

*(a)* If $B$ is not of type I, then $\widehat A$ embeds in $\widehat B$ by {prf:ref}`thm-ncc-spectra`(d). By symmetry we may assume that both algebras are of type I, and also that both are nonzero. By {prf:ref}`thm-gdi-smooth` there is a Borel map $c\colon P(A)\to2^{\mathbb{N}}$ such that $\varphi\mathrel{F_A}\psi$ if and only if $c(\varphi)=c(\psi)$. As $F_A$ is strongly idealistic, {prf:ref}`thm-dsp-kechris-macdonald` shows that the range $Z_A$ of $c$ is a Borel set and that there is a Borel map $s\colon Z_A\to P(A)$ with $c(s(z))=z$ for all $z$. Let $Z_B$ be the corresponding set for $B$. Two standard Borel spaces of the same cardinality are isomorphic, and an uncountable one contains a copy of every other one (Theorem 15.6 of {cite}`Kechris1995`). So there is an injective Borel map from one of the sets $Z_A$ and $Z_B$ to the other one. If it goes from $Z_A$ to $Z_B$, we compose it with $c$ and with the section for $B$ and obtain $F_A\leq_BF_B$. {prf:ref}`lem-ncc-classwise` gives the embedding.

*(b)* Such an embedding would give $F_{M_{2^\infty}}\leq_BF_A$, and $F_A$ is smooth by {prf:ref}`thm-gdi-smooth`. This contradicts {prf:ref}`thm-gdi-car-nonsmooth`.

*(c)* If $A$ is not of type I, this is {prf:ref}`thm-ncc-spectra`(b). If $A$ is of type I, irreducible representations with the same kernel are equivalent by {prf:ref}`thm-prm-type-one`. The kernel of an irreducible representation is a closed ideal different from $A$, so all of them have the kernel $0$.
:::

(sec-ncc-groups)=
## Amenable groups

:::{prf:theorem} C*-algebras of amenable groups, after Lance, {cite}`Lance1973`
:label: thm-ncc-group-algebras

Let $G$ be a countable amenable group, let $D$ be a unital C*-algebra that is generated by the range of a homomorphism $g\mapsto u_g$ from $G$ to the unitary group of $D$, and suppose that $D$ has a state $\tau$ with $\tau(u_g)=0$ for all $g\neq1$. Then $D$ has the unital approximation property. In particular the full C*-algebra $C^*(G)$ has it.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Staging.NuclearCompressions.unitalApproximationProperty_of_almostInvariant`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Toolkit/Staging/NuclearCompressions/GroupAlgebra.lean#L134-L207); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.DiscreteGroupAmenable.unitalApproximationProperty`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/AmenableGroupSpectra.lean#L133-L145).
:::

:::{prf:proof}

Let $w$ be a unit vector of $\ell^2(G)$ whose support is contained in the finite set $S$. Define $\varphi\colon D\to M_S$ and $\psi\colon M_S\to D$, where $M_S$ is the algebra of matrices with the index set $S$, by

$$
\varphi(x)_{s,t}=\tau(u_s^*xu_t),\qquad\psi(m)=\sum_{s,t\in S}m_{s,t}\,w(s)\overline{w(t)}\,u_su_t^* .
$$

These maps are completely positive: the first one is a compression of the Gelfand–Naimark–Segal representation of $\tau$, and the second one is $m\mapsto rmr^*$ for the row $r$ with the entries $w(s)u_s$. Since $\tau(u_s^*u_t)=\delta_{s,t}$ and $\sum_s|w(s)|^2=1$, both preserve the units. For $g\in G$ the entry $\varphi(u_g)_{s,t}$ is $1$ if $s=gt$, and $0$ otherwise. Hence

$$
\psi(\varphi(u_g))=\sum_{t}w(gt)\overline{w(t)}\,u_g=\langle\lambda_{g^{-1}}w,w\rangle u_g,
$$

where $(\lambda_gw)(t)=w(g^{-1}t)$. By {prf:ref}`thm-rcp-day`(a) there are almost invariant unit vectors in $\ell^2(G)$, and we may approximate them by finitely supported ones. So for every finite subset of $G$ and every $\varepsilon>0$ there is $w$ with $\|\psi(\varphi(u_g))-u_g\|\leq\varepsilon$ for the elements $g$ of the subset. The linear combinations of the $u_g$ are dense in $D$, and the maps $\psi\varphi$ are contractions, so $D$ has the unital approximation property.

The algebra $C^*(G)$ has such a state, namely $\tau(x)=\langle\lambda(x)\delta_1,\delta_1\rangle$, where $\lambda$ also denotes the representation of $C^*(G)$ given by the left regular representation of $G$.
:::

:::{prf:theorem} Duals of amenable groups
:label: thm-ncc-amenable-duals

Let $G$ be a countable amenable group.

- (a) If $C^*(G)$ is not of type I, then its spectrum is classwise Borel isomorphic to that of $M_{2^\infty}$ (Corollary 10.4 of {cite}`LupiniDixmierSpectra2026`).

- (b) (Thomas {(Theorem 1.11 and Corollary 6.3 of {cite}`Thomas2015`)}) If $H$ is a countable group such that $C^*(H)$ is not of type I, then ${\approx_G}\leq_B{\approx_H}$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.spectrumBorelEquiv_car_of_amenable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/AmenableGroupSpectra.lean#L150-L155); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.unitaryDual_borelReduces_of_amenable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/AmenableGroupSpectra.lean#L173-L180).
:::

:::{prf:proof}

The algebra $C^*(G)$ is separable and has the unital approximation property by {prf:ref}`thm-ncc-group-algebras`. So (a) is {prf:ref}`thm-ncc-spectra`(b), and {prf:ref}`thm-ncc-spectra`(d) gives $F_{C^*(G)}\leq_BF_{C^*(H)}$. By {prf:ref}`prop-udf-group-algebra` and {prf:ref}`prop-dsp-gns-presentation` the relations $\approx_G$ and $F_{C^*(G)}$ are Borel reducible to each other, and the same holds for $H$.
:::

:::{prf:corollary} A direct sum of finite groups, Corollary 10.4 of {cite}`LupiniDixmierSpectra2026`
:label: cor-ncc-direct-sum

Let $G_0=\bigoplus_{n\in\mathbb{N}}\mathrm{Sym}(3)$. The CAR algebra is a quotient of $C^*(G_0)$, the algebra $C^*(G_0)$ is not of type I, and its spectrum is classwise Borel isomorphic to that of $M_{2^\infty}$. The relations $\approx_{G_0}^\infty$ and $F_{M_{2^\infty}}$ are Borel reducible to each other.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.exists_surjective_directSumSymThree_car`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/DirectSumSymmetricGroupSpectrum.lean#L314-L336); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.directSumSymThree_not_isTypeI`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/DirectSumSymmetricGroupSpectrum.lean#L339-L342); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.directSumSymThree_spectrumBorelEquiv_car`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/DirectSumSymmetricGroupSpectrum.lean#L346-L348); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.car_borelReduces_directSumSymThree_infinite`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/DirectSumSymmetricGroupSpectrum.lean#L354-L371); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.unitaryDual_infinite_borelReduces_car`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/DirectSumSymmetricGroupSpectrum.lean#L376-L385).
:::

:::{prf:proof}

Let $\sigma$ be the representation of $\mathrm{Sym}(3)$ on the vectors of $\mathbb{C}^3$ with coordinate sum $0$. It has dimension two, and its operators span $M_2$. For $f\in G_0$ choose $n$ such that $f_m=1$ for $m\geq n$ and put

$$
\rho(f)=\sigma(f_0)\otimes\cdots\otimes\sigma(f_{n-1})\in M_{2^n}\subseteq M_{2^\infty} .
$$

This does not depend on $n$, and $\rho$ is a homomorphism of $G_0$ to the unitary group of $M_{2^\infty}$. Its operators span the union of the algebras $M_{2^n}$. So the $*$-homomorphism $q\colon C^*(G_0)\to M_{2^\infty}$ given by {prf:ref}`thm-nex-universal`(a) has dense range, and it is surjective.

Composition with $q$ maps pure states of $M_{2^\infty}$ to pure states of $C^*(G_0)$, and it preserves and reflects the equivalence of the representations. So $F_{M_{2^\infty}}\leq_BF_{C^*(G_0)}$. If $C^*(G_0)$ were of type I, then $F_{M_{2^\infty}}$ would be smooth by {prf:ref}`thm-gdi-smooth`, contrary to {prf:ref}`thm-gdi-car-nonsmooth`. Every element of $G_0$ lies in one of the finite groups $\mathrm{Sym}(3)^n$, which increase, so $G_0$ is amenable by {prf:ref}`lem-udf-locally-finite`. The statement on the spectrum is {prf:ref}`thm-ncc-amenable-duals`(a).

The irreducible representations of $M_{2^\infty}$ have infinite dimension, since $M_{2^\infty}$ contains the algebras $M_{2^n}$ with the same unit. Hence composition with $q$ gives a Borel reduction of $F_{M_{2^\infty}}$ to $\approx_{G_0}^\infty$. In the other direction, $\approx_{G_0}^\infty$ is a restriction of $\approx_{G_0}$, and ${\approx_{G_0}}\leq_BF_{C^*(G_0)}\leq_BF_{M_{2^\infty}}$.
:::

(sec-ncc-targets)=
## Rigidity of maps into nuclear spectra

:::{prf:theorem} Rigidity, Theorem F, Corollaries 11.1 and 11.3 of {cite}`LupiniDixmierSpectra2026`
:label: thm-ncc-collapse

Let $D$ be a separable C*-algebra with the completely positive approximation property. Let $R$ be the orbit relation of an ergodic action of a countable group with property (T) by measure-preserving Borel automorphisms of a standard Borel probability space $(X,\mu)$ without atoms.

- (a) The measure $\mu$ collapses $R$ to $F_D$: if $S\subseteq X$ is a Borel set with $\mu(S)>0$ and $f\colon S\to P(D)$ is a Borel map with $f(x)\mathrel{F_D}f(y)$ for all $x,y\in S$ with $x\mathrel{R}y$, then one class of $F_D$ contains $f(x)$ for almost every $x\in S$.

- (b) If $D$ is not of type I, then
$$
R\not\leq_BF_D,\qquad F_D\not\leq_BR,\qquad E_\infty\not\leq_BF_D,\qquad F_D\not\leq_BE_\infty .
$$

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.collapsingMeasure_nuclear`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/NuclearCollapse.lean#L71-L77); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nuclear_incomparable_orbit`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/NuclearCollapse.lean#L84-L93); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nuclear_incomparable_paperEInfinity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/NuclearCollapse.lean#L101-L110).
:::

:::{prf:proof}

The CAR algebra is an AF algebra, so it has an averaging by {prf:ref}`thm-air-af`. By {prf:ref}`prop-air-hypotheses`(b) and {prf:ref}`cor-dsp-positive-restrictions`, $\mu$ collapses $R$ to $F_{M_{2^\infty}}$; the classes of $R$ are null sets, because they are countable and $\mu$ has no atoms. By {prf:ref}`thm-ncc-spectra`(a) we have $F_D\leq_BF_{M_{2^\infty}}$, and (a) follows from {prf:ref}`prop-udf-collapsing`(b).

For (b), the first relation follows from (a). By {prf:ref}`cor-sqs-incomparable` we have $E_\infty\not\leq_BF_{M_{2^\infty}}$, hence $E_\infty\not\leq_BF_D$. The relations $R$ and $E_\infty$ have countable classes, so $F_D$ is not reducible to any of them by {prf:ref}`thm-sqs-not-countable`(b).
:::

:::{prf:theorem} Spectra above all nuclear spectra, Corollary 11.1 of {cite}`LupiniDixmierSpectra2026`
:label: thm-ncc-strict

Let $B$ be the reduced crossed product of {prf:ref}`def-dsp-dyadic-crossed-product` and $F$ a free group of countably infinite rank.

- (a) There is one probability measure on $P(B)$ that collapses $F_B$ to $F_D$ for every separable C*-algebra $D$ with the completely positive approximation property.

- (b) There is one probability measure on $\operatorname{Irr}_\infty(F)$ that collapses $\approx_F$ to $F_D$ for every such $D$.

- (c) For every such $D$ we have $F_D<_BF_B$ and $F_D<_B{\approx_F}$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.sl3Dyadic_exists_collapsingMeasure_nuclear`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/NuclearCollapse.lean#L128-L137); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.freeGroup_exists_collapsingMeasure_nuclear`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/NuclearCollapse.lean#L144-L154); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nuclear_strictBorelReduces_sl3Dyadic`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/NuclearCollapse.lean#L174-L181); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nuclear_strictBorelReduces_freeCStar`](https://github.com/eulogica/PaperFormalizerToolkit/blob/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate/NuclearCollapse.lean#L185-L191).
:::

:::{prf:proof}

{prf:ref}`thm-udf-crossed-product` gives a measure that collapses $F_B$ to $F_{M_{2^\infty}}$, because the CAR algebra has an averaging by {prf:ref}`thm-air-af`. As $F_D\leq_BF_{M_{2^\infty}}$ by {prf:ref}`thm-ncc-spectra`(a), it collapses $F_B$ to $F_D$, by {prf:ref}`prop-udf-collapsing`(b). For (b) let $\eta$ be the measure of {prf:ref}`thm-udf-separation`. It collapses $\approx_F$ to $\approx_{G_0}$ for the amenable group $G_0$ of {prf:ref}`cor-ncc-direct-sum`, and $F_D\leq_BF_{M_{2^\infty}}\leq_B{\approx_{G_0}}$.

By (a), (b) and {prf:ref}`prop-udf-collapsing`(a) neither $F_B$ nor $\approx_F$ is Borel reducible to $F_D$. The algebra $B$ is not of type I, since it is antiliminary by {prf:ref}`prop-dsp-simple-crossed-product`, so $F_D\leq_BF_B$ by {prf:ref}`thm-ncc-spectra`(d). The CAR algebra is a quotient of $C^*(F)$ by {prf:ref}`thm-nex-universal`(c), so $F_{M_{2^\infty}}\leq_BF_{C^*(F)}$, and $C^*(F)$ is not of type I. {prf:ref}`thm-ncc-spectra`(d) and {prf:ref}`prop-udf-group-algebra` give $F_D\leq_B{\approx_F}$.
:::

:::{prf:remark} Haagerup's theorem
:label: rem-ncc-haagerup

Lupini proves {prf:ref}`thm-ncc-collapse`(a) in two ways: with averaging maps built from the positive approximate diagonals that nuclear C*-algebras have by Haagerup's theorem {cite}`Haagerup1983` (compare {prf:ref}`thm-air-diagonal`), and with the embedding of the nuclear spectra in that of the CAR algebra. The proof given here is of the second kind. It needs neither Haagerup's theorem nor an averaging of $D$ itself.
:::

% formalisation-note
Every theorem of this entry is proved in Lean in the PaperFormalizer toolkit ([commit `a8e1b4a`](https://github.com/eulogica/PaperFormalizerToolkit/tree/a8e1b4a647d7b981396ec54c23debe0dfb53285f/Papers/DixmierSpectra260926319v2/Certificate), Lean 4.33.0 with Mathlib), in the files `CompletelyPositive`, `Kraus`, `UnitalApproximation`, `UnitizationApproximation`, `LimitMap`, `Compression` and `GroupAlgebra` of `Toolkit/Staging/NuclearCompressions` and in `CARCompressionStage`, `CARCompressionStep`, `CARCompressionLimit`, `NuclearSpectra`, `NuclearComparability`, `NuclearCollapse`, `AmenableGroupSpectra` and `DirectSumSymmetricGroupSpectrum` of `Papers/DixmierSpectra260926319v2/Certificate`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. Completely positive maps are those of Mathlib, and matrix algebras over a C*-algebra carry its C*-norm on matrices. The word nuclear stands for the completely positive approximation property. Its equivalence with {prf:ref}`def-tnn-nuclear` is formalised too, see [](#sec-cpa-approximation-nuclearity). Spectra are quotients of the spaces of pure states, and embeddings and isomorphisms of spectra come with Borel lifts in both directions.
