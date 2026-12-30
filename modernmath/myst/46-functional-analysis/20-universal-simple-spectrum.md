---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-usp-universal-simple-spectrum)=
# Fock induction and a simple C*-algebra with a universal spectrum

Let $F$ be a free group of countably infinite rank. Every separable unital C*-algebra $D$ is a quotient of the full C*-algebra $C^*(F)$, so every irreducible representation of $D$ is also one of $C^*(F)$. In this sense the spectrum of $C^*(F)$ contains the spectra of all separable C*-algebras. The algebra $C^*(F)$ has very many ideals, and one can ask whether a simple C*-algebra may have such a spectrum. Lupini proved that this is the case (Theorem 12.2 of {cite}`LupiniDixmierSpectra2026`): there is a separable, unital, simple and purely infinite C*-algebra whose spectrum is isomorphic to that of $C^*(F)$, by a bijection that is given in both directions by Borel maps between representations.

The algebra is the Toeplitz algebra $\mathcal{T}(\rho)$ of [](#sec-cre-toeplitz) for a representation $\rho$ of $C^*(F)$ without compact operators. Kumjian proved that such an algebra is simple and purely infinite. Every representation of the algebra of coefficients induces a representation of $\mathcal{T}(\rho)$ on a Fock space, and the original representation can be recovered on the vacuum vectors. This entry has proofs of all these facts. The last section is about the question of Dixmier whether separable simple C*-algebras that are not of type I have isomorphic spectra. For spectra as measurable spaces the question concerns only two algebras.

This entry contains:

- [](#sec-usp-essential): representations without compact operators ({prf:ref}`thm-usp-essential`) and exactness of subalgebras ({prf:ref}`thm-usp-exact-subalgebras`);

- [](#sec-usp-induction): Fock induction, its intertwining operators ({prf:ref}`thm-usp-intertwiners`), its image ({prf:ref}`thm-usp-vacuum`) and the embedding of spectra ({prf:ref}`thm-usp-embedding`);

- [](#sec-usp-universal): the universal spectrum ({prf:ref}`thm-usp-free` and {prf:ref}`thm-usp-universal`);

- [](#sec-usp-equivalent): equivalent forms of the question of Dixmier for measurable spectra ({prf:ref}`thm-usp-equivalent`).

Inner products are linear in the first variable. Representations of unital C*-algebras are unital. Spectra, their Borel structures and their embeddings are those of {prf:ref}`def-dsp-spectrum` and {prf:ref}`def-dsp-measurable-embedding`. A classwise Borel embedding is thus a measurable embedding of quotient spaces that has a Borel lift, and whose inverse has a Borel lift as well.

(sec-usp-essential)=
## Two facts on representations and subalgebras

:::{prf:theorem} Representations without compact operators
:label: thm-usp-essential

Every separable unital C*-algebra $A\neq0$ has a faithful representation $\rho$ on $\ell^2(\mathbb{N})$ such that $\rho(a)$ is a compact operator only for $a=0$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.Nuclearity.exists_faithful_essential_representation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Staging/CStarTensorNorms/EssentialRepresentation.lean#L184-L222).
:::

:::{prf:proof}

Let $(d_n)$ be a dense sequence in $A$. For every $n$ there is a state $\varphi_n$ with $\varphi_n(d_n^*d_n)=\|d_n\|^2$. Let $\pi_n$ be its Gelfand–Naimark–Segal representation on $H_n$ and $\xi_n$ the cyclic unit vector, so that $\|\pi_n(d_n)\xi_n\|=\|d_n\|$. The spaces $H_n$ are separable. If $\pi_n(a)=0$ for all $n$, then

$$
\|d_n\|=\|\pi_n(d_n-a)\xi_n\|\leq\|d_n-a\|\qquad(n\in\mathbb{N}).
$$

Since some of the $d_n$ are arbitrarily close to $a$, we get $a=0$.

Let $\rho$ be the direct sum of the representations $\pi_n$, each repeated infinitely often. Suppose that $\rho(a)$ is compact, and let $x\in H_n$. Let $x_m$ be the vector $x$ in the $m$th copy of $H_n$. The vectors $\rho(a)x_m$ are pairwise orthogonal and have norm $\|\pi_n(a)x\|$, and some subsequence of them converges. Hence $\pi_n(a)x=0$. This is true for all $n$ and $x$, so $a=0$. In particular $\rho$ is faithful. The Hilbert space of $\rho$ is separable. Its dimension is infinite because $\rho(1)=1$ is not compact, so it is isomorphic to $\ell^2(\mathbb{N})$.
:::

:::{prf:theorem} Subalgebras of exact C*-algebras
:label: thm-usp-exact-subalgebras

Every C*-subalgebra of an exact C*-algebra is exact.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.CStarExact.of_injective`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SubalgebraExactness.lean#L79-L139).
:::

:::{prf:proof}

Let $A\subseteq B$ be C*-algebras, let $B$ be exact, and let $0\to I\to D\to Q\to0$ be a short exact sequence of C*-algebras. By {prf:ref}`lem-rcp-bounded-lifts` there is a constant $C$ such that every $y\in B\odot Q$ is the image of some $b\in B\odot D$ with $\|b\|_{\min}\leq C\|y\|_{\min}$. We show that $A$ has the same property for the constant $2C+1$. By {prf:ref}`thm-tnn-functorial` the least norms on $A\odot D$ and $A\odot Q$ are the restrictions of those on $B\odot D$ and $B\odot Q$.

Let $y\in A\odot Q$ and $y\neq0$. Choose any $x_0\in A\odot D$ with image $y$, and $b\in B\odot D$ as above. The element $w=x_0-b$ is in the kernel of $B\odot D\to B\odot Q$, which is $B\odot I$. For $e\in I$ with $\|e\|\leq1$ let $M_e$ be the multiplication with $1-e$ from the left in the second factor. It maps $A\odot D$ to itself, it does not change the image in $B\odot Q$, and $\|M_ez\|_{\min}\leq2\|z\|_{\min}$ for $z\in B\odot D$. If $e$ runs through an approximate unit of $I$, then $M_ew\to0$, because this is true for elementary tensors. Therefore $x=M_ex_0=M_eb+M_ew$ is an element of $A\odot D$ with image $y$, and $\|x\|_{\min}\leq2C\|y\|_{\min}+\|y\|_{\min}$ for suitable $e$. {prf:ref}`lem-rcp-bounded-lifts` shows that $A$ is exact.
:::

(sec-usp-induction)=
## Fock induction

In this section $A\neq0$ is a separable unital C*-algebra, $\rho$ is a faithful representation of $A$ on $L=\ell^2(\mathbb{N})$, and $(e_k)$ is the standard basis of $L$. The Toeplitz algebra $\mathcal{T}(\rho)$ of {prf:ref}`def-cre-toeplitz` is generated by the elements $C(a)$ for $a\in A$ and $S(u)$ for $u\in L$, with the relations

$$
S(u)^*S(v)=\langle v,u\rangle1,\qquad C(a)S(u)=S(\rho(a)u).
$$

The map $S$ is isometric, so $C(A)$ and the elements $S_k=S(e_k)$ generate $\mathcal{T}(\rho)$, and $\mathcal{T}(\rho)$ is separable. Let $\mathcal{F}=\bigoplus_{n\geq0}L^{\otimes n}$ be the Fock space and $\Omega$ the unit vector that spans $L^{\otimes0}$.

:::{prf:definition} Induced representations and vacuum vectors
:label: def-usp-induced

Let $\pi$ be a representation of $A$ on a Hilbert space $H$. The *induced representation* $\operatorname{Ind}\pi$ is the representation of $\mathcal{T}(\rho)$ on $\mathcal{F}\otimes H$ for which $S(u)$ acts as $x\mapsto u\otimes x$, and $C(a)$ acts as $\pi(a)$ on $\Omega\otimes H$ and as $\rho(a)\otimes1$ on $L^{\otimes n}\otimes H$ for $n\geq1$. The *vacuum space* of a representation $\sigma$ of $\mathcal{T}(\rho)$ on $K$ is

$$
V_\sigma=\{x\in K:\sigma(S(u))^*x=0\text{ for all }u\in L\}.
$$

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.wordToeplitzInduced`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/WordToeplitzInduction.lean#L65-L72); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.orthogonalIsometryVacuum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/OrthogonalIsometryWordVacuum.lean#L27-L28).
:::

The representation $\pi$ need not be faithful. The space $V_\sigma$ is closed, and it is enough to consider the vectors $u=e_k$. For an induced representation $V_{\operatorname{Ind}\pi}=\Omega\otimes H$, since the ranges of the operators $x\mapsto u\otimes x$ span a dense subspace of $\bigoplus_{n\geq1}L^{\otimes n}\otimes H$.

:::{prf:theorem} Intertwining operators, Section 9 of {cite}`LupiniDixmierSpectra2026`
:label: thm-usp-intertwiners

Let $\pi$ and $\sigma$ be representations of $A$ on $H$ and $K$. A bounded operator $T\colon\mathcal{F}\otimes H\to\mathcal{F}\otimes K$ satisfies $T\operatorname{Ind}\pi(x)=\operatorname{Ind}\sigma(x)T$ for all $x\in\mathcal{T}(\rho)$ if and only if $T=1\otimes R$ for a bounded operator $R\colon H\to K$ with $R\pi(a)=\sigma(a)R$ for all $a\in A$. In particular $\operatorname{Ind}\pi$ and $\operatorname{Ind}\sigma$ are unitarily equivalent if and only if $\pi$ and $\sigma$ are, and $\operatorname{Ind}\pi$ is irreducible if and only if $\pi$ is.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.wordToeplitzInduced_intertwiner_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/WordToeplitzInducedIntertwiner.lean#L36-L136); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Operator.wordToeplitzInduced_unitaryEquiv_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Operator/WordToeplitzInducedUnitary.lean#L34-L85); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.isIrreducibleRep_wordToeplitzInduced_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/WordToeplitzIrreducibility.lean#L90-L108).
:::

:::{prf:proof}

Let $T$ be an intertwining operator. It commutes with the action of $S(u)^*$, so it maps vacuum vectors to vacuum vectors, and there is a bounded operator $R$ with $T(\Omega\otimes h)=\Omega\otimes Rh$ for $h\in H$. Applying products of elements $S(u_i)$ we obtain

$$
T(u_1\otimes\cdots\otimes u_n\otimes h)=u_1\otimes\cdots\otimes u_n\otimes Rh .
$$

Hence $T=1\otimes R$. On the vacuum vectors $C(a)$ acts as $\pi(a)$ and $\sigma(a)$, so $R\pi(a)=\sigma(a)R$. Conversely, if $R$ satisfies this condition, then $1\otimes R$ commutes with the action of the elements $S(u)$, $S(u)^*$ and $C(a)$, which generate $\mathcal{T}(\rho)$.

The operator $1\otimes R$ is unitary if and only if $R$ is. A representation is irreducible if and only if $0$ and $1$ are the only projections among its intertwining operators, and $1\otimes R$ is a projection if and only if $R$ is.
:::

:::{prf:theorem} Representations with vacuum vectors, Section 9 of {cite}`LupiniDixmierSpectra2026`
:label: thm-usp-vacuum

Let $\sigma$ be an irreducible representation of $\mathcal{T}(\rho)$ on $K$.

- (a) If $V_\sigma\neq0$, then $V_\sigma$ is invariant under $\sigma(C(A))$, the representation $\pi_\sigma(a)=\sigma(C(a))|_{V_\sigma}$ of $A$ is irreducible, and $\sigma$ is unitarily equivalent to $\operatorname{Ind}\pi_\sigma$.

- (b) The representation $\sigma$ is unitarily equivalent to an induced representation if and only if $V_\sigma\neq0$. If $\sigma$ is unitarily equivalent to $\operatorname{Ind}\pi$, then $\pi_\sigma$ is unitarily equivalent to $\pi$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.fockSectorVacuumRepresentation_irreducible`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/FockSectorWordIdentification.lean#L157-L167); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.fockSector_exists_unitary_intertwining_induced`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/FockSectorWordIdentification.lean#L132-L138); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.fockSector_vacuum_ne_bot_of_induced`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/FockSectorWordIdentification.lean#L168-L185); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.fockGNSCode_nonzeroVacuum_iff_induced_up_to_equiv`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/FockGNSCompressionImage.lean#L138-L147); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.fockGNSCodeCompression_recovers_inducing_class`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/FockGNSCompressionImage.lean#L150-L157).
:::

:::{prf:proof}

(a) We omit $\sigma$ from the notation. Let $x\in V_\sigma$, $a\in A$ and $u\in L$. Then $S(u)^*C(a)x=(C(a^*)S(u))^*x=S(\rho(a^*)u)^*x=0$, so $C(a)x\in V_\sigma$. By the relations $S(u)^*S(v)=\langle v,u\rangle1$ and $S(u)^*V_\sigma=0$ there is an isometry $W\colon\mathcal{F}\otimes V_\sigma\to K$ with

$$
W(u_1\otimes\cdots\otimes u_n\otimes x)=S(u_1)\cdots S(u_n)x\qquad(n\geq0,\ u_i\in L,\ x\in V_\sigma).
$$

It satisfies $S(u)W=W\operatorname{Ind}\pi_\sigma(S(u))$, and $C(a)W=W\operatorname{Ind}\pi_\sigma(C(a))$ because $C(a)S(u_1)=S(\rho(a)u_1)$. The relations also show that the range of $W$ is invariant under the operators $S(u)^*$. So the range is a closed subspace that is invariant under $\mathcal{T}(\rho)$, and it is not $0$. As $\sigma$ is irreducible, $W$ is unitary, and $\sigma$ is equivalent to $\operatorname{Ind}\pi_\sigma$. By {prf:ref}`thm-usp-intertwiners` $\pi_\sigma$ is irreducible.

(b) A unitary operator that intertwines $\operatorname{Ind}\pi$ and $\sigma$ maps the vacuum space $\Omega\otimes H\neq0$ onto $V_\sigma$, and it intertwines the actions of $C(A)$ on these spaces, which are $\pi$ and $\pi_\sigma$. The rest is contained in (a).
:::

:::{prf:theorem} Embedding of the spectrum, Section 9 of {cite}`LupiniDixmierSpectra2026`
:label: thm-usp-embedding

There is a classwise Borel embedding of $\widehat{A}$ into the spectrum of $\mathcal{T}(\rho)$ that maps the class of $\pi$ to the class of $\operatorname{Ind}\pi$. Its image consists of the classes of the irreducible representations $\sigma$ with $V_\sigma\neq0$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nonempty_fockAlgebra_classwiseEmbedding`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/FockAlgebra.lean#L277-L295); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.measurable_fockGNSCodeInduction`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/FockGNSCodeInduction.lean#L132-L140); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.fockGNSCodeInduction_unitaryEquivalent_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/FockGNSCodeEquivalence.lean#L61-L73); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.measurableSet_fockSector_vacuum_ne_bot`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/FockSectorBorel.lean#L125-L137); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.measurable_fockSectorCompressionCodeMap`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/FockSectorCompressionCodeMap.lean#L186-L197); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.fockGNSInduction_compressionCodeMap_equivalent`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/FockGNSCompressionImage.lean#L90-L103).
:::

:::{prf:proof}

For every $d$ in $\{1,2,\ldots\}\cup\{\infty\}$ we fix a unitary operator from $\mathcal{F}\otimes H_d$ onto $H_\infty$. With these identifications $\operatorname{Ind}$ is a map from $\operatorname{Irr}(A)$ to $\operatorname{Irr}_\infty(\mathcal{T}(\rho))$. It is Borel: the action of $S(u)$ does not depend on $\pi$, and that of $C(a)$ on a fixed vector depends continuously on $\pi$. The same follows for products of generators, and the elements of $\mathcal{T}(\rho)$ are limits in norm of linear combinations of such products. By {prf:ref}`thm-usp-intertwiners` the map $\operatorname{Ind}$ is a reduction of unitary equivalence to unitary equivalence.

All irreducible representations $\sigma$ of $\mathcal{T}(\rho)$ have infinite dimension, since the $\sigma(S_k)$ are isometries with pairwise orthogonal ranges. The space $V_\sigma$ is the orthogonal complement of the sum of these ranges, so the projection $P_\sigma$ onto $V_\sigma$ is given by

$$
P_\sigma v=v-\sum_{k}\sigma(S_kS_k^*)v .
$$

Therefore $\sigma\mapsto P_\sigma v$ is Borel for every $v$. Let $(v_n)$ be a dense sequence in $H_\infty$. The set $\mathcal{V}$ of all $\sigma$ with $V_\sigma\neq0$ is Borel, since $V_\sigma\neq0$ if and only if $P_\sigma v_n\neq0$ for some $n$, and it is invariant under unitary equivalence. The Gram–Schmidt process for the sequence $(P_\sigma v_n)_n$, where vectors with residual $0$ are left out, gives an orthonormal basis of $V_\sigma$. The dimension $d$ of $V_\sigma$ and the matrix coefficients of $\pi_\sigma$ with respect to this basis are Borel functions of $\sigma$. If we identify $V_\sigma$ with $H_d$ by means of the basis, we obtain a Borel map $\sigma\mapsto\pi_\sigma$ from $\mathcal{V}$ to $\operatorname{Irr}(A)$. By {prf:ref}`thm-usp-vacuum` the class of $\operatorname{Ind}\pi_\sigma$ is that of $\sigma$, and the class of $\pi_\sigma$ for $\sigma=\operatorname{Ind}\pi$ is that of $\pi$. So the two maps induce inverse bijections between $\widehat{A}$ and the quotient of $\mathcal{V}$ by unitary equivalence.
:::

(sec-usp-universal)=
## The universal spectrum

:::{prf:theorem} Quotients of $C^*(F)$, Lemma 12.1 of {cite}`LupiniDixmierSpectra2026`
:label: thm-usp-free

For every separable C*-algebra $D$ there is a classwise Borel embedding of $\widehat{D}$ into the spectrum of $C^*(F)$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.spectrumBorelEmbeds_freeCStar`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/UniversalSimpleSpectrum.lean#L165-L173).
:::

:::{prf:proof}

Let $D\neq0$ be unital, and let $q\colon C^*(F)\to D$ be a surjective $*$-homomorphism as in {prf:ref}`thm-nex-universal`(c). The map $\pi\mapsto\pi\circ q$ from $\operatorname{Irr}(D)$ to $\operatorname{Irr}(C^*(F))$ is Borel. It preserves and reflects unitary equivalence, because $\pi$ and $\pi\circ q$ have the same range. Its image is the set of all $\sigma$ that vanish on a dense sequence of the kernel of $q$. This is a Borel set that is invariant under equivalence. The inverse map on the image is Borel, since $\pi(d)v=\sigma(b)v$ for $\sigma=\pi\circ q$ and any $b$ with $q(b)=d$.

If $D$ has no unit, then $\widehat{D}$ is by definition the spectrum of the unitisation of $D$ without the class of the character with kernel $D$. This class is a point of $\operatorname{Irr}_1$, so its complement is an invariant Borel set, and the first case applies to the unitisation. The spectrum of $D=0$ is empty.
:::

We now fix a representation $\rho$ of $C^*(F)$ on $\ell^2(\mathbb{N})$ as in {prf:ref}`thm-usp-essential`, so $\rho$ is faithful and $\rho(a)$ is compact only for $a=0$, and we write

$$
\mathcal{U}=\mathcal{T}(\rho).
$$

:::{prf:theorem} A universal simple spectrum, Theorem 12.2 of {cite}`LupiniDixmierSpectra2026`
:label: thm-usp-universal

The C*-algebra $\mathcal{U}$ has the following properties.

- (a) It is separable, unital, simple and purely infinite: for every $y\neq0$ in $\mathcal{U}$ there is $z\in\mathcal{U}$ with $z^*y^*yz=1$.

- (b) It is not exact, and it is not of type I.

- (c) There is a classwise Borel isomorphism between $\widehat{\mathcal{U}}$ and the spectrum of $C^*(F)$.

- (d) For every separable C*-algebra $D$ there is a classwise Borel embedding of $\widehat{D}$ into $\widehat{\mathcal{U}}$.

Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.UniversalSimpleAlgebra`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/UniversalSimpleSpectrum.lean#L199-L199); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.universalSimpleAlgebra_simple`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/UniversalSimpleSpectrum.lean#L202-L204); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.universalSimpleAlgebra_purelyInfinite`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/UniversalSimpleSpectrum.lean#L207-L210); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.universalSimpleAlgebra_not_exact`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/UniversalSimpleSpectrum.lean#L217-L218); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.universalSimpleAlgebra_not_isTypeI`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/UniversalSimpleSpectrum.lean#L213-L214); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.spectrumBorelEquiv_universalSimpleAlgebra`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/UniversalSimpleSpectrum.lean#L234-L236); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.spectrumBorelEmbeds_universalSimpleAlgebra`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/UniversalSimpleSpectrum.lean#L240-L244).
:::

:::{prf:proof}

Part (a) is {prf:ref}`thm-cre-compression`.

(b) The homomorphism $C\colon C^*(F)\to\mathcal{U}$ is injective by {prf:ref}`thm-cre-fock`, and $C^*(F)$ is not exact by {prf:ref}`thm-nex-free-groups`. So $\mathcal{U}$ is not exact by {prf:ref}`thm-usp-exact-subalgebras`. The algebra $\mathcal{U}$ contains isometries $S_1$ and $S_2$ with orthogonal ranges, so its dimension is infinite. Let $\sigma$ be an irreducible representation of $\mathcal{U}$ on $K$, for example that of a pure state. It is faithful because $\mathcal{U}$ is simple, and hence $K$ has infinite dimension and $\sigma(1)=1$ is not compact. The elements $a$ with $\sigma(a)$ compact form a closed ideal that does not contain $1$. By simplicity this ideal is $0$, so $\sigma(\mathcal{U})$ contains no compact operator except $0$. Thus $\mathcal{U}$ is not of type I.

(c) {prf:ref}`thm-usp-embedding` gives a classwise Borel embedding of the spectrum of $C^*(F)$ into $\widehat{\mathcal{U}}$, and {prf:ref}`thm-usp-free` for $D=\mathcal{U}$ gives one in the other direction. By {prf:ref}`lem-dsp-measurable-cantor-bernstein` the two spectra are classwise Borel isomorphic.

(d) Compose the embeddings of {prf:ref}`thm-usp-free` and {prf:ref}`thm-usp-embedding`.
:::

All irreducible representations of $\mathcal{U}$ are faithful, but their restrictions to $C(C^*(F))$ on the vacuum vectors can have any primitive ideal of $C^*(F)$ as a kernel. This is how the spectrum of a simple C*-algebra keeps the information on all ideals of $C^*(F)$.

(sec-usp-equivalent)=
## Equivalent forms of the question of Dixmier

Dixmier asked whether separable simple C*-algebras that are not of type I have isomorphic spectra; see [](#sec-dsp-solution). We write $Q_D$ for the spectrum of $D$ as a measurable space, without reference to lifts, and $Q_C\cong_{\mathrm{q}}Q_D$ if there is an isomorphism of measurable spaces. The algebra $\mathcal{U}$ is an upper bound for all spectra, and there is a lower bound as well.

:::{prf:theorem} The lower bound
:label: thm-usp-lower-bound

Let $D$ be a separable C*-algebra that is not of type I. There is a classwise Borel embedding of the spectrum of the CAR algebra $M_{2^\infty}$ into $\widehat{D}$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.spectrumBorelEmbeds_car`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/UniversalSimpleSpectrum.lean#L255-L261).
:::

:::{prf:proof}

By {prf:ref}`prop-dsp-gns-presentation` we may replace the spectra by the quotients of the spaces of pure states. {prf:ref}`thm-gdi-reduction` gives a continuous reduction $f$ of equivalence of pure states of $M_{2^\infty}$ to equivalence of pure states of $D$. By {prf:ref}`thm-ueq-glimm-kadison` the former relation is the orbit relation of a continuous action of the unitary group of $M_{2^\infty}$, a Polish group. It is Borel, so it is strongly idealistic. By {prf:ref}`thm-dsp-kechris-macdonald` the saturation of the image of $f$ is Borel, and the inverse of the map induced by $f$ has a Borel lift.
:::

:::{prf:theorem} Equivalent forms, Section 12 of {cite}`LupiniDixmierSpectra2026`
:label: thm-usp-equivalent

The following statements are equivalent.

- (a) $Q_C\cong_{\mathrm{q}}Q_D$ for all simple separable C*-algebras $C$ and $D$ that are not of type I.

- (b) $Q_C\cong_{\mathrm{q}}Q_D$ for all unital simple separable C*-algebras $C$ and $D$ that are not of type I.

- (c) $Q_C\cong_{\mathrm{q}}Q_D$ for all separable C*-algebras $C$ and $D$ that are not of type I.

- (d) $Q_{C^*(F)}\cong_{\mathrm{q}}Q_{M_{2^\infty}}$.

- (e) $Q_{\mathcal{U}}\cong_{\mathrm{q}}Q_{M_{2^\infty}}$.

- (f) There is a measurable embedding of $Q_{C^*(F)}$ into $Q_{M_{2^\infty}}$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.measurable_dixmier_tfae`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/UniversalSimpleSpectrum.lean#L281-L302); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.spectrumMeasurableEquiv_car_of_embeds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/UniversalSimpleSpectrum.lean#L265-L270).
:::

:::{prf:proof}

Clearly (c) implies (a), and (a) implies (b). The CAR algebra is unital, separable and simple by {prf:ref}`thm-tnn-matrix-limits`, and it has infinite dimension. As in the proof of {prf:ref}`thm-usp-universal`(b) it is not of type I. The algebra $\mathcal{U}$ has the same properties, so (b) implies (e). {prf:ref}`thm-usp-universal`(c) shows that (e) implies (d), and clearly (d) implies (f).

Assume (f), and let $D$ be separable and not of type I. By {prf:ref}`thm-usp-free` and (f) there is a measurable embedding of $Q_D$ into $Q_{M_{2^\infty}}$. By {prf:ref}`thm-usp-lower-bound` there is one of $Q_{M_{2^\infty}}$ into $Q_D$. {prf:ref}`lem-dsp-measurable-cantor-bernstein` yields $Q_D\cong_{\mathrm{q}}Q_{M_{2^\infty}}$. This is true for every $D$ as in (c), so (c) follows.
:::

:::{prf:remark} Status of the question
:label: rem-usp-status

The statements in {prf:ref}`thm-usp-equivalent` are true under the continuum hypothesis ({prf:ref}`thm-dsp-ch-spectra`). Lupini proved that they fail in the iterated Sacks model ({prf:ref}`thm-dsp-measurable-dixmier`), so they are not theorems of ZFC if ZFC is consistent. [](#sec-msr-spectra-reading) gives a proof of this and explains which parts of it are formalised. The answer is different for bijections with Borel lifts. By {prf:ref}`thm-dsp-borel-definable-separation` there are a simple separable unital C*-algebra $B$ and no Borel map that reduces equivalence of irreducible representations of $B$ to that of $M_{2^\infty}$. By {prf:ref}`thm-usp-universal`(d) there is then no such map for $\mathcal{U}$ or $C^*(F)$ either. In (f) it is not enough, for this proof, to have an injective measurable map: that its image is measurable and its inverse is measurable is used in {prf:ref}`lem-dsp-measurable-cantor-bernstein`.
:::

% formalisation-note
Every theorem of this entry is proved in Lean in the PaperFormalizer toolkit ([commit `9b008cc`](https://github.com/eulogica/PaperFormalizerToolkit/tree/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate), Lean 4.33.0 with Mathlib), in `EssentialRepresentation` of `Toolkit/Staging/CStarTensorNorms`, in the files on the word Toeplitz algebra of `Toolkit/Foundations/Operator`, and in `SubalgebraExactness`, `WordToeplitzIrreducibility`, `FockAlgebra`, `UniversalSimpleSpectrum` and the files on the Fock sector of `Papers/DixmierSpectra260926319v2/Certificate`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In Lean the algebra $\mathcal{U}$ is the C*-algebra generated by the operators $C(a)$ and $S_k$ on the Fock space, which is isomorphic to the universal algebra by {prf:ref}`thm-cre-fock`. Spectra are quotients of the spaces of pure states, which is the same by {prf:ref}`prop-dsp-gns-presentation`, and the embedding in {prf:ref}`thm-usp-embedding` is deduced there from the Borel reduction by means of {prf:ref}`thm-dsp-kechris-macdonald`; the Borel inverse on representations with vacuum vectors is a separate result. In {prf:ref}`thm-usp-equivalent` the C*-algebras range over a fixed universe, and in the assertion that $\mathcal{U}$ is not exact the exact sequences are taken in the next one.
