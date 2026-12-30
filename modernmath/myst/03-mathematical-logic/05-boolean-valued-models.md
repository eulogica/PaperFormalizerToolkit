---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-bvm-boolean-names)=
# Names over a complete Boolean algebra and countable models

Forcing constructs models of set theory in which given statements hold. In the approach of Scott, Solovay and Vopěnka one starts with a complete Boolean algebra $B$ and a class of names. Every formula on names has a value in $B$, and the axioms of ZFC have the value $1$ (Chapter 14 of {cite}`Jech2003`). The names modulo an ultrafilter on $B$ are therefore a model of ZFC.

This entry proves this theorem and derives a version for countable sets of names. The set of names can be chosen closed under countably many given operations, and the ultrafilter can be chosen such that it respects countably many given suprema. The operations and the suprema need not be definable in a ground model. This is convenient if the names come from a construction with continuous maps, as in [](#sec-srm-model). The last two sections describe the Boolean algebra of a preordered set of conditions and the names of subsets of $\omega$.

This entry contains:

- [](#sec-bvm-names): names, their equality and the maximum principle ({prf:ref}`lem-bvm-equality` and {prf:ref}`lem-bvm-maximum`);

- [](#sec-bvm-zfc): the axioms of ZFC ({prf:ref}`thm-bvm-zfc`);

- [](#sec-bvm-countable): countable models ({prf:ref}`thm-bvm-countable`);

- [](#sec-bvm-forcing): the algebra of a set of conditions ({prf:ref}`lem-bvm-forcing`);

- [](#sec-bvm-reals): names of subsets of $\omega$ ({prf:ref}`lem-bvm-reals`).

Throughout, $B$ is a complete Boolean algebra with the operations $\wedge$, $\vee$ and $\neg$, and $b\to c$ denotes $\neg b\vee c$. So $d\leq(b\to c)$ if and only if $d\wedge b\leq c$. We fix an inaccessible cardinal $\mu$ such that $B$ has rank less than $\mu$. All names have rank less than $\mu$, and the names form a set. With this convention we can speak about the truth of all formulas at the same time.

(sec-bvm-names)=
## Names

:::{prf:definition} Names, Chapter 14 of {cite}`Jech2003`
:label: def-bvm-name

A *name* is, by recursion, a set of pairs $(x,b)$ with a name $x$ and $b\in B$. For names $a$ and $c$ the values $[\![a=c]\!]$ and $[\![a\in c]\!]$ in $B$ are defined by recursion:

$$
\begin{aligned}
[\![a\in c]\!]&=\bigvee_{(y,b)\in c}b\wedge[\![a=y]\!],\\
[\![a=c]\!]&=\bigwedge_{(x,b)\in a}(b\to[\![x\in c]\!])\wedge\bigwedge_{(y,b)\in c}(b\to[\![y\in a]\!]).
\end{aligned}
$$

A function $f$ from the names to $B$ is *extensional* if $[\![a=c]\!]\wedge f(a)\leq f(c)$ for all names $a$ and $c$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNames.lean#L27-L28); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.eqV`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNames.lean#L49-L51); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.memV`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNames.lean#L54-L54); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.Extensional`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNames.lean#L155-L155).
:::

:::{prf:lemma}
:label: lem-bvm-equality

Let $a,c,d,x,y$ be names and $f$ an extensional function.

- (a) $[\![a=a]\!]=1$, $[\![a=c]\!]=[\![c=a]\!]$ and $[\![a=c]\!]\wedge[\![c=d]\!]\leq[\![a=d]\!]$.

- (b) $[\![x=y]\!]\wedge[\![x\in a]\!]\leq[\![y\in a]\!]$ and $[\![a=c]\!]\wedge[\![x\in a]\!]\leq[\![x\in c]\!]$.

- (c) $\bigvee_w[\![w\in a]\!]\wedge f(w)=\bigvee_{(x,b)\in a}b\wedge f(x)$ and $\bigwedge_w([\![w\in a]\!]\to f(w))=\bigwedge_{(x,b)\in a}(b\to f(x))$, where $w$ ranges over all names.

- (d) If $e\in B$ satisfies $e\wedge[\![w\in a]\!]=e\wedge[\![w\in c]\!]$ for all names $w$, then $e\leq[\![a=c]\!]$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.eqV_refl`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNames.lean#L62-L68); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.eqV_comm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNames.lean#L70-L76); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.eqV_trans`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNames.lean#L91-L131); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.eqV_inf_memV_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNames.lean#L134-L143); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.eqV_inf_memV_le'`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNames.lean#L146-L150); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.Extensional.iSup_inf`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNameZFC.lean#L53-L56); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.Extensional.iInf_himp`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNameZFC.lean#L37-L49); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.le_eqV_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNameZFC.lean#L59-L63).
:::

:::{prf:proof}

(a) If $[\![x=x]\!]=1$ for all $(x,b)\in a$, then $b\leq[\![x\in a]\!]$ for these pairs, and $[\![a=a]\!]=1$. So the first statement follows by induction. The second one is clear from the definition. We prove the third one by induction on $a$, for all $c$ and $d$. By definition $[\![a=c]\!]\wedge b\leq[\![x\in c]\!]$ for $(x,b)\in a$. Hence

$$
[\![a=c]\!]\wedge[\![c=d]\!]\wedge b\leq\bigvee_{(y,b')\in c}[\![c=d]\!]\wedge b'\wedge[\![x=y]\!]\leq\bigvee_{y}\bigvee_{(z,b'')\in d}b''\wedge[\![x=y]\!]\wedge[\![y=z]\!]\leq[\![x\in d]\!],
$$

where the last step is the induction hypothesis for $x$. In the same way, for $(z,b'')\in d$ the element $[\![a=c]\!]\wedge[\![c=d]\!]\wedge b''$ is at most the supremum of the elements $b\wedge[\![x=y]\!]\wedge[\![y=z]\!]$ with $(x,b)\in a$ and $(y,b')\in c$, and this is at most $[\![z\in a]\!]$.

(b) The first statement follows from (a) and the definition of $[\![x\in a]\!]$. For the second one we use $b\wedge[\![a=c]\!]\leq[\![y\in c]\!]$ for $(y,b)\in a$ and then the first one.

(c) If $(x,b)\in a$, then $b\leq[\![x\in a]\!]$ by (a). This is one inequality of the first equation. The other one follows from $[\![w=x]\!]\wedge f(w)\leq f(x)$. The second equation is the first one for $\neg f$. This function is extensional by the symmetry of the equality.

(d) For $(x,b)\in a$ we have $e\wedge b\leq e\wedge[\![x\in a]\!]\leq[\![x\in c]\!]$, and similarly with $a$ and $c$ exchanged.
:::

By (a) and (b) the names form a $B$-valued membership model in the sense of {prf:ref}`def-cst-boolean-valued`. So every formula $\varphi(v_1,\dots,v_n)$ of set theory has a value $[\![\varphi(a_1,\dots,a_n)]\!]\in B$ for names $a_1,\dots,a_n$, where the quantifiers range over all names. By induction on the formula, this value is an extensional function of every $a_i$.

:::{prf:lemma} Mixtures and the maximum principle, Chapter 14 of {cite}`Jech2003`
:label: lem-bvm-maximum

- (a) Let $(b_i)_{i\in I}$ be a family of pairwise disjoint elements of $B$ and $(x_i)_{i\in I}$ a family of names. There is a name $m$ with $b_i\leq[\![m=x_i]\!]$ for all $i$.

- (b) For every extensional function $f$ there is a name $m$ with $f(m)=\bigvee_af(a)$.

In particular the $B$-valued membership model of all names is full.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.exists_mixture`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNames.lean#L212-L229); Related declaration in the PaperFormalizer toolkit: [`Toolkit.Foundations.SetTheory.BooleanName.exists_disjoint_refinement`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNames.lean#L233-L255); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.Extensional.exists_eq_iSup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNames.lean#L269-L274).
:::

:::{prf:proof}

(a) Let $m$ be the set of all pairs $(y,b_i\wedge b)$ with $i\in I$ and $(y,b)\in x_i$. If $k\neq i$, then $b_i\wedge b_k\wedge b=0$. So $b_i\wedge b'\leq[\![y\in x_i]\!]$ for all $(y,b')\in m$. If $(y,b)\in x_i$, then $b_i\wedge b\leq[\![y\in m]\!]$.

(b) Choose names $x_i$ for $i\in I$ such that every value of $f$ is $f(x_i)$ for some $i$, and well-order $I$. The elements $b_i=f(x_i)\wedge\neg\bigvee_{j<i}f(x_j)$ are pairwise disjoint. By induction on $i$ we get $f(x_i)\leq\bigvee_jb_j$. Let $m$ be as in (a). Then $b_i\leq[\![m=x_i]\!]\wedge f(x_i)\leq f(m)$ for all $i$, and $\bigvee_af(a)=\bigvee_ib_i\leq f(m)$.
:::

(sec-bvm-zfc)=
## The axioms of ZFC

:::{prf:definition}
:label: def-bvm-quotient

Let $U$ be an ultrafilter on $B$ and $N$ a set of names. The structure $N/U$ consists of the classes of the equivalence relation $[\![a=c]\!]\in U$ on $N$, and the class of $a$ is a member of the class of $c$ if $[\![a\in c]\!]\in U$. The set $N$ *contains witnesses* if for each formula $\varphi(v_0,\dots,v_n)$ and all $a_1,\dots,a_n\in N$ there is $a_0\in N$ with $[\![\varphi(a_0,\dots,a_n)]\!]=\bigvee_a[\![\varphi(a,a_1,\dots,a_n)]\!]$, where $a$ ranges over all names.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.nameSetoid`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNameTruth.lean#L165-L170); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.nameModel`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNameTruth.lean#L173-L179); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.Witnessed`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNameTruth.lean#L117-L119).
:::

By {prf:ref}`lem-bvm-maximum` the set of all names contains witnesses.

:::{prf:theorem}
:label: thm-bvm-truth

Let $N$ contain witnesses, and let $U$ be an ultrafilter on $B$. For every formula $\varphi(v_1,\dots,v_n)$ and all $a_1,\dots,a_n\in N$ the formula is true for the classes of $a_1,\dots,a_n$ in $N/U$ if and only if $[\![\varphi(a_1,\dots,a_n)]\!]\in U$. The natural map from $N/U$ to the structure of all names modulo $U$ is an elementary embedding.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.extensional_formulaV`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNameTruth.lean#L98-L103); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.witnessed_univ`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNameTruth.lean#L122-L124); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.realizesBounded_nameModel_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNameTruth.lean#L207-L257); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.nameModelEmbedding`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNameTruth.lean#L261-L272).
:::

:::{prf:proof}

The first statement is proved by induction on $\varphi$ in the same way as {prf:ref}`thm-cst-boolean-truth`. In the step for the existential quantifier we take a witness in $N$. The second statement follows, because the value of $\varphi$ is the same in both cases.
:::

:::{prf:theorem} Scott, Solovay and Vopěnka, Theorem 14.24 of {cite}`Jech2003`
:label: thm-bvm-zfc

Let $N$ be a set of names that contains witnesses, and let $U$ be an ultrafilter on $B$. Then $N/U$ is a model of ZFC.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.satisfiesZFC_nameModel_univ`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNameZFC.lean#L477-L527); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.satisfiesZFC_nameModel`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNameZFC.lean#L531-L534).
:::

:::{prf:proof}

By {prf:ref}`thm-bvm-truth` it suffices to consider the set of all names, and to find for each axiom names such that the required statement has a value in $U$. Let $a$ and $c$ be names. Extensionality is {prf:ref}`lem-bvm-equality`(d). We use {prf:ref}`lem-bvm-equality`(c) for the values of formulas with a quantifier that is bounded by $a$.

*Pairs and unions.* The names $\{(a,1),(c,1)\}$ and $\{(y,b\wedge b'):(x,b)\in a,\,(y,b')\in x\}$ are as required.

*Power sets.* For a function $g\colon a\to B$ let $a_g=\{(x,g(x,b)\wedge b):(x,b)\in a\}$, and let $\mathcal{P}$ be the set of all pairs $(a_g,1)$. If $z$ is a name and $g(x,b)=[\![x\in z]\!]$, then $[\![z\subseteq a]\!]\leq[\![z=a_g]\!]$. So $[\![z\subseteq a]\!]=[\![z\in\mathcal{P}]\!]$.

*Infinity.* Let $\hat0=\emptyset$ and $\widehat{n+1}=\hat n\cup\{(\hat n,1)\}$. The name $\hat\omega=\{(\hat n,1):n\in\mathbb{N}\}$ contains the empty set, and it is closed under successors.

*Separation.* For a formula $\varphi(v)$ with names as parameters, $\{(x,b\wedge[\![\varphi(x)]\!]):(x,b)\in a\}$ is as required.

*Replacement.* Let $\varphi(v,w)$ be a formula with names as parameters, and let $e\in U$ be the value of the statement that for all $x\in a$ there is at most one $y$ with $\varphi(x,y)$. For $(x,b)\in a$ choose a name $y_x$ with $[\![\varphi(x,y_x)]\!]=[\![\exists y\,\varphi(x,y)]\!]$. Let $c$ consist of the pairs $(y_x,b\wedge[\![\varphi(x,y_x)]\!])$. For every name $y$ the value $[\![y\in c]\!]$ is at most $[\![\exists x\in a\;\varphi(x,y)]\!]$. Conversely, $e\wedge b\wedge[\![\varphi(x,y)]\!]\leq b\wedge[\![\varphi(x,y_x)]\!]\wedge[\![y=y_x]\!]\leq[\![y\in c]\!]$ for all $(x,b)\in a$.

*Foundation.* Let $m=[\![\exists x\in a\;(x\cap a=\emptyset)]\!]$. We show $[\![x\in a]\!]\leq m$ by induction on the name $x$. Let $e=[\![x\cap a=\emptyset]\!]$. Then $[\![x\in a]\!]\wedge e\leq m$. The element $\neg e$ is the supremum of all $b\wedge[\![y\in a]\!]$ with $(y,b)\in x$, so $\neg e\leq m$ by the induction hypothesis.

*Choice.* Let $F$ be a name of a set of nonempty sets. Let $(w_j)_{j\in J}$ be the family of all names $w$ with $(w,b)\in x$ for some $(x,b')\in F$ and $b\in B$, and well-order $J$. For a name $x$ let

$$
\lambda_j(x)=[\![w_j\in x]\!]\wedge\bigwedge_{k<j}\neg[\![w_k\in x]\!].
$$

This is the value of the statement that $w_j$ is the first of these names that belongs to $x$. The elements $\lambda_j(x)$ for $j\in J$ are pairwise disjoint, and their supremum is $\bigvee_j[\![w_j\in x]\!]$. By {prf:ref}`lem-bvm-equality`(c) the latter is at least $[\![x\in F]\!]\wedge[\![x\neq\emptyset]\!]$. Let $\langle x,w\rangle$ be the name of the ordered pair. Then $\{(\langle x,w_j\rangle,b\wedge\lambda_j(x)):(x,b)\in F,\,j\in J\}$ is a name of a choice function on $F$, since $\lambda_j$ is extensional.
:::

(sec-bvm-countable)=
## Countable models

:::{prf:lemma} Generic ultrafilters, {cite}`RasiowaSikorski1950`
:label: lem-bvm-generic

Let $S_0,S_1,\dots$ be subsets of $B$ and $b\in B$ with $b\neq0$. There is an ultrafilter $U$ on $B$ with $b\in U$ such that for all $n$, if $\bigvee S_n\in U$, then $S_n\cap U\neq\emptyset$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.exists_generic_ultrafilter`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNameCountable.lean#L65-L88).
:::

:::{prf:proof}

Let $b_0=b$. If $b_n\neq0$ is constructed and $b_n\wedge s\neq0$ for some $s\in S_n$, let $b_{n+1}=b_n\wedge s$. Otherwise $b_n\wedge\bigvee S_n=0$, and we let $b_{n+1}=b_n$. An ultrafilter that contains all $b_n$ is as required.
:::

:::{prf:theorem} Countable generic models
:label: thm-bvm-countable

Let $b\in B$ with $b\neq0$. For each $n\in\mathbb{N}$ let $o_n$ be a map from the finite sequences of names to the names, and let $S_n$ be a map from the finite sequences of names to the subsets of $B$. There are a countable set $N$ of names and an ultrafilter $U$ on $B$ with $b\in U$ such that

- (a) $N$ contains witnesses, so $N/U$ is a countable model of ZFC;

- (b) $N$ is closed under all operations $o_n$;

- (c) for all $n$ and all finite sequences $s$ in $N$, if $\bigvee S_n(s)\in U$, then $S_n(s)\cap U\neq\emptyset$.

Related declaration in the PaperFormalizer toolkit: [`Toolkit.Foundations.SetTheory.exists_countable_closed`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNameCountable.lean#L113-L139); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.exists_countable_generic`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNameCountable.lean#L149-L183).
:::

:::{prf:proof}

There are countably many formulas of set theory. For each formula $\varphi(v_0,\dots,v_n)$ choose an operation that maps $(a_1,\dots,a_n)$ to a name $a_0$ with the largest possible value $[\![\varphi(a_0,\dots,a_n)]\!]$. This is possible by {prf:ref}`lem-bvm-maximum`. There is a countable set $N$ that is closed under these operations and under all $o_n$. The family of all sets $S_n(s)$ with $n\in\mathbb{N}$ and a finite sequence $s$ in $N$ is countable, and {prf:ref}`lem-bvm-generic` gives $U$. By {prf:ref}`thm-bvm-zfc` the structure $N/U$ is a model of ZFC.
:::

(sec-bvm-forcing)=
## The algebra of a set of conditions

:::{prf:definition}
:label: def-bvm-forcing-algebra

Let $P$ be a preordered set. Its elements are called *conditions*, and $q$ is *stronger* than $p$ if $q\leq p$. A subset $b$ of $P$ is *regular* if for every $p\in P$ we have $p\in b$ if and only if for every $q\leq p$ there is $r\leq q$ with $r\in b$. Let $B(P)$ be the set of all regular subsets, ordered by inclusion. We write $p\Vdash b$, in words $p$ *forces* $b$, if $p\in b$. If $b=[\![\varphi]\!]$ is the value of a formula, we also say that $p$ forces $\varphi$. For $p\in P$ let $\overline{p}$ be the set of all $q\in P$ such that for every $r\leq q$ there is $s\leq r$ with $s\leq p$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.ForcingAlgebra`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/ForcingAlgebra.lean#L37-L37); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.ForcingAlgebra.Forces`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/ForcingAlgebra.lean#L44-L44); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.ForcingAlgebra.value`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/ForcingAlgebra.lean#L125-L125).
:::

:::{prf:lemma} Chapter 14 of {cite}`Jech2003`
:label: lem-bvm-forcing

Let $P$ be a preordered set.

- (a) $B(P)$ is a complete Boolean algebra. If $p\Vdash b$ and $q\leq p$, then $q\Vdash b$.

- (b) $p\Vdash\neg b$ if and only if no $q\leq p$ forces $b$. For a family $(b_i)$ we have $p\Vdash\bigwedge_ib_i$ if and only if $p\Vdash b_i$ for all $i$, and $p\Vdash\bigvee_ib_i$ if and only if for every $q\leq p$ there are $r\leq q$ and $i$ with $r\Vdash b_i$. Moreover, $p\Vdash(b\to c)$ if and only if every $q\leq p$ that forces $b$ also forces $c$.

- (c) $\overline{p}$ is the least element of $B(P)$ that is forced by $p$, and $\overline{p}\neq0$. If $b\neq0$, then some $p\in P$ forces $b$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.ForcingAlgebra.Forces.mono`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/ForcingAlgebra.lean#L49-L50); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.ForcingAlgebra.forces_compl_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/ForcingAlgebra.lean#L65-L66); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.ForcingAlgebra.forces_iInf_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/ForcingAlgebra.lean#L80-L86); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.ForcingAlgebra.forces_iSup_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/ForcingAlgebra.lean#L90-L103); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.ForcingAlgebra.forces_himp_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/ForcingAlgebra.lean#L110-L122); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.ForcingAlgebra.value_le_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/ForcingAlgebra.lean#L128-L129); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.ForcingAlgebra.value_ne_bot`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/ForcingAlgebra.lean#L146-L146); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.ForcingAlgebra.exists_forces`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/ForcingAlgebra.lean#L149-L151).
:::

:::{prf:proof}

Regular sets are closed under stronger conditions. The sets with this closure property are the open sets of a topology on $P$, and the regular ones are the regular open sets, that is, the interiors of closed sets. They form a complete Boolean algebra. The infimum of a family is the intersection, and the supremum is the interior of the closure of the union. The complement of $b$ is the interior of $P\setminus b$. This gives (a) and (b), and (c) follows directly from the definitions.
:::

(sec-bvm-reals)=
## Names of subsets of \texorpdfstring{$\omega$}{omega}

Let $\hat n$ and $\hat\omega$ be the names from the proof of {prf:ref}`thm-bvm-zfc`.

:::{prf:lemma}
:label: lem-bvm-reals

- (a) $[\![\hat m\in\hat n]\!]=1$ for $m<n$ and $[\![\hat m=\hat n]\!]=0$ for $m\neq n$. For every name $a$ we have $[\![a\in\hat\omega]\!]=\bigvee_n[\![a=\hat n]\!]$.

- (b) For $(b_n)\in B^{\mathbb{N}}$ let $a=\{(\hat n,b_n):n\in\mathbb{N}\}$. Then $[\![a\subseteq\hat\omega]\!]=1$ and $[\![\hat n\in a]\!]=b_n$ for all $n$.

- (c) Let $a$ and $c$ be names and $e\in B$ with $e\leq[\![a\subseteq\hat\omega]\!]\wedge[\![c\subseteq\hat\omega]\!]$ and $e\wedge[\![\hat n\in a]\!]=e\wedge[\![\hat n\in c]\!]$ for all $n$. Then $e\leq[\![a=c]\!]$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.memV_natN_of_lt`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNameReals.lean#L39-L47); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.eqV_natN_of_ne`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNameReals.lean#L50-L60); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.memV_omegaN`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNameZFC.lean#L176-L178); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.memV_natN_realN`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNameReals.lean#L70-L76); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.subV_realN`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNameReals.lean#L84-L87); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanName.le_eqV_of_forall_natN`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/BooleanNameReals.lean#L91-L111).
:::

:::{prf:proof}

(a) The first statement is clear, since $\hat n=\{(\hat k,1):k<n\}$. By induction on names $[\![a\in a]\!]=0$ for all $a$. Indeed, for $(x,b)\in a$ the element $b\wedge[\![a=x]\!]$ is at most $[\![x\in a]\!]\wedge[\![a=x]\!]\leq[\![x\in x]\!]$. For $m<n$ this gives $[\![\hat m=\hat n]\!]\leq[\![\hat m\in\hat m]\!]=0$. The last statement is the definition of $[\![a\in\hat\omega]\!]$.

(b) By (a) we have $[\![\hat n\in a]\!]=\bigvee_mb_m\wedge[\![\hat n=\hat m]\!]=b_n$, and $[\![a\subseteq\hat\omega]\!]=1$ by {prf:ref}`lem-bvm-equality`(c).

(c) For a name $w$ the element $e\wedge[\![w\in a]\!]$ is at most the supremum of $e\wedge[\![w=\hat n]\!]\wedge[\![\hat n\in a]\!]$ over all $n$, by (a). Hence it is at most $[\![w\in c]\!]$. The same holds with $a$ and $c$ exchanged. Now apply {prf:ref}`lem-bvm-equality`(d).
:::

If $U$ is an ultrafilter and $a$ is a name with $[\![a\subseteq\hat\omega]\!]\in U$, then the class of $a$ in $N/U$ describes the subset $a^U=\{n\in\mathbb{N}:[\![\hat n\in a]\!]\in U\}$ of $\mathbb{N}$. In general the model $N/U$ has nonstandard natural numbers. They are standard if $U$ respects the suprema $\bigvee_n[\![a=\hat n]\!]$ for all $a\in N$, and by {prf:ref}`thm-bvm-countable` this can be achieved for countable sets $N$.

% formalisation-note
Every theorem and lemma of this entry is proved in Lean in the PaperFormalizer toolkit ([commit `9b008cc`](https://github.com/eulogica/PaperFormalizerToolkit/tree/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory), Lean 4.33.0 with Mathlib), in the files `BooleanNames`, `BooleanNameTruth`, `BooleanNameZFC`, `BooleanNameCountable`, `BooleanNameReals` and `ForcingAlgebra` of `Toolkit/Foundations/SetTheory`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In Lean a name is a family of pairs and not a set. The algebra $B$ belongs to a universe of types, the names are formed over this universe, and they belong to the next one. This replaces the inaccessible cardinal. A formal proof that the Boolean-valued universe satisfies ZFC was given before by Han and van Doorn {cite}`HanVanDoorn2019` in Lean 3. The proof here is independent of it. It works for arbitrary ultrafilters and for countable sets of names.
