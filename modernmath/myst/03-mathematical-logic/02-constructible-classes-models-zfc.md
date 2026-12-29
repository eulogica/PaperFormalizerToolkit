---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-cst-constructible-classes)=
# Constructible classes and models of set theory

Gödel proved in 1939 that the continuum hypothesis cannot be refuted in ZFC, if ZFC is consistent {cite}`Godel1939`. His method is to pass from the universe of sets to the class $L$ of the constructible sets, where every set is definable from earlier ones. This entry presents a relative version of the construction, the class $L[a]$ of the sets constructible from a set $a$. It gives a proof that $L[a]$ satisfies ZFC and that $a$ can be chosen such that $L[a]$ satisfies the continuum hypothesis.

Around this construction the entry collects several facts on models of set theory that are used in descriptive set theory: recursion and rank in arbitrary models of ZF, two theorems on the real numbers without the axiom of choice, the upward absoluteness of $\mathbf{\Pi}^1_1$ statements, and the first steps in the theory of forcing with Boolean algebras. The general reference is Jech's book {cite}`Jech2003`.

This entry contains:

- [](#sec-cst-recursion): recursion, transitive sets and rank in models of ZF ({prf:ref}`thm-cst-recursion`, {prf:ref}`thm-cst-induction` and {prf:ref}`thm-cst-rank`);

- [](#sec-cst-reals): subsets of $\omega$ without the axiom of choice ({prf:ref}`thm-cst-reals-onto` and {prf:ref}`thm-cst-specker`);

- [](#sec-cst-constructible): the class $L[a]$ ({prf:ref}`thm-cst-reflection`, {prf:ref}`thm-cst-inner-model` and {prf:ref}`thm-cst-condensation`);

- [](#sec-cst-ch): the continuum hypothesis ({prf:ref}`thm-cst-ch` and {prf:ref}`cor-cst-countable-model`);

- [](#sec-cst-absoluteness): absoluteness ({prf:ref}`thm-cst-absoluteness`);

- [](#sec-cst-generic): generic filters and Boolean-valued models ({prf:ref}`thm-cst-rasiowa-sikorski`, {prf:ref}`thm-cst-boolean-truth` and {prf:ref}`thm-cst-corazza`).

(sec-cst-recursion)=
## Recursion in models of set theory

:::{prf:definition} Models of set theory
:label: def-cst-model

A *membership structure* is a set or class $M$ with a binary relation $\in^M$. It is a *model* of ZF or ZFC if it satisfies the axioms, including the schemes of Separation and Replacement for all formulas with parameters in $M$. A property of elements of $M$ is *definable* in $M$ if it is given by such a formula. A map *belongs* to $M$ if its graph is an element of $M$.

Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.ModelTheory.MembershipModel`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Helpers/MembershipModel.lean#L60-L62); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.ModelTheory.MembershipModel.SatisfiesZFC`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Helpers/ModelTheoryZF.lean#L79-L101); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.ModelZF.SatisfiesZF`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Foundations/SetTheory/ModelZF.lean#L21-L38); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.MembershipDefinability.Definable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Foundations/SetTheory/MembershipDefinability.lean#L35-L36).
:::

A model of ZF may be ill-founded from outside: there can be elements $x_0,x_1,\dots$ of $M$ with $x_{n+1}\in^Mx_n$ for all $n$. By the axiom of Foundation the sequence $(x_n)$ does not belong to $M$. In the next three theorems it is essential that well-foundedness is only required for the subsets that belong to $M$.

:::{prf:theorem} Recursion, Theorem 6.11 and Corollary 2.16 of {cite}`Jech2003`
:label: thm-cst-recursion

Let $M$ be a model of ZF, and let $P$ and $R$ be elements of $M$ such that $R$ is a relation on $P$ and every nonempty subset of $P$ that belongs to $M$ has an $R$-minimal element. Let $G$ be a definable operation that assigns to every pair $(x,S)$ of elements of $M$ an element $G(x,S)$ of $M$. There is exactly one map $F$ on $P$ that belongs to $M$ and satisfies

$$
F(x)=G\bigl(x,F|_{\{y\in P:y\mathrel{R}x\}}\bigr)\qquad\text{for all }x\in P.
$$

In particular, sequences indexed by an ordinal of $M$ can be defined in $M$ by recursion.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.MembershipRecursion.exists_recursion`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Foundations/SetTheory/MembershipRecursion.lean#L237-L335); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.MembershipRecursion.IsPartialSolution.agree`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Foundations/SetTheory/MembershipRecursion.lean#L207-L231); Formalised in part in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.jech2003_corollary_2_16_ordinal_sequence_recursion`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/JechOrdinalSequenceRecursion.lean#L42-L127).
:::

:::{prf:proof}

Call a subset $D$ of $P$ in $M$ *closed* if $y\mathrel{R}x$ and $x\in D$ imply $y\in D$. A *partial solution* is a map $F$ in $M$ on a closed set that satisfies the equation there. Two partial solutions agree on the intersection of their domains. Otherwise the set of all points where they differ would be a nonempty element of $M$. At an $R$-minimal element of it the equation gives the same value for both, a contradiction.

Let $D$ be the set of all $x\in P$ that are in the domain of a partial solution. It belongs to $M$ by Separation, and the common values on $D$ form a map $F$ in $M$ by Replacement. The set $D$ is closed, and $F$ is a partial solution. If $D\neq P$, let $x$ be an $R$-minimal element of $P\setminus D$. Then $F$ can be extended to $D\cup\{x\}$ by the equation, a contradiction. The last statement is the case where $P$ is an ordinal of $M$ and $R$ is the membership relation.
:::

:::{prf:theorem} Induction on membership, Theorem 6.4 of {cite}`Jech2003`
:label: thm-cst-induction

Let $M$ be a model of ZF. Every element of $M$ is contained in a transitive set of $M$. If a definable property holds for a set of $M$ whenever it holds for all its elements, then it holds for all sets of $M$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.MembershipRank.exists_isTransitive`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Foundations/SetTheory/MembershipRank.lean#L129-L179); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.MembershipRank.membership_induction`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Foundations/SetTheory/MembershipRank.lean#L190-L195).
:::

:::{prf:proof}

Given $a$, define a sequence in $M$ by $t_0=a$ and $t_{n+1}=\bigcup t_n$ for all natural numbers $n$ of $M$. The union of all $t_n$ is transitive and contains $a$. For the second statement suppose that the property fails for $x$, and let $t$ be a transitive set with $x\in t$. The set of all $y\in t$ for which it fails belongs to $M$. By Foundation it has an element $y$ that is disjoint from it. The property holds for all elements of $y$, so it holds for $y$, a contradiction.
:::

:::{prf:theorem} Rank, Lemma 6.3 of {cite}`Jech2003`
:label: thm-cst-rank

There is a formula $\rho(x,\alpha)$ without parameters such that in every model $M$ of ZF the following holds. For every $x$ there is exactly one $\alpha=\operatorname{rank}(x)$ with $\rho(x,\alpha)$. It is an ordinal of $M$, and

$$
\operatorname{rank}(x)=\{\gamma:\gamma\leq\operatorname{rank}(z)\text{ for some }z\in x\}.
$$

In particular $y\in x$ implies $\operatorname{rank}(y)\in\operatorname{rank}(x)$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.MembershipRank.uniformlyDefinable_isRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Foundations/SetTheory/MembershipRank.lean#L266-L278); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.MembershipRank.exists_isRank`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Foundations/SetTheory/MembershipRank.lean#L281-L313); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.MembershipRank.IsRank.unique`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Foundations/SetTheory/MembershipRank.lean#L342-L346); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.MembershipRank.IsRank.isOrdinal`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Foundations/SetTheory/MembershipRank.lean#L366-L379); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.MembershipRank.IsRank.mem_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Foundations/SetTheory/MembershipRank.lean#L350-L358); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.MembershipRank.IsRank.mem`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Foundations/SetTheory/MembershipRank.lean#L361-L363).
:::

:::{prf:proof}

Let $\rho(x,\alpha)$ say that there are a transitive set $t$ with $x\in t$ and a map $f$ on $t$ with $f(x)=\alpha$ and $f(y)=\bigcup\{f(z)\cup\{f(z)\}:z\in y\}$ for all $y\in t$. By {prf:ref}`thm-cst-recursion` there is such a map $f$ on every transitive set. By induction on membership, two such maps on transitive sets agree at the common points. So $\alpha$ is unique, and the values of $f$ satisfy the equation. By induction again, the values are ordinals, because a transitive set of ordinals is an ordinal.
:::

(sec-cst-reals)=
## Subsets of \texorpdfstring{$\omega$}{omega} without choice

In this subsection we work in ZF. A set is countable if it admits an injection into $\omega$, and $\omega_1$ is the least uncountable ordinal. The statements hold in every model of ZF.

:::{prf:theorem} Theorem 4.11 of {cite}`Halbeisen2012`
:label: thm-cst-reals-onto

There is a surjection of $\mathcal{P}(\omega)$ onto $\omega_1$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.halbeisen2012_theorem_4_11_reals_surject_omegaOne`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/ZFCountableCoverQuotientObstruction.lean#L109-L178).
:::

:::{prf:proof}

Fix a bijection $(i,k)\mapsto\langle i,k\rangle$ of $\omega\times\omega$ onto $\omega$. For $\alpha<\omega_1$ and an injection $f\colon\alpha\to\omega$ let

$$
x(\alpha,f)=\{\langle f(\beta),f(\gamma)\rangle:\beta\leq\gamma<\alpha\}.
$$

This subset of $\omega$ codes a well-order of $f(\alpha)$ that is isomorphic to $\alpha$, so it determines $\alpha$. We map $x(\alpha,f)$ to $\alpha$ and all other subsets of $\omega$ to $0$. Every $\alpha<\omega_1$ has an injection into $\omega$, so the map is surjective.
:::

:::{prf:theorem} Specker {cite}`Specker1957`, (Proposition 4.12 of {cite}`Halbeisen2012`)
:label: thm-cst-specker

If $\mathcal{P}(\omega)$ is the union of a sequence of countable sets, then there is no injection of $\omega_1$ into $\mathcal{P}(\omega)$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.halbeisen2012_proposition_4_12_specker`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/InternalSpeckerCountableCover.lean#L46-L104).
:::

:::{prf:proof}

Let $\mathcal{P}(\omega)=\bigcup_nA_n$ with countable sets $A_n$, and suppose that $f\colon\omega_1\to\mathcal{P}(\omega)$ is injective. For $x\subseteq\omega$ let $x_{(n)}=\{k:\langle n,k\rangle\in x\}$. The set $\{x_{(n)}:x\in A_n\}$ is countable. Since $\omega_1$ is not countable, there is a least $\alpha(n)<\omega_1$ such that $f(\alpha(n))$ is not in this set. Let $x$ be the set of all $\langle n,k\rangle$ with $k\in f(\alpha(n))$. Then $x_{(n)}=f(\alpha(n))$, so $x\notin A_n$ for every $n$, a contradiction.
:::

The proof does not choose injections of the sets $A_n$ into $\omega$ simultaneously. With the axiom of countable choice the hypothesis of the theorem is false, since a countable union of countable sets is countable.

:::{prf:corollary}
:label: cor-cst-large-quotient

Suppose that $\mathcal{P}(\omega)$ is the union of a sequence of countable sets. Then there are a set $Q$ and a surjection of $\mathcal{P}(\omega)$ onto $Q$, but no injection of $Q$ into $\mathcal{P}(\omega)$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.internalQuotientCardinalityObstruction_of_countableCover`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/ZFCountableCoverQuotientObstruction.lean#L184-L195).
:::

:::{prf:proof}

The set $Q=\omega_1$ has these properties by {prf:ref}`thm-cst-reals-onto` and {prf:ref}`thm-cst-specker`.
:::

(sec-cst-constructible)=
## The class \texorpdfstring{$L[a]$}{L[a]}

From now on we work in ZFC.

:::{prf:definition} Relative constructibility, (13.20) and (13.22) of {cite}`Jech2003`
:label: def-cst-constructible

Let $a$ and $s$ be sets. Then $\operatorname{Def}_a(s)$ is the set of all subsets of $s$ that are definable with parameters from $s$ in the structure $(s,\in,a\cap s)$, where $a\cap s$ is a unary predicate. The *hierarchy of the sets constructible from $a$* is given by

$$
L_0[a]=\emptyset,\qquad L_{\alpha+1}[a]=\operatorname{Def}_a(L_\alpha[a]),\qquad L_\lambda[a]=\bigcup_{\alpha<\lambda}L_\alpha[a]
$$

for limit ordinals $\lambda$, and $L[a]$ is the union of all $L_\alpha[a]$.

Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic.relativeDef`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/RelativeConstructibility.lean#L75-L76); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic.relativeStage`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/RelativeConstructibility.lean#L105-L108); Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic.relativeConstructibleClass`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/RelativeConstructibility.lean#L163-L164).
:::

By induction, the sets $L_\alpha[a]$ are transitive and increasing, and $L_\alpha[a]\in L_{\alpha+1}[a]$. So $L[a]$ is a transitive class.

:::{prf:theorem} Reflection principle, Chapter 12 of {cite}`Jech2003`
:label: thm-cst-reflection

Let $(S_\alpha)$ be an increasing sequence of sets, indexed by all ordinals, with $S_\lambda=\bigcup_{\alpha<\lambda}S_\alpha$ for limit ordinals $\lambda$, and let $W$ be the union of all $S_\alpha$. For every formula $\varphi(v_1,\dots,v_n)$ of set theory and every ordinal $\alpha_0$ there is $\alpha>\alpha_0$ such that $\varphi$ has the same truth value in $S_\alpha$ and in $W$ for all $v_1,\dots,v_n\in S_\alpha$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.Reflection.exists_reflecting_stage`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/ReflectionPrinciple.lean#L154-L164).
:::

:::{prf:proof}

We show by induction on $\varphi$ that there is a function $f$ on the ordinals such that every $\alpha\neq0$ with $f(\beta)<\alpha$ for all $\beta<\alpha$ has the required property. There are arbitrarily large ordinals $\alpha$ that are closed under $f$ in this sense, for instance suprema of strictly increasing sequences with $\alpha_{n+1}\geq\sup_{\beta\leq\alpha_n}f(\beta)$. The connectives are clear, since we may take the maximum of two functions. Let $\varphi$ be $\exists y\,\psi(y,v)$, and let $g$ be a function for $\psi$. By Replacement there is a function $h$ such that for all $\beta$ and all tuples $v$ from $S_\beta$, if some $y\in W$ satisfies $\psi(y,v)$ in $W$, then some $y\in S_{h(\beta)}$ does. Let $f(\beta)$ be the maximum of $g(\beta)$, $h(\beta)$ and $\beta+1$. If $\alpha$ is closed under $f$, then $\alpha$ is a limit ordinal, so every tuple $v$ from $S_\alpha$ is in $S_\beta$ for some $\beta<\alpha$, and a witness $y$ can be found in $S_{h(\beta)}\subseteq S_\alpha$.
:::

:::{prf:theorem} Theorem 13.22(i) and Lemma 13.23 of {cite}`Jech2003`
:label: thm-cst-inner-model

Let $a$ be a set. The class $L[a]$ contains all ordinals and is a model of ZFC. Moreover $a\cap L[a]$ is an element of $L[a]$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic.jech_theorem_13_22_i_relative_inner_model`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/PublishedRelativeConstructibility.lean#L24-L28); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic.jech_lemma_13_23_oracle_inter_mem`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/PublishedRelativeConstructibility.lean#L33-L35).
:::

:::{prf:proof}

*Axioms of ZF.* By Replacement every subset of $L[a]$ is contained in some $L_\alpha[a]$. In particular $a\cap L[a]=a\cap L_\alpha[a]$ for some $\alpha$, and this is an element of $L_{\alpha+1}[a]$. By induction, the ordinals in $L_\alpha[a]$ are exactly those less than $\alpha$, and they form a definable subset, so $\alpha\in L_{\alpha+1}[a]$.

For Separation let $A\in L[a]$ and let $\varphi$ be a formula with parameters in $L[a]$. By {prf:ref}`thm-cst-reflection` there is $\alpha$ such that $A$ and the parameters are in $L_\alpha[a]$ and $\varphi$ has the same meaning in $L_\alpha[a]$ and in $L[a]$. So the set of all $x\in A$ that satisfy $\varphi$ in $L[a]$ is a definable subset of $L_\alpha[a]$. Extensionality and Foundation hold in every transitive class, and $\omega\in L[a]$. For Pairing, Union, Power Set and Replacement the required set is a subset of $L[a]$, so it is contained in an element $L_\alpha[a]$ of $L[a]$, from which it is obtained by Separation in $L[a]$.

*Choice.* We define well-orders of the sets $L_\alpha[a]$ by recursion. A well-order of $L_\alpha[a]$ induces a well-order of the finite sequences in $L_\alpha[a]$, first by length and then lexicographically. This gives a well-order of the pairs that consist of the number of a formula and a finite sequence of parameters. Every element of $\operatorname{Def}_a(L_\alpha[a])$ has a least code among these pairs. We put $x$ before $x'$ if $x$ is definable over an earlier stage than $x'$, or if both are definable over the same stage for the first time and the least code of $x$ is smaller than that of $x'$.

These definitions can be carried out in $L[a]$. The natural numbers and the finite sequences of $L[a]$ are the true ones. The truth of formulas in a structure $(s,\in,a\cap s)$ is defined by recursion on their numbers. So the relation $x\in\operatorname{Def}_a(s)$ is definable in $L[a]$. By {prf:ref}`thm-cst-recursion`, applied in the model $L[a]$ of ZF, the hierarchy up to every ordinal belongs to $L[a]$, and so do the well-orders. Hence every element of $L[a]$ has a well-order in $L[a]$, which gives choice functions.
:::

For a set $N$ and a set $x$ let $\pi_N(x)=\{\pi_N(y):y\in x\cap N\}$, the *transitive collapse*. The next theorem is a form of Gödel's condensation lemma.

:::{prf:definition} Condensing sets
:label: def-cst-condensing

Let $a$ be a set. We call a set $N$ *condensing* for $a$ if

- (i) every nonempty $x\in N$ has an element in $N$, and $x\cap N\neq y\cap N$ for all $x,y\in N$ with $x\neq y$;

- (ii) if $\alpha\in N$ is an ordinal, then every subset of $L_\alpha[a]$ that is definable in $(L_\alpha[a],\in,a\cap L_\alpha[a])$ with parameters in $N$ is an element of $N$;

- (iii) if $x\in N\cap L[a]$ and $\alpha$ is the least ordinal with $x\in\operatorname{Def}_a(L_\alpha[a])$, then $\alpha\in N$ and $x$ is definable in this structure with parameters in $N$.

Defined in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic.IsCondensing`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/ConstructibleCondensation.lean#L153-L163).
:::

:::{prf:theorem} Condensation
:label: thm-cst-condensation

Let $a$ be a set.

- (a) Let $N$ be condensing for $a$ and $\pi=\pi_N$. Then $\pi$ is injective on $N$, and $\pi(x)\in\pi(y)$ if and only if $x\in y$ for $x,y\in N$. For every ordinal $\alpha$ the set $\pi(\alpha)$ is an ordinal, countable if $N$ is countable, and
$$
\pi(N\cap L_\alpha[a])=L_{\pi(\alpha)}[\pi(a)].
$$

- (b) Every countable set is contained in a countable set $N$ that is condensing for $a$ and contains the elements of its countable elements. For such $N$ we have $\pi_N(x)=x$ for all hereditarily countable $x\in N$. In addition, $N$ can be chosen closed under a given map $R$ that assigns a countable set to every set, in the sense that $R(x)\subseteq N$ for $x\in N$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic.IsCondensing.setCollapse_injOn`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/ConstructibleCondensation.lean#L260-L270); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic.IsCondensing.setCollapse_mem_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/ConstructibleCondensation.lean#L274-L278); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic.isOrdinal_setCollapse`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/ConstructibleCondensation.lean#L281-L290); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic.ordinalCollapse_lt_omega_one`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/ConstructibleCondensation.lean#L312-L321); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic.IsCondensing.mem_relativeStage_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/ConstructibleCondensation.lean#L411-L433); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic.exists_isCondensing`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/ConstructibleCondensation.lean#L183-L253); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic.setCollapse_eq_self`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/ConstructibleCondensation.lean#L437-L447).
:::

:::{prf:proof}

*(a)* The injectivity follows from (i) by induction on membership, and it implies the second statement. The set $\pi(\alpha)$ is a transitive set of ordinals, and it is the image of $\alpha\cap N$. We prove the formula by induction on $\alpha$. Let $\gamma\in N\cap\alpha$ and $\delta=\pi(\gamma)$, so $\pi(N\cap L_\gamma[a])=L_\delta[\pi(a)]$. The inverse of $\pi$ is an embedding $j$ of the structure $(L_\delta[\pi(a)],\in,\pi(a))$ into $(L_\gamma[a],\in,a)$. It is an elementary embedding by the criterion of Tarski and Vaught: if $\exists z\,\psi(z,j(v))$ is true in $L_\gamma[a]$, then the set of all such $z$ is a nonempty element of $N$ by (ii), so it has an element in $N$ by (i). Therefore $\pi$ maps the subset of $L_\gamma[a]$ defined by a formula $\varphi$ with parameters $p_i\in N$ to the subset of $L_\delta[\pi(a)]$ defined by $\varphi$ with the parameters $\pi(p_i)$.

The elements of $L_{\pi(\alpha)}[\pi(a)]$ are the sets that are definable over $L_\delta[\pi(a)]$ for some $\delta<\pi(\alpha)$, that is, for $\delta=\pi(\gamma)$ with $\gamma\in N\cap\alpha$. By (ii) they are images of elements of $N\cap L_\alpha[a]$. Conversely, by (iii) every element of $N\cap L_\alpha[a]$ is definable over $L_\gamma[a]$ for some $\gamma\in N\cap\alpha$ with parameters in $N$, so its image is in $L_{\pi(\alpha)}[\pi(a)]$.

*(b)* Each of the required closure conditions assigns countably many sets to a finite sequence of elements of $N$; here we choose elements of nonempty sets, elements that distinguish two sets, and parameters of definitions. Starting with the given set, we add these sets countably many times. The second statement follows by induction on membership.
:::

(sec-cst-ch)=
## The continuum hypothesis

A model of ZFC *satisfies the continuum hypothesis* if it contains a bijection between its set $\mathcal{P}(\omega)$ and its ordinal $\omega_1$. Gödel proved that this is true in $L=L[\emptyset]$. We give a variant of his argument for a class $L[a]$, where the set $a$ is a list of the subsets of $\omega$ in $L[a]$. This makes it unnecessary to compare the ordinals $\omega_1$ of two models.

:::{prf:lemma}
:label: lem-cst-countable-stages

Let $b_\beta$ be a hereditarily countable set for every $\beta<\omega_1$. Let $a_\delta=\bigcup_{\beta<\delta}b_\beta$ for $\delta\leq\omega_1$, and $a=a_{\omega_1}$. Every hereditarily countable element of $L[a]$ belongs to $L_\xi[a_\delta]$ for some countable ordinals $\xi$ and $\delta$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic.exists_mem_countable_stage`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/ConstructibleRealEnumeration.lean#L63-L106).
:::

:::{prf:proof}

Let $x$ be such an element. By {prf:ref}`thm-cst-condensation` there is a countable condensing set $N$ with $x\in N$ that contains the elements of its countable elements, such that $b_\beta\subseteq N$ for $\beta\in N\cap\omega_1$ and such that for every $y\in N\cap a$ the least $\beta$ with $y\in b_\beta$ is in $N$. Then $N\cap\omega_1$ is a countable ordinal $\delta$, and $a\cap N=a_\delta$. As $\pi_N$ is the identity on the hereditarily countable elements of $N$, we get $\pi_N(a)=a_\delta$. Let $x\in L_\alpha[a]$ and $\xi=\pi_N(\alpha)$. Then $x=\pi_N(x)\in L_\xi[a_\delta]$.
:::

:::{prf:lemma}
:label: lem-cst-list

There are injections $g_\beta\colon\beta\to\omega$ for $\beta<\omega_1$ and an injective sequence $(r_\beta)_{\beta<\omega_1}$ of subsets of $\omega$ such that for the set

$$
a=\{(\beta,\gamma,g_\beta(\gamma)):\gamma<\beta<\omega_1\}\cup\{(\beta,\beta,n):\beta<\omega_1,\ n\in r_\beta\}
$$

every subset of $\omega$ that belongs to $L[a]$ is one of the sets $r_\beta$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic.exists_real_enumeration`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/ConstructibleRealEnumeration.lean#L334-L369).
:::

:::{prf:proof}

Choose the maps $g_\beta$. For a sequence $(r_\beta)$ let $b_\beta$ be the countable set of all elements of $a$ with the first entry $\beta$, and let $a_\delta$ be as in {prf:ref}`lem-cst-countable-stages`. Let $C_\beta$ be the set of all subsets of $\omega$ that belong to $L_\xi[a_\delta]$ for some $\xi,\delta\leq\beta$. It is countable, because a set $L_\xi[a_\delta]$ with countable $\xi$ is countable, and it depends only on the sets $r_\gamma$ with $\gamma<\beta$. So we can define the sequence by recursion. Every ordinal $\eta<\omega_1$ is $\omega\beta+n$ with $\beta\leq\eta$ and $n<\omega$. We let $r_\eta$ be the $n$-th element of $C_\beta$ in a fixed enumeration if there is such an element and it is not among the sets $r_\gamma$ with $\gamma<\eta$. Otherwise we let $r_\eta$ be any subset of $\omega$ that is not among them. The sequence is injective, and it contains all elements of all sets $C_\beta$. By {prf:ref}`lem-cst-countable-stages` every subset of $\omega$ in $L[a]$ is in some $C_\beta$.
:::

:::{prf:theorem}
:label: thm-cst-ch

There is a set $a$ such that $L[a]$ satisfies ZFC and the continuum hypothesis.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic.exists_constructibleModel_CH`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/ConstructibleCH.lean#L381-L384).
:::

:::{prf:proof}

Let $a$ be the set of {prf:ref}`lem-cst-list`. The entries of $a$ are in $L[a]$, so $a\in L[a]$ by {prf:ref}`thm-cst-inner-model`. For $\beta<\omega_1$ the injection $g_\beta$ belongs to $L[a]$, so $\beta$ is countable in $L[a]$. The ordinal $\omega_1$ is not countable in $L[a]$, because it is not countable at all. So $\omega_1$ is the first uncountable ordinal of $L[a]$. Every $r_\beta$ is definable from $a$ and $\beta$, so it belongs to $L[a]$. By the choice of $a$ these are all subsets of $\omega$ in $L[a]$. The bijection $r_\beta\mapsto\beta$ is definable from $a$, and it belongs to $L[a]$ by Replacement.
:::

:::{prf:proposition}
:label: prop-cst-elementary

A membership structure that has an elementary embedding into a model of ZFC is a model of ZFC. If the larger model satisfies the continuum hypothesis, then so does the smaller one. Every infinite membership structure has a countable elementary substructure.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.satisfiesZFC_of_elementaryEmbedding`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/ZFCElementarySubmodel.lean#L180-L196); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.satisfiesInternalCH_of_elementaryEmbedding`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/ZFCElementarySubmodel.lean#L199-L206); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.exists_countable_elementaryEmbedding`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/ZFCElementarySubmodel.lean#L214-L242).
:::

:::{prf:proof}

The axioms of ZFC, the instances of Separation and Replacement and the continuum hypothesis are expressed by sentences of the language of set theory. This gives the first two statements. The third one is the downward Löwenheim–Skolem theorem.
:::

:::{prf:corollary}
:label: cor-cst-countable-model

Let $\kappa$ be an inaccessible cardinal. There is a countable model of ZFC that satisfies the continuum hypothesis.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.exists_countable_zfcModel_internalCH`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/GodelConsistencyCH.lean#L30-L43).
:::

:::{prf:proof}

The set $V_\kappa$ of all sets of rank less than $\kappa$ is a model of ZFC. By {prf:ref}`thm-cst-ch`, applied in $V_\kappa$, there is $a\in V_\kappa$ such that $L_\kappa[a]$ satisfies ZFC and the continuum hypothesis. It has a countable elementary substructure by {prf:ref}`prop-cst-elementary`.
:::

:::{prf:remark} Relative consistency, {cite}`Godel1939`
:label: rem-cst-goedel

Gödel's theorem on consistency needs no inaccessible cardinal: if ZFC is consistent, then so is ZFC with the continuum hypothesis. Indeed, a contradiction derived from ZFC and the continuum hypothesis uses finitely many axioms. ZFC proves that these are true in $L[a]$ for a suitable set $a$, so ZFC itself is inconsistent. This statement about formal proofs is not formalised.
:::

(sec-cst-absoluteness)=
## Absoluteness

:::{prf:theorem} Upward absoluteness, Theorem 13.15 of {cite}`Kanamori2003`
:label: thm-cst-absoluteness

Let $M$ be a transitive set or class with $\omega\in M$ that is a model of ZF. Let $\varphi(b,c_1,\dots,c_k)$ be a formula of arithmetic, with quantifiers over natural numbers only, in the function variables $b,c_1,\dots,c_k$, and let $c_1,\dots,c_k\in\omega^\omega\cap M$. If $\varphi(b,c_1,\dots,c_k)$ holds for all $b\in\omega^\omega\cap M$, then it holds for all $b\in\omega^\omega$. Equivalently, if some $b\in\omega^\omega$ satisfies the formula, then some $b\in\omega^\omega\cap M$ does.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic.holds_of_forall_containedBaire`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/OmegaModelAbsoluteness.lean#L153-L196); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic.exists_containedBaire_of_exists_arithmetic`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Papers/DixmierSpectra260926319v2/Certificate/BorelCodeAnalyticDownwardAbsoluteness.lean#L22-L43).
:::

:::{prf:proof}

Since the negation of an arithmetical formula is arithmetical, it suffices to prove the second form. Let $b$ satisfy $\varphi$. We add to $b$ finitely many functions on $\omega$: the values of the terms that occur in $\varphi$, the truth values of the subformulas at all tuples of numbers, and for every subformula that begins with a universal quantifier a function that gives a counterexample where it is false. That these functions have the required meaning and that $\varphi$ is true can be expressed by finitely many *local* conditions. Such a condition states for all $n\in\omega$ a relation, definable in $M$ from the parameters, between $n$ and the values of the functions at three numbers computed from $n$. We code all these functions by one function $w\in\omega^\omega$.

Let $T$ be the set of all finite sequences of natural numbers that satisfy the conditions as far as they are defined. It belongs to $M$ and contains all restrictions $w|n$. Suppose that every nonempty subset of $T$ in $M$ has a maximal element for the order by extension. By {prf:ref}`thm-cst-recursion` and {prf:ref}`thm-cst-rank` there is a map $f$ in $M$ on $T$ such that $f(s')\in f(s)$ if $s'$ is a proper extension of $s$. Then $f(w|(n+1))\in f(w|n)$ for all $n$. This is impossible, because the membership relation of $M$ is the true one.

So there is a nonempty set $D\subseteq T$ in $M$ without a maximal element. In $M$ we define a function $w'$ by recursion. Let $w'(n)$ be the least $k$ such that some element of $D$ extends the sequence $w'(0),\dots,w'(n-1),k$. Every finite restriction of $w'$ is contained in an element of $T$. So the functions coded by $w'$ satisfy the conditions, and the first of them is an element of $\omega^\omega\cap M$ that satisfies $\varphi$.
:::

By {prf:ref}`thm-cst-inner-model` the theorem applies to the classes $L[a]$. The general theorem of Shoenfield, for formulas with one more quantifier over functions, needs a model that contains all countable ordinals.

(sec-cst-generic)=
## Generic filters and Boolean-valued models

:::{prf:theorem} Rasiowa–Sikorski {cite}`RasiowaSikorski1950`, (Lemma 14.4 of {cite}`Jech2003`)
:label: thm-cst-rasiowa-sikorski

Let $P$ be a partially ordered set, $p\in P$, and let $D_n\subseteq P$ for $n\in\mathbb{N}$ be dense, which means that for every $q\in P$ there is $d\in D_n$ with $d\leq q$. There is a filter $G\subseteq P$ with $p\in G$ and $G\cap D_n\neq\emptyset$ for all $n$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.CountableGenericFilter.jech_ch14_lemma14_4_countable_dense_sets`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Foundations/SetTheory/CountableGenericFilter.lean#L33-L45).
:::

:::{prf:proof}

Let $p_0=p$ and choose $p_{n+1}\in D_n$ with $p_{n+1}\leq p_n$. The set of all $q$ with $q\geq p_n$ for some $n$ is a filter with the required properties.
:::

:::{prf:definition} Boolean-valued models, (14.9) of {cite}`Jech2003`
:label: def-cst-boolean-valued

Let $B$ be a complete Boolean algebra. A *$B$-valued membership model* is a class $A$ with two functions that assign to $x,y\in A$ elements $[\![x=y]\!]$ and $[\![x\in y]\!]$ of $B$ such that

- (i) $[\![x=x]\!]=1$, $[\![x=y]\!]=[\![y=x]\!]$ and $[\![x=y]\!]\wedge[\![y=z]\!]\leq[\![x=z]\!]$;

- (ii) $[\![x\in y]\!]\wedge[\![v=x]\!]\wedge[\![w=y]\!]\leq[\![v\in w]\!]$.

The values are extended to all formulas with the Boolean operations for the connectives and with $[\![\forall x\,\varphi(x)]\!]=\bigwedge_{x\in A}[\![\varphi(x)]\!]$ and $[\![\exists x\,\varphi(x)]\!]=\bigvee_{x\in A}[\![\varphi(x)]\!]$. The model is *full* if for every formula $\varphi(x)$ with parameters in $A$ there is $x_0\in A$ with $[\![\varphi(x_0)]\!]=[\![\exists x\,\varphi(x)]\!]$. If $U$ is an ultrafilter on $B$, then the *quotient* $A/U$ is the set of the classes of the equivalence relation $[\![x=y]\!]\in U$, and the class of $x$ is a member of the class of $y$ if $[\![x\in y]\!]\in U$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanValuedTruth.BooleanValuedMembership`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Foundations/SetTheory/BooleanValuedTruth.lean#L62-L69); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanValuedTruth.BooleanValuedMembership.formulaValue`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Foundations/SetTheory/BooleanValuedTruth.lean#L100-L106); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanValuedTruth.BooleanValuedMembership.IsFull`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Foundations/SetTheory/BooleanValuedTruth.lean#L109-L113); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanValuedTruth.BooleanValuedMembership.quotientRealizes`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Foundations/SetTheory/BooleanValuedTruth.lean#L158-L163).
:::

:::{prf:theorem} Lemma 14.14 of {cite}`Jech2003`
:label: thm-cst-boolean-truth

Let $A$ be a full $B$-valued membership model and $U$ an ultrafilter on $B$. For every formula $\varphi(v_1,\dots,v_n)$ and all $x_1,\dots,x_n\in A$ the formula is true for the classes of $x_1,\dots,x_n$ in $A/U$ if and only if $[\![\varphi(x_1,\dots,x_n)]\!]\in U$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.BooleanValuedTruth.BooleanValuedMembership.quotientRealizes_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Foundations/SetTheory/BooleanValuedTruth.lean#L206-L251).
:::

:::{prf:proof}

We use induction on $\varphi$. For atomic formulas this is the definition, and for the connectives it follows from the properties of an ultrafilter. Let $\varphi$ be $\exists y\,\psi(y)$. If $[\![\varphi]\!]\in U$, let $y_0\in A$ with $[\![\psi(y_0)]\!]=[\![\varphi]\!]$. Then $\psi$ is true for the class of $y_0$. Conversely, if $\psi$ is true for the class of $y$, then $[\![\psi(y)]\!]\in U$, and $[\![\psi(y)]\!]\leq[\![\varphi]\!]$.
:::

Note that the ultrafilter is not required to preserve infinite suprema. For a generic ultrafilter the quotient is the generic extension. In this case genericity can be stated in two ways, also for ill-founded models.

:::{prf:theorem} Corazza, Section 3, Proposition 11 of {cite}`Corazza2007`
:label: thm-cst-corazza

Let $M$ be a model of ZFC, $B$ a Boolean algebra in $M$ such that every subset of $B$ in $M$ has a supremum, and $U$ an ultrafilter on $B$ that need not belong to $M$. The following are equivalent.

- (a) If $X\subseteq B$ belongs to $M$ and $\bigvee X\in U$, then $X\cap U\neq\emptyset$.

- (b) If $D\subseteq B\setminus\{0\}$ belongs to $M$ and is dense in $B\setminus\{0\}$, then $D\cap U\neq\emptyset$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.CorazzaForcing.corazza_ch3_proposition11`](https://github.com/eulogica/PaperFormalizerToolkit/blob/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Foundations/SetTheory/CorazzaForcing.lean#L1666-L1720).
:::

:::{prf:proof}

Suppose (a), and let $D$ be as in (b). If $t$ is an upper bound of $D$ with $t\neq1$, then there is $d\in D$ below the complement of $t$, so $d=d\wedge t=0$, a contradiction. So $\bigvee D=1\in U$, and $D\cap U\neq\emptyset$.

Suppose (b), and let $X$ be as in (a), with $s=\bigvee X\in U$. Let $D$ be the set of all $b\neq0$ such that $b\leq\neg s$ or $b\leq x$ for some $x\in X$. It belongs to $M$. It is dense: if $b\not\leq\neg s$, then $b\wedge x\neq0$ for some $x\in X$, since otherwise $\neg b$ would be an upper bound of $X$. Let $b\in D\cap U$. As $s\in U$, we cannot have $b\leq\neg s$. So $b\leq x$ for some $x\in X$, and $x\in U$.
:::

% formalisation-note
Every theorem, lemma, proposition and corollary of this entry is proved in Lean in the PaperFormalizer toolkit ([commit `7d13ce2`](https://github.com/eulogica/PaperFormalizerToolkit/tree/7d13ce2f25ae686d6bb63f4c465cd36243aa3b58/Toolkit/Foundations/SetTheory), Lean 4.33.0 with Mathlib), in the files `MembershipRecursion`, `MembershipRank`, `BooleanValuedTruth`, `CountableGenericFilter` and `CorazzaForcing` of `Toolkit/Foundations/SetTheory` and, for the other results, in the folder `Papers/DixmierSpectra260926319v2/Certificate`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In Lean the sets are the elements of Mathlib's type `ZFSet` in a universe. Classes are Lean sets of elements of this type, so statements about all formulas in a class such as $L[a]$ are single theorems and not schemes. For the same reason {prf:ref}`cor-cst-countable-model` has no hypothesis in Lean, where the universe takes the place of $V_\kappa$. The proofs replace axioms of an earlier version of the formalisation of {cite}`LupiniDixmierSpectra2026`, among them the relative consistency of the continuum hypothesis for models.
