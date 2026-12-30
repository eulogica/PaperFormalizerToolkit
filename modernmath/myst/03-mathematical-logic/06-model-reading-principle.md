---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-srm-model)=
# A model of ZFC with the reading principle

The reading principle of [](#sec-rdp-reading-principle) says that arbitrary functions on the Cantor space $C=2^{\mathbb{N}}$ can be read by continuous functions of countably many generic points. It contradicts the continuum hypothesis, so it is not a theorem of ZFC. This entry constructs a countable model of ZFC in which a coded form of the principle holds, and proves that the coded form implies the principle.

The model is a version of the iterated Sacks model {cite}`BaumgartnerLaver1979`. The conditions are the projection-keeping maps of $C^\kappa$ with countable support, where $\kappa$ is the successor cardinal of the continuum. Such maps describe the conditions of iterations of Sacks forcing {cite}`Kanovei1999`, but we do not use this fact. The names for real numbers are given by continuous functions on $C^\kappa$. This makes it possible to separate the argument in two parts. The first part is a theorem on continuous maps, {prf:ref}`thm-srm-stage`. The second part translates it into a statement on the names of [](#sec-bvm-boolean-names). A related analysis of the iterated Sacks model leads to the Covering Property Axiom of Ciesielski and Pawlikowski {cite}`CiesielskiPawlikowski2004`.

This entry contains:

- [](#sec-srm-support): projection-keeping maps with countable support ({prf:ref}`thm-srm-decisions`);

- [](#sec-srm-names): continuous reading of names and the generic point ({prf:ref}`thm-srm-reading-names`);

- [](#sec-srm-codes): codes of continuous maps and the coded principle ({prf:ref}`thm-srm-coded`);

- [](#sec-srm-stage): the reading stage ({prf:ref}`thm-srm-stage`);

- [](#sec-srm-construction): the model ({prf:ref}`thm-srm-model` and {prf:ref}`rem-srm-status`).

We use the notation of [](#sec-pkm-projection-keeping). In particular $\iota_{F,n}^s$ is the insertion with range $[s]_{F,n}$. The points of $C$ are identified with the subsets of $\mathbb{N}$, and they are also called reals.

(sec-srm-support)=
## Countable supports

:::{prf:definition}
:label: def-srm-support

Let $I$ be a partially ordered set. A projection-keeping map $p$ of $C^I$ is *supported on* $A\subseteq I$ if $p(u)(i)=u(i)$ for all $u$ and all $i\notin A$, and if $p(u)$ and $p(v)$ agree on $A$ whenever $u$ and $v$ do. Let $P_I$ be the set of all projection-keeping maps that are supported on a countable set, with the preorder in which $q\leq p$ if $q=p\circ\psi$ for some $\psi\in P_I$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.SupportedOn`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingSupport.lean#L32-L34); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.CountablySupported`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingSupport.lean#L103-L104); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.SacksCondition`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/SacksNames.lean#L31-L32).
:::

:::{prf:lemma}
:label: lem-srm-support

- (a) If $p,q\in P_I$, then $p\circ q\in P_I$. If $p$ and $p\circ q$ are supported on $A$ for projection-keeping maps $p$ and $q$, then so is $q$.

- (b) The insertions $\iota_{F,n}^s$ belong to $P_I$. If $m\in P_I$ in {prf:ref}`lem-pkm-pasting`, then $q$ can be chosen in $P_I$. If $q\in P_I$ in {prf:ref}`lem-pkm-basic`(c), then $m\in P_I$.

- (c) Let $f$ be a continuous map from $C^I$ to a topological space, $O$ an open set and $f(u)\in O$. There is $q\in P_I$ such that $f(q(v))\in O$ for all $v\in C^I$.

- (d) A continuous map from $C^I$ to a countable product of discrete spaces depends only on the coordinates in some countable subset of $I$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.SupportedOn.comp`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingSupport.lean#L46-L49); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.SupportedOn.of_comp`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingSupport.lean#L53-L65); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.CountablySupported.comp`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingSupport.lean#L109-L113); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.countablySupported_insert`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingSupport.lean#L122-L123); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.exists_keeps_cell_of_support`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingSupport.lean#L127-L136); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.Keeps.exists_comp_insert_of_support`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingSupport.lean#L140-L145); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.exists_forall_mem_of_isOpen`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingSupport.lean#L149-L153); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.exists_countable_support`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingStages.lean#L73-L78).
:::

:::{prf:proof}

(a) A map that is supported on $A$ is supported on every larger set, and the maps that are supported on $A$ are closed under composition. Let $p$ and $p\circ q$ be supported on $A$. For $i\notin A$ we have $q(u)(i)=p(q(u))(i)=u(i)$. Let $u$ and $v$ agree on $A$, and let $w$ agree with $q(u)$ on $A$ and with $q(v)$ on $I\setminus A$. Then $p(w)$ agrees on $A$ with $p(q(u))$, hence with $p(q(v))$, and it agrees with $q(v)$ on $I\setminus A$. So $p(w)=p(q(v))$ and $w=q(v)$. Thus $q(u)$ and $q(v)$ agree on $A$.

(b) The insertion is supported on $F$. If $m$ is supported on $A$, then the map $q$ that is constructed in the proof of {prf:ref}`lem-pkm-pasting` is supported on $A\cup F$. The last statement follows from (a).

(c) The point $u$ has a cell $[u]_{F,n}$ with $f([u]_{F,n})\subseteq O$. Let $q=\iota_{F,n}^u$.

(d) Every coordinate of the map is locally constant. By compactness it is constant on the $(F,n)$-cells for some $F$ and $n$, so it depends only on the coordinates in $F$.
:::

:::{prf:theorem} Deciding countably many values
:label: thm-srm-decisions

Let $Y$ be a set, and for $n\in\mathbb{N}$ let $R_n\subseteq P_I\times Y$. Suppose that $(p,y)\in R_n$ implies $(p\circ q,y)\in R_n$ for all $q\in P_I$, and that for every $p\in P_I$ there are $q\in P_I$ and $y\in Y$ with $(p\circ q,y)\in R_n$. For every $p\in P_I$ there is $q\in P_I$ with the following property. For every $n$ there are a finite set $F\subseteq I$ and $m\in\mathbb{N}$ such that for each $s\in C^I$ some $y\in Y$ satisfies $(p\circ q\circ\iota_{F,m}^s,y)\in R_n$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.exists_reading`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingSupport.lean#L160-L265).
:::

:::{prf:proof}

We construct a fusion as in {prf:ref}`thm-pkm-fusion` with $p_0=p$ and maps in $P_I$. When $p_k$ is constructed, we choose an enumeration of a countable set on which it is supported. Let $E_k$ consist of the first $k$ elements of the enumerations for $p_0,\dots,p_k$. Then the union $A$ of all $E_k$ contains the supports of all $p_k$. There are $F_k\supseteq E_k\cup F_{k-1}$ and $n_k\geq\max(k,n_{k-1})$ such that $p_k$ maps the $(F_k,n_k)$-cells into $(E_k,k)$-cells. By {prf:ref}`lem-pkm-finite` and {prf:ref}`lem-srm-support`(b) there is $q_k\in P_I$ that keeps the $(F_k,n_k)$-cells such that for every cell $[s]_{F_k,n_k}$ some $y$ satisfies $(p_k\circ q_k\circ\iota_{F_k,n_k}^s,y)\in R_k$. Let $p_{k+1}=p_k\circ q_k$.

The limit $P$ of the fusion fixes the coordinates outside of $A$, and it is supported on $A$ since all $p_k$ are. We have $P=p\circ r_0$ and $P=p_{k+1}\circ r_{k+1}$, where $r_{k+1}$ keeps the $(F_k,n_k)$-cells. By {prf:ref}`lem-srm-support` the maps $r_k$ belong to $P_I$, and $P\circ\iota_{F_k,n_k}^s=p_{k+1}\circ\iota_{F_k,n_k}^s\circ m$ for some $m\in P_I$. So $q=r_0$ is as required.
:::

(sec-srm-names)=
## Names of reals

Let $B(P_I)$ be the complete Boolean algebra of {prf:ref}`def-bvm-forcing-algebra`. We consider names over this algebra and use the notation of [](#sec-bvm-boolean-names).

:::{prf:definition}
:label: def-srm-name

For $p\in P_I$ and a set $K\subseteq C^I$ let $\langle K\rangle_p\in B(P_I)$ be the supremum of the elements $\overline{p\circ\psi}$ for all $\psi\in P_I$ whose range is contained in $K$. For a continuous map $h\colon C^I\to C$ let

$$
\dot h_p=\bigl\{(\hat n,\langle\{x:h(x)(n)=1\}\rangle_p):n\in\mathbb{N}\bigr\}.
$$

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.rangeValue`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/SacksNames.lean#L90-L91); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.realName`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/SacksNames.lean#L114-L115).
:::

If $G$ is the generic point of $C^I$, whose existence is part of the next theorem, then $\dot h_p$ is a name of the real $h(p^{-1}(G))$.

:::{prf:theorem}
:label: thm-srm-reading-names

Let $p,\psi\in P_I$, and let $h\colon C^I\to C$ be continuous.

- (a) If $K\subseteq C^I$ is closed, then $p\circ\psi$ forces $\langle K\rangle_p$ if and only if the range of $\psi$ is contained in $K$. In particular $p\circ\psi\Vdash\hat n\in\dot h_p$ if and only if $h(\psi(x))(n)=1$ for all $x$.

- (b) The condition $p\circ\psi$ forces that the names $\dot h_p$ and $(h\circ\psi)\dot{}_{p\circ\psi}$ are equal.

- (c) (Continuous reading of names) Let $a$ be a name with $p\Vdash a\subseteq\hat\omega$. There are $\chi\in P_I$ and a continuous map $k\colon C^I\to C$ such that $p\circ\chi\Vdash a=\dot k_{p\circ\chi}$.

- (d) (The generic point) Let $U$ be an ultrafilter on $B(P_I)$ with $\overline{p}\in U$. There is a point $g\in C^I$ such that $\{n:[\![\hat n\in\dot h_p]\!]\in U\}=h(g)$ for all continuous maps $h\colon C^I\to C$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.forces_rangeValue_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/SacksNames.lean#L95-L111); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.forces_memV_realName_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/SacksNames.lean#L127-L131); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.forces_eqV_realName_comp`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/SacksNames.lean#L151-L156); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.exists_read`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/SacksNames.lean#L170-L223); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.exists_genericPoint_clopen`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/SacksNames.lean#L234-L291); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.exists_genericPoint`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/SacksNames.lean#L296-L301).
:::

:::{prf:proof}

(a) If the range of $\psi$ is contained in $K$, then $p\circ\psi$ forces $\overline{p\circ\psi}$, and this element is at most $\langle K\rangle_p$. Suppose that $p\circ\psi$ forces $\langle K\rangle_p$ and $\psi(x)\notin K$ for some $x$. By {prf:ref}`lem-srm-support`(c) there is $\chi\in P_I$ such that $\psi\circ\chi$ has no value in $K$. By {prf:ref}`lem-bvm-forcing` there are $\eta\in P_I$ with range in $K$ and a condition that is stronger than $p\circ\psi\circ\chi$ and than $p\circ\eta$. Hence $p\circ\psi\circ\chi\circ m=p\circ\eta\circ m'$ for some $m,m'\in P_I$. As $p$ is injective, $\psi\circ\chi\circ m=\eta\circ m'$ has values in $K$, a contradiction. The second statement follows, since $[\![\hat n\in\dot h_p]\!]=\langle\{x:h(x)(n)=1\}\rangle_p$ by {prf:ref}`lem-bvm-reals`(b).

(b) Let $\chi\in P_I$. By (a), applied to $p$ and to $p\circ\psi$, the condition $p\circ\psi\circ\chi$ forces $\hat n\in\dot h_p$ if and only if $h(\psi(\chi(x)))(n)=1$ for all $x$, if and only if it forces $\hat n\in(h\circ\psi)\dot{}_{p\circ\psi}$. So the claim follows from {prf:ref}`lem-bvm-reals`(c).

(c) Every condition has a stronger one that forces $\hat n\in a$ or $\hat n\notin a$. So we can apply {prf:ref}`thm-srm-decisions`. We obtain $\chi\in P_I$, finite sets $F_n$ and numbers $m_n$ such that for $q=p\circ\chi$, all $n$ and all $s$ the condition $q\circ\iota_{F_n,m_n}^s$ forces $\hat n\in a$ or forces $\hat n\notin a$. Let $k(s)(n)=1$ in the first case and $k(s)(n)=0$ in the second case. The map $k$ is continuous, because $\iota_{F_n,m_n}^s$ depends only on the cell of $s$.

Let $\psi\in P_I$. We claim that $q\circ\psi\Vdash\hat n\in a$ if and only if $k(\psi(x))(n)=1$ for all $x$. By (a) and {prf:ref}`lem-bvm-reals`(c) this proves (c). For $x\in C^I$ and $s=\psi(x)$ {prf:ref}`lem-srm-support`(c) and {prf:ref}`lem-pkm-basic`(b) give $\eta,m\in P_I$ with $\psi\circ\eta=\iota_{F_n,m_n}^s\circ m$. If $k(\psi(x))(n)=0$, then $q\circ\psi\circ\eta$ forces $\hat n\notin a$, so $q\circ\psi$ does not force $\hat n\in a$. If $k(\psi(x))(n)=1$ for all $x$, then the same argument for $\psi\circ\psi'$ in place of $\psi$ shows that every condition $q\circ\psi\circ\psi'$ has a stronger one that forces $\hat n\in a$. So $q\circ\psi$ forces it.

(d) Let $K$ and $L$ be open and closed subsets of $C^I$. By (a) and {prf:ref}`lem-srm-support`(c) we have $\overline{p}\leq\langle K\rangle_p\vee\langle C^I\setminus K\rangle_p$ and $\overline{p}\wedge\langle K\rangle_p\wedge\langle L\rangle_p\leq\langle K\cap L\rangle_p$, and $\langle\emptyset\rangle_p=0$. So the family of all $K$ with $\langle K\rangle_p\in U$ is closed under finite intersections, it does not contain $\emptyset$, and it contains $K$ or $C^I\setminus K$ for every $K$. By compactness its members have a common point $g$. Then $\langle K\rangle_p\in U$ if and only if $g\in K$. For $K=\{x:h(x)(n)=1\}$ this is the claim.
:::

(sec-srm-codes)=
## Codes

We express the reading principle by means of reals. Let $J$ be the countable set that consists of the numbers $n\in\mathbb{N}$ and of the pairs $(n,s)$ with $n\in\mathbb{N}$ and a finite set $s\subseteq\mathbb{N}$. Fix a bijection $\mathbb{N}\to(\{\bot\}\cup\mathbb{N})\times\mathbb{N}$. For a well-order $r$ of $\mathbb{N}$ let $I_r$ be the set $\{\bot\}\cup\mathbb{N}$, where $\mathbb{N}$ is ordered by $r$ and $\bot$ is the least element. The bijection identifies the points of $C^{I_r}$ with the points of $C$, and every $n\in\mathbb{N}$ belongs to a coordinate $i(n)\in I_r$.

:::{prf:definition} Codes
:label: def-srm-codes

- (a) For $a\in\mathbb{N}^J$ let $\varphi_a\colon C\to C$ be the map such that $\varphi_a(u)(n)=1$ if and only if $a(n,s)\neq0$ for $s=\{j<a(n):u(j)=1\}$. For a well-order $r$ of $\mathbb{N}$ let $\varphi_a^r\colon C^{I_r}\to C^{I_r}$ be the map that is defined in the same way with $s=\{j<a(n):i(j)\leq i(n),\,u(j)=1\}$.

- (b) Let $T_r$ be the set of all pairs $c=(c_1,c_2)\in\mathbb{N}^J\times\mathbb{N}^J$ such that $\varphi_{c_2}^r(\varphi_{c_1}^r(u))=u$ for all $u\in C^{I_r}$. For $c\in T_r$ let $q_c=\varphi_{c_1}^r$.

- (c) A triple $(r,e,f)$ of a relation $r$ on $\mathbb{N}$ and maps $e=\varphi_{a_1}$ and $f=\varphi_{a_2}$ is coded by the function $(1_r,a_1,a_2)$ on $\mathbb{N}^2\sqcup J\sqcup J$.

- (d) A function $a$ from a countable set to $\mathbb{N}$ is identified with the real $\{\langle j,y\rangle:a(j)=y\}$, where $\langle j,y\rangle$ is the number of the pair $(j,y)$ in a fixed enumeration.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.evalCode`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ContinuousCodes.lean#L43-L44); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.testCodes`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ContinuousCodes.lean#L162-L163); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.readRel`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ContinuousCodes.lean#L262-L262); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.readRoot`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ContinuousCodes.lean#L265-L266); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.readValue`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ContinuousCodes.lean#L269-L270); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.testMap`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ContinuousCodes.lean#L273-L274); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.graphReal`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ContinuousCodes.lean#L291-L292).
:::

:::{prf:lemma}
:label: lem-srm-codes

- (a) The points $\varphi_a(u)$ and $\varphi_a^r(u)$ depend continuously on $(a,u)$. If $X$ is compact and $\Phi\colon X\times C\to C$ is continuous, then there is a continuous map $a\colon X\to\mathbb{N}^J$ with $\Phi(x,\cdot)=\varphi_{a(x)}$ for all $x\in X$.

- (b) For a well-order $r$ of $\mathbb{N}$ the maps $q_c$ with $c\in T_r$ are exactly the projection-keeping maps of $C^{I_r}$. The set $T_r$ is closed. If $R$ is a dense subset of $C$ and $\varphi_{c_2}^r(\varphi_{c_1}^r(u))=u$ for all $u\in R$, then $c\in T_r$.

- (c) Let $S$ be a countable set, $E\subseteq\mathbb{N}^S$ closed and $k\colon C^I\to C$ continuous. There is $\psi\in P_I$ such that one of the following holds. For no $x$ the real $k(\psi(x))$ codes an element of $E$, or there is a continuous map $c\colon C^I\to\mathbb{N}^S$ with values in $E$ such that $k(\psi(x))$ codes $c(x)$ for all $x$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.continuous_evalCode`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ContinuousCodes.lean#L55-L77); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.exists_mapCode`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ContinuousCodes.lean#L82-L127); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.evalCode_agree_iff`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ContinuousCodes.lean#L189-L198); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.exists_testCode`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ContinuousCodes.lean#L203-L254); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.isClosed_testCodes`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ContinuousCodes.lean#L166-L174); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.mem_testCodes_iff_of_dense`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ContinuousCodes.lean#L178-L184); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.exists_graphReal_reading`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ReadingGraphs.lean#L115-L130).
:::

:::{prf:proof}

(a) The $n$-th bit of $\varphi_a(u)$ is determined by $a(n)$, the first $a(n)$ bits of $u$ and one further value of $a$. So it is locally constant in $(a,u)$. Given $\Phi$, by compactness there are numbers $m_n$ such that the $n$-th bit of $\Phi(x,u)$ is determined by $x$ and the first $m_n$ bits of $u$. Let $a(x)(n)=m_n$, and let $a(x)(n,s)$ be the $n$-th bit of $\Phi(x,1_s)$.

(b) By (a) the set $T_r$ is closed, and for given $c$ the set of all $u$ with $\varphi_{c_2}^r(\varphi_{c_1}^r(u))=u$ is closed. This proves the last two statements. Let $c\in T_r$. The restriction of $\varphi_{c_1}^r(u)$ to $\{j:j\leq i\}$ is determined by the restriction of $u$, and the same is true for $\varphi_{c_2}^r$. So $q_c$ is projection-keeping. Conversely, let $q$ be projection-keeping. The $n$-th bit of $q(u)$ is determined by the bits $u(j)$ with $i(j)\leq i(n)$. As in (a), $q=\varphi_{c_1}^r$ for some $c_1$. The $n$-th bit of $u$ is determined by the bits $q(u)(j)$ with $i(j)\leq i(n)$, and by compactness finitely many of them suffice, say those with $j<m$. Let $c_2(n)=m$, and let $c_2(n,s)=1$ if there is $u$ with $u(n)=1$ and $s=\{j<m:i(j)\leq i(n),\,q(u)(j)=1\}$, and $c_2(n,s)=0$ otherwise. Then $(c_1,c_2)\in T_r$.

(c) For $j\in S$ let $R_j$ be the set of all $(p,y)\in P_I\times\mathbb{N}$ such that $\langle j,y\rangle\in k(p(x))$ for all $x$. Suppose first that for some $j$ and some $p\in P_I$ there are no $q\in P_I$ and $y$ with $(p\circ q,y)\in R_j$. If $k(p(x))$ codes a function, then $\langle j,y\rangle\in k(p(x))$ for some $y$, and {prf:ref}`lem-srm-support`(c) gives a contradiction. So $\psi=p$ has the first property.

Otherwise {prf:ref}`thm-srm-decisions`, applied to the identity, gives $\psi\in P_I$ and a continuous map $c\colon C^I\to\mathbb{N}^S$ with $\langle j,c(x)(j)\rangle\in k(\psi(x))$ for all $x$ and $j$. So if $k(\psi(x))$ codes a function, then it codes $c(x)$. If $k(\psi(x))$ codes $c(x)$ and $c(x)\in E$ for all $x$, we are done. If one of these conditions fails for some $x$, then it fails on an open set, and by {prf:ref}`lem-srm-support`(c) there is $\chi\in P_I$ such that $\psi\circ\chi$ has the first property.
:::

:::{prf:definition} The coded reading principle
:label: def-srm-coded

Let $R\subseteq C$ be a set of reals and $D\subseteq C\times C$ a relation. The *coded reading principle* holds for $D$ relative to $R$ if there is a code in $R$ of a triple $(r,e,f)$ such that $r$ is a well-order of $\mathbb{N}$, $e$ is injective, and for each $c\in T_r$ whose real is in $R$ there is $u\in R$ with

$$
\bigl(e(q_c(u)(\bot)),f(q_c(u))\bigr)\in D.
$$

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.CodedReading`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ContinuousCodes.lean#L307-L310).
:::

:::{prf:theorem}
:label: thm-srm-coded

Suppose that for every function $d\colon C\to C$ the coded reading principle holds for the graph of $d$ relative to $C$. Then the reading principle holds.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.sacksReading_of_coded`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ContinuousCodes.lean#L336-L390).
:::

:::{prf:proof}

Let $(r,e,f)$ be the triple for $d$. Then $I_r$ is a countable well-ordered set with a least element, and $f$ is a continuous map on $C^{I_r}$. By {prf:ref}`lem-srm-codes`(b) every projection-keeping map of $C^{I_r}$ is $q_c$ for some $c\in T_r$. So the pair $(e,f)$ reads the graph of $d$.
:::

(sec-srm-stage)=
## The reading stage

In the rest of this entry $\kappa$ is a well-ordered set with more than $\mathfrak{c}$ elements such that $\{j:j\leq i\}$ has at most $\mathfrak{c}$ elements for all $i\in\kappa$. For instance, $\kappa$ can be the successor cardinal of $\mathfrak{c}$.

:::{prf:lemma}
:label: lem-srm-closed

- (a) Every subset of $\kappa$ with at most $\mathfrak{c}$ elements has a strict upper bound in $\kappa$.

- (b) Let $\Psi$ be a function from the countable subsets of $\kappa$ to $\kappa$. There is $\delta\in\kappa$ such that $\Psi(A)<\delta$ for every countable set $A\subseteq\{i:i<\delta\}$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.exists_forall_lt_of_mk_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/ClosedStage.lean#L26-L36); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.exists_closed_stage`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/ClosedStage.lean#L41-L95); Related declaration in the PaperFormalizer toolkit: [`Toolkit.Foundations.SetTheory.continuum_lt_mk_continuumSucc`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/ClosedStage.lean#L100-L102); Related declaration in the PaperFormalizer toolkit: [`Toolkit.Foundations.SetTheory.mk_Iic_continuumSucc_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/ClosedStage.lean#L104-L108).
:::

:::{prf:proof}

(a) If $S$ has no strict upper bound, then $\kappa$ is the union of the sets $\{j:j\leq i\}$ for $i\in S$. So $|\kappa|\leq|S|\cdot\mathfrak{c}$.

(b) The set $\{j:j\leq i\}$ has at most $\mathfrak{c}^{\aleph_0}=\mathfrak{c}$ countable subsets. By (a) there is a function $\Gamma\colon\kappa\to\kappa$ such that $i<\Gamma(i)$ and $\Psi(A)<\Gamma(i)$ for every countable set $A\subseteq\{j:j\leq i\}$. By recursion and (a) we find $d_\zeta\in\kappa$ for $\zeta<\omega_1$ such that $d_\zeta\geq\Gamma(s_\zeta)$ for some $s_\zeta$ with $s_\zeta\geq d_\eta$ for all $\eta<\zeta$. Let $\delta$ be the least strict upper bound of all $d_\zeta$. Let $A\subseteq\{i:i<\delta\}$ be countable. Every element of $A$ is at most $d_\eta$ for some $\eta<\omega_1$. So there is $\zeta<\omega_1$ with $A\subseteq\{j:j\leq s_\zeta\}$, and $\Psi(A)<\Gamma(s_\zeta)\leq d_\zeta<\delta$.
:::

:::{prf:lemma}
:label: lem-srm-cut

For $p\in P_\kappa$ and $\delta\in\kappa$ let $p_{<\delta}(u)(i)=p(u)(i)$ for $i<\delta$ and $p_{<\delta}(u)(i)=u(i)$ for $i\geq\delta$. Let $p_{\geq\delta}(u)(i)=u(i)$ for $i<\delta$ and $p_{\geq\delta}(u)(i)=p(u)(i)$ for $i\geq\delta$. Then $p_{<\delta},p_{\geq\delta}\in P_\kappa$ and $p=p_{<\delta}\circ p_{\geq\delta}$. Moreover $(p\circ q)_{<\delta}=p_{<\delta}\circ q_{<\delta}$ for $q\in P_\kappa$. If $p$ is supported on $A$, then $p_{<\delta}$ is supported on $\{i\in A:i<\delta\}$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.below`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingStages.lean#L117-L139); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.above`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingStages.lean#L143-L166); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.below_comp_above`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingStages.lean#L181-L188); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.below_comp`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingStages.lean#L191-L199); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.ProjectionKeeping.SupportedOn.below`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ProjectionKeepingStages.lean#L201-L210).
:::

:::{prf:proof}

The set $\{i:i<\delta\}$ is a lower set. By {prf:ref}`lem-pkm-basic`(a) the points $p(u)$ and $p(v)$ agree on it if and only if $u$ and $v$ do. From this one sees that both maps are projection-keeping. The other statements follow from the fact that $p(u)(i)$ for $i<\delta$ depends only on the coordinates of $u$ below $\delta$.
:::

:::{prf:theorem} The reading stage
:label: thm-srm-stage

Let $T$ be a set of triples $(p,h,k)$ of $p\in P_\kappa$ and continuous maps $h,k\colon C^\kappa\to C$, and let $p_0\in P_\kappa$. Suppose that

- (i) $(p,h,k)\in T$ implies $(p\circ q,h\circ q,k\circ q)\in T$ for all $q\in P_\kappa$;

- (ii) for every continuous map $h$ there are $q\in P_\kappa$ and a continuous map $k$ with $(p_0\circ q,h\circ q,k)\in T$.

Then there are $\psi_0\in P_\kappa$, a well-order $r$ of $\mathbb{N}$ and triples $(r,e_x,f_x)$ for $x\in C^\kappa$ with injective maps $e_x$ and with codes that depend continuously on $x$, such that the following holds. For every $\psi\in P_\kappa$ and every continuous map $c\colon C^\kappa\to T_r$ there are $\chi\in P_\kappa$ and a continuous map $w\colon C^\kappa\to C^{I_r}$ such that $(p_0\circ\psi_0\circ\psi\circ\chi,h,k)\in T$ for the maps

$$
h(x)=e_{\psi(\chi(x))}(v_x(\bot)),\qquad k(x)=f_{\psi(\chi(x))}(v_x),\qquad\text{where }v_x=q_{c(\chi(x))}(w(x)).
$$

Related declaration in the PaperFormalizer toolkit: [`Toolkit.Foundations.Topology.mk_stageData_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ReadingStage.lean#L86-L115); Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.exists_reading_stage`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/Topology/ReadingStage.lean#L324-L557).
:::

:::{prf:proof}

Suppose that this is false. A *datum* consists of $\psi_0$, $r$ and a continuous family of codes of triples $(r,e_x,f_x)$ as in the theorem. For each datum we choose $\psi$ and $c$ for which there are no $\chi$ and $w$. We call $(\psi,c)$ the counterexample for the datum. A datum or a counterexample is supported on $A\subseteq\kappa$ if its element of $P_\kappa$ is supported on $A$ and its family of codes depends only on the coordinates in $A$. By {prf:ref}`lem-srm-support`(d) all of them are supported on countable sets. For a countable set $A$ there are at most $\mathfrak{c}$ data that are supported on $A$, because a continuous map that depends only on $A$ is determined by its values on a countable set. So {prf:ref}`lem-srm-closed` gives $\delta\in\kappa$ such that for every datum that is supported on a countable subset of $\{i:i<\delta\}$ the counterexample is supported on $\{i:i<\delta\}$.

*The datum.* By (ii), applied to $x\mapsto x(\delta)$, there are $p\in P_\kappa$ and a continuous map $k$ such that $(p_0\circ p,\,x\mapsto p(x)(\delta),\,k)\in T$. Let $A$ be a countable set with $\delta\in A$ such that $p$ is supported on $A$ and $k$ depends only on the coordinates in $A$. Let $\beta_0,\beta_1,\dots$ be distinct elements of $\kappa$ above $\delta$, among them all elements of $A$ above $\delta$. Let $r$ be the well-order of $\mathbb{N}$ in which $n$ is less than $m$ if $\beta_n<\beta_m$. Then $\bot\mapsto\delta$, $n\mapsto\beta_n$ is an embedding of $I_r$ in $\kappa$. For $x\in C^\kappa$ and $v\in C^{I_r}$ let $x\ast v$ be the point of $C^\kappa$ with $(x\ast v)(i)=x(i)$ for $i\in A$ with $i<\delta$, with $(x\ast v)(\delta)=v(\bot)$ and $(x\ast v)(\beta_n)=v(n)$, and with all other coordinates $0$. For $z\in C$ let $\bar z\in C^{I_r}$ be the point with $\bar z(\bot)=z$ and all other coordinates $0$. Let

$$
e_x(z)=p(x\ast\bar z)(\delta),\qquad f_x(v)=k(x\ast v).
$$

By {prf:ref}`lem-srm-codes`(a) these maps have codes that depend continuously on $x$, and the codes can be chosen such that they depend only on the coordinates in $A\cap\{i:i<\delta\}$. The maps $e_x$ are injective, because $p$ is projection-keeping. So $p_{<\delta}$, $r$ and $(e_x,f_x)$ form a datum, and it is supported on $A\cap\{i:i<\delta\}$ by {prf:ref}`lem-srm-cut`. Its counterexample $(\psi,c)$ is therefore supported on $\{i:i<\delta\}$.

*The contradiction.* For $x\in C^\kappa$ let $w(x)\in C^{I_r}$ be the point with $w(x)(\bot)=x(\delta)$ and $w(x)(n)=x(\beta_n)$, and let $v_x=q_{c(x)}(w(x))$. Let $\theta(x)$ agree with $\psi(x)$ below $\delta$, let $\theta(x)(\delta)=v_x(\bot)$ and $\theta(x)(\beta_n)=v_x(n)$ for all $n$, and $\theta(x)(i)=x(i)$ for all other $i$. The code $c(x)$ depends only on the coordinates of $x$ below $\delta$. So $\theta$ is projection-keeping, and it belongs to $P_\kappa$. Since $\theta_{<\delta}=\psi$, {prf:ref}`lem-srm-cut` gives

$$
p\circ\theta=(p\circ\theta)_{<\delta}\circ\chi=p_{<\delta}\circ\psi\circ\chi\qquad\text{for }\chi=(p\circ\theta)_{\geq\delta}.
$$

By (i) the triple $(p_0\circ p\circ\theta,\,x\mapsto p(\theta(x))(\delta),\,k\circ\theta)$ belongs to $T$. The points $\chi(x)$ and $x$ agree below $\delta$. Hence $c(\chi(x))=c(x)$, and $\psi(\chi(x))$ agrees with $\theta(x)$ below $\delta$. So $\psi(\chi(x))\ast v_x$ agrees with $\theta(x)$ on $A$, and $\psi(\chi(x))\ast\overline{v_x(\bot)}$ agrees with it on $\{i\in A:i\leq\delta\}$. It follows that

$$
p(\theta(x))(\delta)=e_{\psi(\chi(x))}(v_x(\bot)),\qquad k(\theta(x))=f_{\psi(\chi(x))}(v_x).
$$

So $\chi$ and $w$ have the property that was excluded for the counterexample, a contradiction.
:::

In terms of forcing, $\delta$ is an intermediate stage of the iteration that is closed under the choice of counterexamples. The generic point at $\delta$ is read by $e$, and its value under the given function is read by $f$ from the coordinates from $\delta$ on.

(sec-srm-construction)=
## The model

:::{prf:definition}
:label: def-srm-standard

A model $M$ of ZFC has *standard natural numbers* if every element of $\omega^M$ is the numeral $n^M$ of some $n\in\mathbb{N}$. A real $x\in C$ *belongs to* $M$ if there is $a\in M$ with $a\subseteq\omega$ in $M$ such that $n^M\in^Ma$ if and only if $x(n)=1$. Let $R_M$ be the set of these reals. An element $D$ of $M$ defines a relation $D^M\subseteq R_M\times R_M$, where $(x,y)\in D^M$ if $D$ contains the ordered pair of the corresponding elements of $M$. Then $M$ *satisfies the coded reading principle* if for every $D\in M$ such that for each $x\in R_M$ there is $y\in R_M$ with $(x,y)\in D^M$, the coded reading principle holds for $D^M$ relative to $R_M$.

Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.StandardNaturals`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/SacksModel.lean#L37-L44); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.StandardNaturals.reals`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/SacksModel.lean#L58-L58); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.StandardNaturals.Related`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/SacksModel.lean#L61-L62); Defined in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.StandardNaturals.SatisfiesReading`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/SacksModel.lean#L66-L69).
:::

:::{prf:theorem}
:label: thm-srm-model

Suppose that there is an inaccessible cardinal. Then there is a countable model of ZFC with standard natural numbers that satisfies the coded reading principle.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.SetTheory.exists_sacksModel`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/SacksModel.lean#L585-L587); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Toolkit.Foundations.SetTheory.exists_sacksModel_of_index`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations/SetTheory/SacksModel.lean#L408-L581).
:::

:::{prf:proof}

We consider names over $B(P_\kappa)$. If $h$ is a continuous map from $C^\kappa$ to a space $\mathbb{N}^S$ with a countable set $S$, then $h(x)$ is identified with a real, and the name $\dot h_p$ is defined.

*Stages.* Let $D$ be a name, and let $t(D)$ be the value of the statement that for each $a\subseteq\omega$ there is $b\subseteq\omega$ with $\langle a,b\rangle\in D$. Let $T$ be the set of all $(p,h,k)$ such that $p$ forces $\langle\dot h_p,\dot k_p\rangle\in D$. {prf:ref}`thm-srm-reading-names`(b) implies condition (i) of {prf:ref}`thm-srm-stage`. If $p_0$ forces $t(D)$, then condition (ii) holds. Indeed, some condition $p_0\circ\psi$ forces $b\subseteq\hat\omega$ and $\langle\dot h_{p_0},b\rangle\in D$ for a name $b$. By {prf:ref}`thm-srm-reading-names`(c) and (b) there are $\psi'$ and $k$ such that the condition $p_0\circ\psi\circ\psi'$ forces that $b$ is equal to the name of $k$ and that $\dot h_{p_0}$ is equal to the name of $h\circ\psi\circ\psi'$.

A *stage* for $D$ is a pair $(p,a)$ such that $p=p_0\circ\psi_0$ and $a(x)$ is the code of $(r,e_x,f_x)$ for the objects in {prf:ref}`thm-srm-stage`. By this theorem every condition that forces $t(D)$ has a stronger one that belongs to a stage. So by {prf:ref}`lem-bvm-maximum` there is a name $\alpha_D$ with

$$
t(D)\leq\bigvee_{(p,a)}\overline{p}\wedge[\![\alpha_D=\dot a_p]\!],\qquad\text{(1)}
$$

where $(p,a)$ ranges over the stages for $D$.

*Solutions.* A *solution* for $D$ consists of a condition $p'$, continuous families $a'$ and $c'$ of codes and a continuous map $u'\colon C^\kappa\to C$ such that $a'(x)$ codes a triple $(r',e'_x,f'_x)$ and $p'$ forces that the pair of the names of $x\mapsto e'_x(v_x(\bot))$ and $x\mapsto f'_x(v_x)$ belongs to $D$, where $v_x=\varphi^{r'}_{c'(x)_1}(u'(x))$. Let $s'(x)$ be the real that codes the three reals $u'(x)$, $e'_x(v_x(\bot))$ and $f'_x(v_x)$, for a fixed homeomorphism $C^3\to C$. The map $s'$ is continuous. A *failure* consists of $p'$, a continuous family $a'$ as before and a continuous map $c'\colon C^\kappa\to C$ such that $c'(x)$ never codes an element of $T_{r'_x}$, where $r'_x$ is the relation that is coded by $a'(x)$. Let $(p,a)$ be a stage for $D$, and let $\gamma$ be a name with $[\![\gamma\subseteq\hat\omega]\!]=1$. We claim that there is a name $\sigma=\sigma(D,\gamma)$ such that

$$
\overline{p}\wedge[\![\alpha_D=\dot a_p]\!]\leq\bigvee\overline{p'}\wedge[\![\alpha_D=\dot a'_{p'}]\!]\wedge[\![\gamma=\dot c'_{p'}]\!]\wedge[\![\sigma=\dot s'_{p'}]\!]\;\vee\;\bigvee\overline{p'}\wedge[\![\alpha_D=\dot a'_{p'}]\!]\wedge[\![\gamma=\dot c'_{p'}]\!],\qquad\text{(2)}
$$

where the first supremum is over all solutions and the second one over all failures.

By {prf:ref}`lem-bvm-maximum` it suffices to find below each condition $q$ that forces the left side a condition $p'$ of a solution or a failure with $p'\Vdash\alpha_D=\dot a'_{p'}$ and $p'\Vdash\gamma=\dot c'_{p'}$. By {prf:ref}`thm-srm-reading-names` we may assume that $q=p\circ\psi$ and that $q$ forces that $\alpha_D$ is equal to the name of $a\circ\psi$ and $\gamma$ to the name of a continuous map $k$. Let $r$ be the well-order for $(p,a)$. We apply {prf:ref}`lem-srm-codes`(c) to $k$ and the closed set $T_r$. After a further refinement either $k(x)$ never codes an element of $T_r$, or $k(x)$ codes $c(x)$ for a continuous map $c\colon C^\kappa\to T_r$. In the first case $(q,a\circ\psi,k)$ is a failure. In the second case the property of the stage in {prf:ref}`thm-srm-stage` gives $\chi$ and $w$ such that $q\circ\chi$, $a\circ\psi\circ\chi$, $c\circ\chi$ and $w$ form a solution.

*The model.* By {prf:ref}`thm-bvm-countable` there are a countable set $N$ of names that contains witnesses and an ultrafilter $U$ with the following properties. The set $N$ contains $\hat\omega$ and all names $\hat n$. It is closed under $D\mapsto\alpha_D$, under $(D,\gamma)\mapsto\sigma(D,\gamma)$, under $a\mapsto\{(\hat n,[\![\hat n\in a]\!]):n\in\mathbb{N}\}$, and under the operations that map a name of a real $s'$ as above to names of its three parts. The ultrafilter $U$ respects the suprema $\bigvee_n[\![a=\hat n]\!]$, the supremum in (1) and the supremum on the right side of (2) for $a,D,\gamma\in N$. Then $M=N/U$ is a countable model of ZFC. If the class of $a\in N$ is in $\omega^M$, then $\bigvee_n[\![a=\hat n]\!]\in U$ by {prf:ref}`lem-bvm-reals`(a). So $[\![a=\hat n]\!]\in U$ for some $n$, and $M$ has standard natural numbers. For a name $a$ of a real we write $a^U=\{n:[\![\hat n\in a]\!]\in U\}$. The reals of $M$ are the sets $a^U$ with $a\in N$ and $[\![a\subseteq\hat\omega]\!]=1$.

Let $D\in N$ such that every real of $M$ is related by $D^M$ to a real of $M$. By {prf:ref}`thm-bvm-truth` we have $t(D)\in U$. By (1) there is a stage $(p,a)$ for $D$ with $\overline{p}\in U$ and $[\![\alpha_D=\dot a_p]\!]\in U$. Let $g$ be the point of {prf:ref}`thm-srm-reading-names`(d) for $p$. Then $\alpha_D^U=a(g)$ is the code of a triple $(r,e_g,f_g)$ as in {prf:ref}`def-srm-coded`, and it belongs to $M$. Let $c\in T_r$ such that the real of $c$ belongs to $M$, and let $\gamma\in N$ be a name with $[\![\gamma\subseteq\hat\omega]\!]=1$ such that $\gamma^U$ is this real. By (2) there is a solution or a failure for which the corresponding element on the right side is in $U$. Let $g'$ be the generic point for $p'$. Then $a'(g')=\alpha_D^U=a(g)$, and $c'(g')=\gamma^U$ is the real of $c$. Since $c\in T_r$, we do not have a failure. For a solution, the three parts of $\sigma^U=s'(g')$ are reals of $M$. They are $u=u'(g')$, $e_g(q_c(u)(\bot))$ and $f_g(q_c(u))$. The condition $p'$ forces that the pair of the names of the last two belongs to $D$, and $\overline{p'}\in U$. So these two reals are related by $D^M$.
:::

:::{prf:remark} The reading principle in the model
:label: rem-srm-status

Let $M$ be the model of {prf:ref}`thm-srm-model`. Then $M$ satisfies the reading principle. To see this, let $d\in M$ be a function from the reals to the reals in the sense of $M$, let $D\in M$ be its graph, and let $(r,e,f)$ be the triple for $D$. As $M$ has standard natural numbers, it evaluates the maps $\varphi_a$ and $\varphi_a^r$ correctly at its reals. The relation $r$ is a well-order, hence also a well-order in $M$, and $e$ is injective in $M$. If $c\in M$ belongs to $T_r$ in the sense of $M$, then $c\in T_r$ by {prf:ref}`lem-srm-codes`(b), because $R_M$ is dense in $C$. So the coded reading principle holds in $M$ for every function on the reals. {prf:ref}`thm-srm-coded` is a theorem of ZFC, so it is true in $M$. Hence $M$ satisfies the reading principle, and also its consequences, for instance $\aleph_1<\mathfrak{c}$ by {prf:ref}`cor-rdp-not-ch`.

This last step, in which theorems of ZFC are interpreted in $M$, is not formalised. As in {prf:ref}`rem-cst-goedel`, the inaccessible cardinal is only used to speak about all axioms of ZFC at the same time. The usual argument with finitely many axioms shows that the consistency of ZFC implies the consistency of ZFC with the reading principle. This statement about formal proofs is not formalised either.
:::

% formalisation-note
Every theorem and lemma of this entry is proved in Lean in the PaperFormalizer toolkit ([commit `9b008cc`](https://github.com/eulogica/PaperFormalizerToolkit/tree/9b008cc3dce4a77856ce35b39046bc227a2848d9/Toolkit/Foundations), Lean 4.33.0 with Mathlib), in the files `ProjectionKeepingSupport`, `ProjectionKeepingStages`, `ContinuousCodes`, `ReadingStage` and `ReadingGraphs` of `Toolkit/Foundations/Topology` and in the files `ClosedStage`, `SacksNames` and `SacksModel` of `Toolkit/Foundations/SetTheory`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In Lean the names are formed over a universe of types, which replaces the inaccessible cardinal. Not formalised is what {prf:ref}`rem-srm-status` describes, namely the interpretation of {prf:ref}`thm-srm-coded` in the model and the statement on formal proofs.
