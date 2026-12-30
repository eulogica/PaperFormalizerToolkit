---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-nug-construction)=
# The construction of the universal valued Abelian groups

Two finite Abelian groups with invariant metrics embed isometrically into a third one: take the direct sum with the metric that adds the distances of the coordinates. If the two groups have a common subgroup on which the metrics agree, one can also arrange that the two copies of the subgroup coincide. As in Fraïssé's construction of homogeneous structures, repeated amalgamation of this kind leads to a countable group in which every isometric homomorphism from a subgroup of a finite group $H$ extends to $H$, provided that the metrics take their values in a fixed countable set $Q$. The group that one wants is the completion of this countable group. It contains finite subgroups with arbitrary real distances, and the extension property has to be proved for them as well.

This is the point where groups are harder than metric spaces. A finite subgroup of the completion cannot simply be moved a little to a subgroup of the countable group: its elements can be approximated, but the approximations need not satisfy the same relations. The solution is to repeat the amalgamation with an error term. Given homomorphisms $\alpha\colon E\to G_1$ and $\beta\colon E\to G_2$ along which the two values differ by at most a semivalue $\gamma$, there is a group that contains $G_1$ and $G_2$ isometrically and in which $\alpha(e)$ and $\beta(e)$ have distance at most $\gamma(e)$ ({prf:ref}`prop-nug-amalgam`). This allows one to pass from an extension with error $\varepsilon$ to an extension with a much smaller error that is close to the first one. In a complete group the successive extensions converge to an exact one ({prf:ref}`thm-nug-exact`).

The universal valued Abelian groups $\mathbb{G}_r(N)$ were constructed by Niemiec {cite}`NiemiecValuedGroups2013`. He proved that they are determined by their finite subgroups ({prf:ref}`thm-nug-characterisation`), that homomorphisms with relatively compact range extend from closed subgroups ({prf:ref}`thm-nug-extension`), and that the metric spaces underlying $\mathbb{G}_r(0)$ and $\mathbb{G}_r(2)$ are Urysohn spaces ({prf:ref}`thm-nug-urysohn`). For $\mathbb{G}_r(2)$ he had proved this earlier {cite}`NiemiecUrysohnExponentTwo2009`. The dynamical properties of the groups $\mathbb{G}_r(N)$ are the subject of the entry on universal valued Abelian groups ([](#sec-uvg-universal-valued-abelian-groups)), whose definitions are used here. This entry contains proofs of the theorems of Niemiec that are used there.

Groups are Abelian and written additively. Values, semivalues, completions and the classes $\mathfrak{G}_r(N)$, for $r\in\{1,\infty\}$ and $N\in\{0,2,3,\ldots\}$, are as in {prf:ref}`def-uvg-value`, {prf:ref}`def-uvg-completion` and {prf:ref}`def-uvg-classes`. If no other notation is introduced, the value of an element $x$ of a valued group is denoted by $|x|$. A valued group that is contained in another one carries the restricted value. If $t$ is a semivalue on $G$, then $\{t=0\}$ is a subgroup, and $t$ induces a value on the quotient $G/\{t=0\}$. We call this valued group the *quotient of $G$ by $t$*. If $c>0$ and $t$ is a semivalue, then so is $\min\{c,t\}$, and it defines the same topology.

This entry contains:

- [](#sec-nug-gluing): common extensions of two valued groups, with and without an error term ({prf:ref}`prop-nug-amalgam` and {prf:ref}`lem-nug-amalgamation`), and the embedding of a group into one with a dense set of elements of finite order ({prf:ref}`thm-nug-torsion-enlargement`);

- [](#sec-nug-extension): finite and approximate extension properties, and how to pass from one to the other ({prf:ref}`prop-nug-dense` and {prf:ref}`thm-nug-exact`);

- [](#sec-nug-groups): existence, uniqueness and homogeneity of $\mathbb{G}_r(N)$ ({prf:ref}`thm-nug-characterisation`) and the approximate criterion ({prf:ref}`thm-nug-criterion`);

- [](#sec-nug-compact): the extension of homomorphisms with relatively compact range ({prf:ref}`thm-nug-extension`);

- [](#sec-nug-urysohn): one-point extensions and Urysohn spaces ({prf:ref}`thm-nug-metric-homogeneity` and {prf:ref}`thm-nug-urysohn`).

(sec-nug-gluing)=
## Gluing valued groups

:::{prf:lemma} The glued semivalue
:label: lem-nug-glue

Let $G_1$, $G_2$ and $E$ be Abelian groups with semivalues $p_1$, $p_2$ and $\gamma$, and let $\alpha\colon E\to G_1$ and $\beta\colon E\to G_2$ be homomorphisms. The function

$$
s(x,y)=\inf_{e\in E}\bigl(p_1(x-\alpha(e))+\gamma(e)+p_2(y+\beta(e))\bigr)
$$

is a semivalue on $G_1\oplus G_2$ with the following properties.

- (a) $s(x,y)\leq p_1(x)+p_2(y)$ and $s(\alpha(e),-\beta(e))\leq\gamma(e)$ for all $x\in G_1$, $y\in G_2$ and $e\in E$.

- (b) If $p_1(\alpha(e))\leq p_2(\beta(e))+\gamma(e)$ for all $e\in E$, then $s(x,0)=p_1(x)$ for all $x\in G_1$.

- (c) If $p_2(\beta(e))\leq p_1(\alpha(e))+\gamma(e)$ for all $e\in E$, then $s(0,y)=p_2(y)$ for all $y\in G_2$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.glueSeminorm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/Glue.lean#L39-L66); Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.glueSeminorm_le_add`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/Glue.lean#L80-L81); Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.glueSeminorm_diag_le`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/Glue.lean#L85-L86); Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.glueSeminorm_inl`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/Glue.lean#L91-L98); Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.glueSeminorm_inr`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/Glue.lean#L103-L110).
:::

:::{prf:proof}

Replacing $e$ by $-e$ gives $s(-x,-y)=s(x,y)$. For $e,e'\in E$ the triangle inequality gives

$$
s(x+x',y+y')\leq p_1(x-\alpha(e))+\gamma(e)+p_2(y+\beta(e))+p_1(x'-\alpha(e'))+\gamma(e')+p_2(y'+\beta(e')),
$$

because the element $e+e'$ is one of those over which the infimum for $s(x+x',y+y')$ is taken. So $s$ is subadditive, and $s(0,0)=0$. The two inequalities in (a) follow by considering the elements $0$ and $e$ of $E$.

For (b) we have $s(x,0)\leq p_1(x)$ by (a), and

$$
p_1(x)\leq p_1(x-\alpha(e))+p_1(\alpha(e))\leq p_1(x-\alpha(e))+\gamma(e)+p_2(\beta(e))\qquad\text{for all }e\in E.
$$

The proof of (c) is the same with the two groups exchanged.
:::

:::{prf:proposition} Common extensions with an error term
:label: prop-nug-amalgam

Let $G_1$ and $G_2$ belong to $\mathfrak{G}_r(N)$, let $\alpha\colon E\to G_1$ and $\beta\colon E\to G_2$ be homomorphisms of Abelian groups, and let $\gamma$ be a semivalue on $E$ with

$$
\bigl|\,|\alpha(e)|-|\beta(e)|\,\bigr|\leq\gamma(e)\qquad\text{for all }e\in E.
$$

There are a group $D\in\mathfrak{G}_r(N)$ and isometric homomorphisms $w_1\colon G_1\to D$ and $w_2\colon G_2\to D$ such that $D=w_1(G_1)+w_2(G_2)$ and $|w_1(\alpha(e))-w_2(\beta(e))|\leq\gamma(e)$ for all $e\in E$.

If only $|\beta(e)|\leq|\alpha(e)|+\gamma(e)$ is assumed for $e\in E$, the same holds, except that $|w_1(x)|\leq|x|$ for $x\in G_1$ replaces the condition that $w_1$ is isometric.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exists_class_extension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/Glue.lean#L311-L329); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.NiemiecUniversalGroups260925151v1.exists_class_amalgam`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/Glue.lean#L255-L305).
:::

:::{prf:proof}

Let $s$ be the glued semivalue of {prf:ref}`lem-nug-glue`, and let $t=\min\{1,s\}$ if $r=1$ and $t=s$ if $r=\infty$. Let $D$ be the quotient of $G_1\oplus G_2$ by $t$, and let $w_1$ and $w_2$ be the restrictions of the quotient map. In the case $r=1$ the values of $G_1$ and $G_2$ are bounded by $1$, so by parts (b) and (c) of the lemma $w_1$ and $w_2$ are isometric, and under the weaker assumption $w_2$ is. The other assertions about $w_1$ and $w_2$ follow from part (a).

It remains to see that $D$ belongs to $\mathfrak{G}_r(N)$. Since $|w_1(x)+w_2(y)|\leq|x|+|y|$, the group $D$ is a continuous image of $G_1\times G_2$ and is separable, and $|n(w_1(x)+w_2(y))|/n\leq|nx|/n+|ny|/n$ tends to $0$ as $n\to\infty$. If $NG_1=0$ and $NG_2=0$, then $ND=0$. If $r=1$, the value of $D$ is bounded by $1$.
:::

We shall regard $G_1$ and $G_2$ as subgroups of $D$ when $w_1$ and $w_2$ are isometric. Then $\alpha(e)-\beta(e)$ is an element of $D$ of value at most $\gamma(e)$. In particular $\alpha(e)=\beta(e)$ in $D$ if $\gamma(e)=0$. If $\gamma=0$, the proposition is an exact amalgamation. It has the following refinement for finite groups.

:::{prf:lemma} Amalgamation, Lemma 2.19 of {cite}`NiemiecValuedGroups2013`
:label: lem-nug-amalgamation

Let $\varphi_1\colon G_0\to G_1$ and $\varphi_2\colon G_0\to G_2$ be isometric homomorphisms between groups of the class $\mathfrak{G}_r(N)$. There are a group $D\in\mathfrak{G}_r(N)$ and isometric homomorphisms $\psi_1\colon G_1\to D$ and $\psi_2\colon G_2\to D$ with $\psi_1\circ\varphi_1=\psi_2\circ\varphi_2$. If $G_1$ and $G_2$ are finite, then $D$ can be chosen finite. If moreover the values of $G_1$ and $G_2$ belong to a set $Q\subseteq[0,\infty)$ with $0\in Q$ and $Q+Q\subseteq Q$, then $D$ can be chosen such that its values belong to $Q$ as well.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.valuedAmalgamation_holds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/AmalgamationProof.lean#L91-L165).
:::

:::{prf:proof}

Apply {prf:ref}`prop-nug-amalgam` with $E=G_0$, $\alpha=\varphi_1$, $\beta=\varphi_2$ and $\gamma=0$. The group $D=\psi_1(G_1)+\psi_2(G_2)$ is finite if $G_1$ and $G_2$ are finite.

Assume that $G_1$ and $G_2$ are finite with values in $Q$. Then $E$ is finite, the infimum that defines the glued semivalue $s$ is a minimum, and $s$ takes its values in $Q$. This proves the last assertion for $r=\infty$. If $r=1$, let $c\leq1$ be the largest value of an element of $G_1$ or $G_2$. It belongs to $Q$. We replace $\min\{1,s\}$ by $\min\{c,s\}$ in the proof of {prf:ref}`prop-nug-amalgam`. The values of $G_1$ and $G_2$ are bounded by $c$, so $\psi_1$ and $\psi_2$ are still isometric. (If $c=0$, all groups are trivial.)
:::

The second part of {prf:ref}`prop-nug-amalgam` is used to embed a group without elements of finite order into a group in which these elements are dense. For example, let $G=\mathbb{Z}$ with a value bounded by $1$. Every multiple $k\cdot 1$ with $k$ large has a value that is small compared with $|k|$. So the value of $G$ is dominated by the sum of $\varepsilon|k|$ and a value on a finite cyclic group.

:::{prf:lemma} Multiples of an element
:label: lem-nug-multiples

Let $x$ be an element of a valued Abelian group with $\lim_{n\to\infty}|nx|/n=0$, and let $\varepsilon>0$. There are $m\geq1$ and $M\geq0$ such that $|kx|\leq\varepsilon|k|$ for all $k\in m\mathbb{Z}$ and $|kx|\leq M+\varepsilon|k|$ for all $k\in\mathbb{Z}$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exists_mod_bound`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/TorsionEnlargement.lean#L68-L103).
:::

:::{prf:proof}

Choose $m\geq1$ with $|jx|\leq\varepsilon j$ for all $j\geq m$, and let $M=\sum_{j<m}|jx|$. If $|k|\geq m$, then $|kx|\leq\varepsilon|k|$. If $|k|<m$, then $|kx|\leq M$, and $k\in m\mathbb{Z}$ only if $k=0$.
:::

:::{prf:theorem} Density of the elements of finite order, Theorem 2.12 of {cite}`NiemiecValuedGroups2013`
:label: thm-nug-torsion-enlargement

Every group in $\mathfrak{G}_r(0)$ embeds isometrically into a group in $\mathfrak{G}_r(0)$ in which the elements of finite order are dense.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exists_torsion_enlargement`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/TorsionEnlargement.lean#L123-L196).
:::

:::{prf:proof}

It is enough to treat the case $r=\infty$: if $G$ is contained in a group $D$ as required and the value of $G$ is bounded by $1$, replace the value of $D$ by $\min\{1,|\cdot|\}$.

Let $(a_n,\varepsilon_n)_{n\in\mathbb{N}}$ be a sequence in which all pairs $(d,1/j)$ occur, where $d$ runs through a countable dense subset of $G$ and $j\geq1$. Let $m_n$ and $M_n$ be the numbers given by {prf:ref}`lem-nug-multiples` for $a_n$ and $\varepsilon_n$. On the group $E=\bigoplus_{n\in\mathbb{N}}\mathbb{Z}$ consider the semivalues

$$
t(e)=\sum_{n:\,m_n\nmid e_n}M_n,\qquad\gamma(e)=\sum_n\varepsilon_n|e_n|
$$

and the homomorphism $\beta\colon E\to G$, $\beta(e)=\sum_ne_na_n$. Let $\alpha\colon E\to B$ be the quotient of $E$ by $t$. Every element of $B$ has finite order, because $t$ vanishes on $m_n\mathbb{Z}$ in the $n$-th coordinate. As $B$ is countable, it belongs to $\mathfrak{G}_\infty(0)$ by {prf:ref}`lem-uvg-torsion-class-o-zero`. The lemma on multiples gives $|\beta(e)|\leq t(e)+\gamma(e)=|\alpha(e)|+\gamma(e)$.

By the second part of {prf:ref}`prop-nug-amalgam` there are $D\in\mathfrak{G}_\infty(0)$, a homomorphism $w_1\colon B\to D$ and an isometric homomorphism $w_2\colon G\to D$ such that $D=w_1(B)+w_2(G)$ and $|w_1(\alpha(e))-w_2(\beta(e))|\leq\gamma(e)$. The closure $T$ of the set of elements of finite order of $D$ is a subgroup that contains $w_1(B)$. If $e$ is the $n$-th unit vector of $E$, then $\beta(e)=a_n$ and $\gamma(e)=\varepsilon_n$. So the distance of $w_2(a_n)$ and $T$ is at most $\varepsilon_n$. By the choice of the sequence, $w_2(d)\in T$ for all $d$ in a dense subset of $G$. Therefore $w_2(G)\subseteq T$ and $D=T$.
:::

(sec-nug-extension)=
## Extension properties

:::{prf:definition} Extension properties
:label: def-nug-extension-properties

A valued Abelian group $X$ has the *finite extension property* for $\mathfrak{G}_r(N)$ if for every finite $H\in\mathfrak{G}_r(N)$ and every subgroup $K$ of $H$ each isometric homomorphism $\varphi\colon K\to X$ extends to an isometric homomorphism $\psi\colon H\to X$. It has the *approximate extension property* for $\mathfrak{G}_r(N)$ if for all such $H$, $K$ and $\varphi$ and all $\varepsilon>0$ there is a homomorphism $\psi\colon H\to X$ with

$$
\bigl|\,|\psi(h)|-|h|\,\bigr|\leq\varepsilon\quad(h\in H)\qquad\text{and}\qquad|\psi(k)-\varphi(k)|\leq\varepsilon\quad(k\in K).
$$

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.HasFiniteExtension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/FiniteExtensionProperty.lean#L21-L24); Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.HasApproximateExtension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/FiniteExtensionProperty.lean#L29-L33).
:::

The countable groups that one can construct directly have extension properties only for finite groups with values in a given set $Q$. So the values of a finite group have to be changed a little, without changing those on a subgroup that already belong to $Q$.

:::{prf:lemma} Rounding a value
:label: lem-nug-rounding

Let $p$ be a value on a finite Abelian group $D$, let $K$ be a subgroup of $D$, and let $Q$ be a dense subset of $[0,\infty)$ with $Q+Q\subseteq Q$ and $p(K)\subseteq Q$. For every $\delta>0$ there is a value $q$ on $D$ with $q(D)\subseteq Q$, $q|_K=p|_K$ and $|q(d)-p(d)|\leq\delta$ for all $d\in D$. If $p\leq1$, then one can choose $q\leq1$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exists_round_norm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/RoundValues.lean#L143-L190).
:::

:::{prf:proof}

Choose for every number $a\in p(D)$ an element of $Q$ strictly between $a+\delta/2$ and $a+\delta$. This gives a function $w\colon D\to Q$ with $w(-d)=w(d)$ and $p(d)+\delta/2<w(d)<p(d)+\delta$. Let

$$
m(d)=\min_{k\in K}\bigl(p(k)+w(d-k)\bigr),\qquad q(d)=\begin{cases}p(d)&\text{if }d\in K,\\ m(d)&\text{if }d\notin K.\end{cases}
$$

Then $m(d)\in Q$ and $p(d)+\delta/2\leq m(d)\leq p(d)+\delta$. So $q$ takes its values in $Q$, it satisfies $p\leq q\leq p+\delta$, and $q(-d)=q(d)$. We show that $q(x+y)\leq q(x)+q(y)$. This is clear if $x+y\in K$, as $q=p$ on $K$ and $q\geq p$. Assume that $x+y\notin K$. If $x\in K$, then $m(x+y)\leq p(x)+m(y)$ by the definition of $m$, and the case $y\in K$ is the same. If neither $x$ nor $y$ belongs to $K$, choose $k,k'\in K$ with $m(x)=p(k)+w(x-k)$ and $m(y)=p(k')+w(y-k')$. Then

$$
\begin{aligned}
m(x+y)&\leq p(k+k')+w(x+y-k-k')\\
&<p(k)+p(k')+p(x-k)+p(y-k')+\delta\\
&<p(k)+w(x-k)+p(k')+w(y-k')=m(x)+m(y).
\end{aligned}
$$

If $p\leq1$, there is $c\in Q$ with $0<c\leq1$, $c\geq1-\delta$ and $c\geq p(k)$ for all $k\in K$: take $c=1$ if $1\in p(K)$, and choose $c<1$ by the density of $Q$ otherwise. The function $\min\{c,q\}$ is a value with the required properties.
:::

:::{prf:proposition} Passing to the completion
:label: prop-nug-dense

Let $Q$ be a dense subset of $[0,\infty)$ with $Q+Q\subseteq Q$. Let $G\in\mathfrak{G}_r(N)$ be a valued group with values in $Q$ in which the elements of finite order are dense. Assume that for every finite $H\in\mathfrak{G}_r(N)$ with values in $Q$, every subgroup $K$ of $H$, every isometric homomorphism $\varphi\colon K\to G$ and every $\varepsilon\in(0,1)$ there is an $\varepsilon$-almost isometric homomorphism $\psi\colon H\to G$ with $|\psi(k)-\varphi(k)|\leq\varepsilon$ for all $k\in K$. Then the completion of $G$ belongs to $\mathfrak{G}_r(N)$ and has the approximate extension property for $\mathfrak{G}_r(N)$.

Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.NiemiecUniversalGroups260925151v1.hasApproximateExtension_of_dense`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/FiniteExtensionProperty.lean#L147-L239); Formalised in part in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.InNormedClass.of_denseRange`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/NiemiecCharacterization.lean#L26-L54).
:::

:::{prf:proof}

Let $X$ be the completion of $G$. If $x\in X$ and $y\in G$, then $|nx|/n\leq|ny|/n+|x-y|$. So $\limsup_n|nx|/n\leq|x-y|$, and since $G$ is dense in $X$, the group $X$ is of class $\mathcal{O}_0$. The other conditions for $X\in\mathfrak{G}_r(N)$ are clear.

Let $H\in\mathfrak{G}_r(N)$ be finite, let $K$ be a subgroup of $H$, let $\varphi\colon K\to X$ be an isometric homomorphism and $\varepsilon>0$. Let $M$ be the largest value of an element of $H$, and choose $\delta\in(0,1)$ with $\delta(M+6)\leq\varepsilon$. For every $k\in K$ there is an element $t_k\in G$ of finite order with $|\varphi(k)-t_k|\leq\delta$. The subgroup $F$ of $G$ generated by these elements is finite.

By {prf:ref}`prop-nug-amalgam` with $E=K$ and $\gamma=0$ there is a group in $\mathfrak{G}_r(N)$ that contains $H$ and $X$ isometrically and in which $k=\varphi(k)$ for all $k\in K$. Let $D=H+F$ in this group. It is a finite group in $\mathfrak{G}_r(N)$, and the values of the elements of $F$ belong to $Q$. Let $q$ be the value on $D$ that is given by {prf:ref}`lem-nug-rounding` for the subgroup $F$ and the number $\delta$. By {prf:ref}`lem-uvg-torsion-class-o-zero` the group $(D,q)$ belongs to $\mathfrak{G}_r(N)$, and its values are in $Q$. By assumption there is a homomorphism $v\colon D\to G$ that is $\delta$-almost isometric for $q$ and satisfies $|v(f)-f|\leq\delta$ for $f\in F$. For $d\in D$ this gives

$$
\bigl|\,|v(d)|-|d|\,\bigr|\leq\delta q(d)+\delta\leq\delta(|d|+2).
$$

Let $\psi$ be the restriction of $v$ to $H$. The estimate shows that $|\psi(h)|$ and $|h|$ differ by at most $\delta(M+2)\leq\varepsilon$ for $h\in H$. If $k\in K$, then $|k-t_k|\leq\delta$ in $D$, so $|v(k-t_k)|\leq\delta+\delta(\delta+2)\leq4\delta$ and

$$
|\psi(k)-\varphi(k)|\leq|v(k-t_k)|+|v(t_k)-t_k|+|t_k-\varphi(k)|\leq6\delta\leq\varepsilon.\qedhere
$$
:::

:::{prf:lemma} Improving an approximate extension
:label: lem-nug-improve

Let $X\in\mathfrak{G}_r(N)$ have the approximate extension property for $\mathfrak{G}_r(N)$. Let $K$ be a subgroup of a finite group $H\in\mathfrak{G}_r(N)$, let $\varphi\colon K\to X$ be an isometric homomorphism, and let $\psi\colon H\to X$ be a homomorphism such that

$$
\bigl|\,|\psi(h)|-|h|\,\bigr|\leq\varepsilon\quad(h\in H)\qquad\text{and}\qquad|\psi(k)-\varphi(k)|\leq\varepsilon\quad(k\in K)
$$

for some $\varepsilon\geq0$. For every $\delta>0$ there is a homomorphism $\psi'\colon H\to X$ that satisfies these inequalities with $\delta$ in place of $\varepsilon$, and $|\psi'(h)-\psi(h)|\leq2\varepsilon+2\delta$ for all $h\in H$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exists_better_extension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/FiniteExtensionProperty.lean#L250-L317).
:::

:::{prf:proof}

Let $E=K\oplus H$, $\alpha(k,h)=k+h\in H$ and $\beta(k,h)=\varphi(k)+\psi(h)\in X$, and let $\gamma$ be the semivalue on $E$ with $\gamma(k,0)=0$ and $\gamma(k,h)=2\varepsilon$ for $h\neq0$. The numbers $|\alpha(k,h)|$ and $|\beta(k,h)|$ differ by at most $\gamma(k,h)$. For $h=0$ this holds because $\varphi$ is isometric. In general $\beta(k,h)$ differs from $\psi(k+h)$ by an element of value at most $\varepsilon$, and $|\psi(k+h)|$ differs from $|k+h|$ by at most $\varepsilon$.

By {prf:ref}`prop-nug-amalgam` there is a group in $\mathfrak{G}_r(N)$ that contains $H$ and $X$ isometrically such that $k=\varphi(k)$ for $k\in K$ and $|h-\psi(h)|\leq2\varepsilon$ for $h\in H$. In this group consider the finite subgroups $P=\varphi(K)+\psi(H)\subseteq X$ and $D=H+P$. The approximate extension property for $D$ and the inclusion of $P$ into $X$ gives a homomorphism $v\colon D\to X$ with $\bigl|\,|v(d)|-|d|\,\bigr|\leq\delta$ for $d\in D$ and $|v(x)-x|\leq\delta$ for $x\in P$. Let $\psi'$ be the restriction of $v$ to $H$. For $k\in K$ we have $|\psi'(k)-\varphi(k)|=|v(\varphi(k))-\varphi(k)|\leq\delta$. For $h\in H$ we have

$$
|\psi'(h)-\psi(h)|\leq|v(h-\psi(h))|+|v(\psi(h))-\psi(h)|\leq(2\varepsilon+\delta)+\delta.\qedhere
$$
:::

:::{prf:theorem} Exact extensions
:label: thm-nug-exact

If a complete valued group $X\in\mathfrak{G}_r(N)$ has the approximate extension property for $\mathfrak{G}_r(N)$, then it has the finite extension property for $\mathfrak{G}_r(N)$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.HasApproximateExtension.hasFiniteExtension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/FiniteExtensionProperty.lean#L321-L358).
:::

:::{prf:proof}

Let $K\subseteq H$ and $\varphi\colon K\to X$ be as in {prf:ref}`def-nug-extension-properties`. By {prf:ref}`lem-nug-improve` there are homomorphisms $\psi_n\colon H\to X$ that satisfy the two inequalities of this definition with $\varepsilon=2^{-n}$, and $|\psi_{n+1}(h)-\psi_n(h)|\leq2\cdot2^{-n}+2\cdot2^{-n-1}=3\cdot2^{-n}$ for all $h\in H$. As $X$ is complete, the limit $\psi(h)=\lim_n\psi_n(h)$ exists. The map $\psi$ is an isometric homomorphism that extends $\varphi$.
:::

(sec-nug-groups)=
## Existence and uniqueness

:::{prf:theorem} Homogeneity
:label: thm-nug-homogeneity

Let $X$ and $Y$ be complete groups in $\mathfrak{G}_r(N)$ in which the elements of finite order are dense and which have the finite extension property for $\mathfrak{G}_r(N)$. Every isometric isomorphism from a finite subgroup of $X$ onto a finite subgroup of $Y$ extends to an isometric isomorphism of $X$ onto $Y$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.IsoGraph.exists_equiv_of_finite`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/BackAndForth.lean#L167-L197).
:::

:::{prf:proof}

Let $(a_n)$ and $(b_n)$ be dense sequences of elements of finite order in $X$ and $Y$. Let $\varphi_0\colon K_0\to L_0$ be the given isomorphism. We construct finite subgroups $K_0\subseteq K_1\subseteq\cdots$ of $X$ and $L_0\subseteq L_1\subseteq\cdots$ of $Y$ and isometric isomorphisms $\varphi_n\colon K_n\to L_n$ that extend each other, such that $a_n\in K_{2n+1}$ and $b_n\in L_{2n+2}$. Given $\varphi_{2n}$, let $K_{2n+1}$ be the subgroup generated by $K_{2n}$ and $a_n$. It is finite, and by the finite extension property of $Y$ the map $\varphi_{2n}$ extends to an isometric homomorphism on $K_{2n+1}$. Let $L_{2n+1}$ be its image. In the next step the same argument is applied to $\varphi_{2n+1}^{-1}$ and $b_n$.

The union of the maps $\varphi_n$ is an isometric isomorphism between dense subgroups of $X$ and $Y$. As $X$ and $Y$ are complete, it extends to an isometric isomorphism of $X$ onto $Y$.
:::

:::{prf:proposition} Two descriptions
:label: prop-nug-descriptions

For a complete valued group $X\in\mathfrak{G}_r(N)$ the following are equivalent.

- (i) The elements of finite order are dense in $X$, and $X$ has the finite extension property for $\mathfrak{G}_r(N)$.

- (ii) The elements of finite order are dense in $X$, every finite group in $\mathfrak{G}_r(N)$ embeds isometrically into $X$, and every isometric isomorphism between finite subgroups of $X$ extends to an isometric automorphism of $X$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.universalGroupSpecification_of_extension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/NiemiecCharacterization.lean#L158-L170); Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.UniversalGroupSpecification.hasFiniteExtension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/NiemiecCharacterization.lean#L188-L194).
:::

:::{prf:proof}

If (i) holds, the finite extension property for the trivial subgroup gives the embeddings, and {prf:ref}`thm-nug-homogeneity` with $Y=X$ gives the automorphisms. Assume that (ii) holds. Let $K$ be a subgroup of a finite group $H\in\mathfrak{G}_r(N)$, and let $\varphi\colon K\to X$ be an isometric homomorphism. There is an isometric homomorphism $e\colon H\to X$. The isometric isomorphism $\varphi\circ(e|_K)^{-1}$ from $e(K)$ to $\varphi(K)$ extends to an isometric automorphism $F$ of $X$. Then $F\circ e$ is an isometric extension of $\varphi$ to $H$.
:::

:::{prf:theorem} Niemiec, Theorem 1.1 of {cite}`NiemiecValuedGroups2013`
:label: thm-nug-characterisation

For every $r\in\{1,\infty\}$ and $N\in\{0,2,3,\ldots\}$ there is a complete group in $\mathfrak{G}_r(N)$ that satisfies the equivalent conditions of {prf:ref}`prop-nug-descriptions`. It is unique up to isometric isomorphism.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exists_universalGroup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/NiemiecCharacterization.lean#L246-L270); Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.UniversalGroupSpecification.isometricAddEquiv`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/NiemiecCharacterization.lean#L198-L207); Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exists_niemiecFamily`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/NiemiecCharacterization.lean#L284-L299).
:::

:::{prf:proof}

The uniqueness follows from {prf:ref}`thm-nug-homogeneity`, applied to the trivial subgroups.

Let $Q$ be the set of non-negative rational numbers. Up to isometric isomorphism there are only countably many finite groups in $\mathfrak{G}_r(N)$ with values in $Q$. We construct finite groups $G_0\subseteq G_1\subseteq\cdots$ of this kind, each contained isometrically in the next one. For given $n$ there are, up to isomorphism, only countably many triples $(H,K,\varphi)$ in which $H\in\mathfrak{G}_r(N)$ is finite with values in $Q$, $K$ is a subgroup of $H$ and $\varphi\colon K\to G_n$ is an isometric homomorphism. We enumerate all triples that belong to the groups $G_n$ in such a way that at the step from $G_i$ to $G_{i+1}$ a triple of some $G_n$ with $n\leq i$ is treated, and every triple is treated at some step. In this step we apply {prf:ref}`lem-nug-amalgamation` to the inclusion $K\subseteq H$ and the map $\varphi\colon K\to G_n\subseteq G_i$. The amalgam is the group $G_{i+1}$. It contains $G_i$, and $\varphi$ extends to an isometric homomorphism $H\to G_{i+1}$.

Let $G$ be the union of the groups $G_i$. It is a countable group with values in $Q$, all its elements have finite order, and by {prf:ref}`lem-uvg-torsion-class-o-zero` it belongs to $\mathfrak{G}_r(N)$. If $K$ is a subgroup of a finite group $H\in\mathfrak{G}_r(N)$ with values in $Q$, then the range of an isometric homomorphism $\varphi\colon K\to G$ is contained in some $G_n$, and $\varphi$ extends to an isometric homomorphism on $H$. By {prf:ref}`prop-nug-dense` the completion of $G$ belongs to $\mathfrak{G}_r(N)$ and has the approximate extension property, and by {prf:ref}`thm-nug-exact` it has the finite extension property. Its elements of finite order are dense.
:::

The group in {prf:ref}`thm-nug-characterisation` is Niemiec's group $\mathbb{G}_r(N)$ of {prf:ref}`def-uvg-niemiec-group`. For $N\geq2$ the condition on the elements of finite order is satisfied by every group in $\mathfrak{G}_r(N)$, and condition (ii) is the list of properties in {prf:ref}`thm-uvg-niemiec-characterisation`. The group $G$ in the proof was obtained by a construction with many choices. By the next theorem the choices do not matter.

:::{prf:theorem} Niemiec's criterion, Proposition 3.10(C) of {cite}`NiemiecValuedGroups2013`
:label: thm-nug-criterion

If $Q$ is an admissible set and $G$ satisfies the hypotheses of {prf:ref}`prop-nug-dense`, then the completion of $G$ is isometrically isomorphic to $\mathbb{G}_r(N)$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.niemiecApproximateCharacterization_holds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/NiemiecCharacterization.lean#L303-L312).
:::

:::{prf:proof}

By {prf:ref}`prop-nug-dense` and {prf:ref}`thm-nug-exact` the completion is a complete group in $\mathfrak{G}_r(N)$ with the finite extension property, and its elements of finite order are dense. So the assertion follows from the uniqueness in {prf:ref}`thm-nug-characterisation`.
:::

(sec-nug-compact)=
## Homomorphisms with relatively compact range

The finite extension property concerns homomorphisms on finite groups. In this section the finite group $K$ is replaced by an arbitrary group $K$ whose image is totally bounded.

:::{prf:lemma} Adding a finite group
:label: lem-nug-compact-step

Let $X\in\mathfrak{G}_r(N)$ be complete, with the finite extension property for $\mathfrak{G}_r(N)$ and with a dense set of elements of finite order. Let $L\in\mathfrak{G}_r(N)$, let $K$ be a subgroup of $L$ and let $H$ be a finite subgroup of $L$. Every isometric homomorphism $\varphi\colon K\to X$ with totally bounded range extends to an isometric homomorphism $K+H\to X$, and the range of the extension is totally bounded.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exists_compact_extension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/CompactExtension.lean#L149-L183); Formalised in part in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exists_approximate_compact_extension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/CompactExtension.lean#L67-L102); Formalised in part in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exists_better_compact_extension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/CompactExtension.lean#L107-L145).
:::

:::{prf:proof}

We look for a homomorphism $\psi\colon H\to X$ with

$$
|\varphi(k)+\psi(h)|=|k+h|\qquad(k\in K,\ h\in H).
$$

Then $k+h\mapsto\varphi(k)+\psi(h)$ is a well-defined isometric homomorphism on $K+H$, and its range is the union of finitely many translates of $\varphi(K)$. For $\varepsilon\geq0$ let us say that $\psi$ has error at most $\varepsilon$ if the two sides of the equation differ by at most $\varepsilon$ for all $k$ and $h$.

*Step 1. For every $\varepsilon>0$ there is a homomorphism $\psi\colon H\to X$ with error at most $\varepsilon$.* As $\varphi(K)$ is totally bounded and the elements of finite order are dense, there is a finite set of elements of finite order such that every $\varphi(k)$ has distance at most $\varepsilon/2$ from one of them. Let $P$ be the subgroup of $X$ generated by this set. It is finite. By {prf:ref}`prop-nug-amalgam` there is a group in $\mathfrak{G}_r(N)$ that contains $L$ and $X$ isometrically such that $k=\varphi(k)$ for $k\in K$. By the finite extension property, applied to the finite subgroup $H+P$ of this group, there is an isometric homomorphism $\tau\colon H+P\to X$ with $\tau(x)=x$ for $x\in P$. Let $\psi=\tau|_H$. If $|\varphi(k)-x|\leq\varepsilon/2$ with $x\in P$, then $|\varphi(k)+\psi(h)|$ differs by at most $\varepsilon/2$ from $|x+\tau(h)|=|x+h|$, and this number differs by at most $\varepsilon/2$ from $|\varphi(k)+h|=|k+h|$.

*Step 2. If $\psi\colon H\to X$ has error at most $\varepsilon$, then for every $\delta>0$ there is a homomorphism $\psi'\colon H\to X$ with error at most $\delta$ and $|\psi'(h)-\psi(h)|\leq\varepsilon+\delta$ for all $h\in H$.* Let $E=K\oplus H$, $\alpha(k,h)=k+h\in L$ and $\beta(k,h)=\varphi(k)+\psi(h)\in X$, and let $\gamma(k,0)=0$ and $\gamma(k,h)=\varepsilon$ for $h\neq0$. By {prf:ref}`prop-nug-amalgam` there is a group $D\in\mathfrak{G}_r(N)$ that contains $L$ and $X$ isometrically such that $k=\varphi(k)$ for $k\in K$ and $|h-\psi(h)|\leq\varepsilon$ for $h\in H$. The subgroup $K'=\varphi(K)+\psi(H)$ of $X\subseteq D$ is totally bounded. We apply Step 1 to $D$ in place of $L$, to the subgroup $K'$ with the inclusion $K'\to X$, and to the finite subgroup $H\subseteq L\subseteq D$. So there is a homomorphism $\psi'\colon H\to X$ such that $|x+\psi'(h)|$ and $|x+h|$ differ by at most $\delta$ for all $x\in K'$ and $h\in H$. For $x=\varphi(k)$ this shows that $\psi'$ has error at most $\delta$. For $x=-\psi(h)$ it shows that $|\psi'(h)-\psi(h)|\leq|h-\psi(h)|+\delta\leq\varepsilon+\delta$.

By the two steps there are homomorphisms $\psi_n\colon H\to X$ with error at most $2^{-n}$ and $|\psi_{n+1}(h)-\psi_n(h)|\leq2\cdot2^{-n}$. Their limit is the required homomorphism.
:::

:::{prf:proposition} Isometric extensions
:label: prop-nug-isometric-extension

Let $X$ be as in {prf:ref}`lem-nug-compact-step`, let $L\in\mathfrak{G}_r(N)$ and let $K$ be a subgroup of $L$. Every isometric homomorphism $\varphi\colon K\to X$ with totally bounded range extends to an isometric homomorphism $L\to X$.

Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.NiemiecUniversalGroups260925151v1.exists_extension_of_seminorm`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/ExtensionTheorem.lean#L26-L52); Formalised in part in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.IsoGraph.exists_isometric_extension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/CompactExtension.lean#L188-L226).
:::

:::{prf:proof}

We may assume that the elements of finite order are dense in $L$. For $N\geq2$ this holds for every group in $\mathfrak{G}_r(N)$, and for $N=0$ we replace $L$ by the group of {prf:ref}`thm-nug-torsion-enlargement`. Let $(a_n)_{n\in\mathbb{N}}$ be a dense sequence of elements of finite order in $L$. By repeated application of {prf:ref}`lem-nug-compact-step` to the finite cyclic groups generated by the elements $a_n$, we obtain an isometric homomorphism on the subgroup generated by $K$ and all $a_n$. This subgroup is dense, and $X$ is complete.
:::

To treat homomorphisms that are not isometric, one changes the value on the larger group.

:::{prf:lemma} Extension of semivalues, Lemma 2.7 of {cite}`NiemiecValuedGroups2013`
:label: lem-nug-semivalue

Let $H$ be a valued Abelian group with value $p$, let $K$ be a closed subgroup of $H$, and let $s$ be a continuous semivalue on $K$ with $s\leq M$ for some $M>0$. There is a continuous semivalue $t$ on $H$ with $t|_K=s$, $t\leq M$ and $\{t=0\}\subseteq K$. If $s$ defines the topology of $K$, then $t$ defines the topology of $H$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exists_seminorm_extension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/ExtensionTheorem.lean#L143-L241).
:::

:::{prf:proof}

For $x\in H$ let

$$
w(x)=\min\{1,p(x)\}+\inf\bigl\{a+b\,p(x)\bigm|a,b\geq0\text{ and }s(k)\leq a+b\,p(k)\text{ for all }k\in K\bigr\}.
$$

The pair $(M,0)$ is one of the pairs $(a,b)$ that are allowed. The infimum is subadditive in $x$: if $(a,b)$ and $(a',b')$ are allowed and $b\leq b'$, then $a+b\,p(x+y)\leq(a+b\,p(x))+(a'+b'p(y))$. It is also small when $p(x)$ is small. For let $\varepsilon>0$ and choose $\delta>0$ with $s(k)<\varepsilon/2$ for $p(k)<\delta$. Then the pair $(\varepsilon/2,M/\delta)$ is allowed. So $w$ is a continuous semivalue on $H$, and $s\leq w$ on $K$.

Let

$$
t_0(x)=\inf_{k\in K}\bigl(w(x-k)+s(k)\bigr),\qquad t=\min\{M,t_0\}.
$$

The function $t_0$ is a semivalue, and $t_0\leq w$, so $t_0$ is continuous. If $x\in K$, then $s(x)\leq s(x-k)+s(k)\leq w(x-k)+s(k)$ for all $k\in K$, so $t_0(x)=s(x)$. Therefore $t|_K=s$. If $t(x)=0$, then $t_0(x)=0$, and there are elements $k\in K$ for which $w(x-k)$, and hence $p(x-k)$, is arbitrarily small. As $K$ is closed, $x\in K$.

Finally let $s$ define the topology of $K$, and let $\varepsilon\in(0,1)$. There is $\delta\in(0,\varepsilon/2)$ such that $s(k)<\delta$ implies $p(k)<\varepsilon/2$ for $k\in K$. If $t_0(x)<\delta$, choose $k\in K$ with $w(x-k)+s(k)<\delta$. Then $p(x-k)<\varepsilon/2$ and $p(k)<\varepsilon/2$, so $p(x)<\varepsilon$.
:::

:::{prf:theorem} Niemiec's extension theorem, Theorem 1.2 of {cite}`NiemiecValuedGroups2013`
:label: thm-nug-extension

Let $H\in\mathfrak{G}_r(N)$, let $K$ be a closed subgroup of $H$, and let $\varphi\colon K\to\mathbb{G}_r(N)$ be a continuous homomorphism whose range has compact closure. Then $\varphi$ extends to a continuous homomorphism $\Phi\colon H\to\mathbb{G}_r(N)$ with $\ker\Phi=\ker\varphi$. If $\varphi$ is a homeomorphism onto its range, one can choose $\Phi$ with the same property, and if $\varphi$ is isometric, one can choose an isometric homomorphism $\Phi$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.niemiecExtensionProperty_holds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/ExtensionTheorem.lean#L383-L393); Formalised in the PaperFormalizer toolkit, in a more general form, as [`Papers.NiemiecUniversalGroups260925151v1.exists_continuous_extension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/ExtensionTheorem.lean#L255-L344).
:::

:::{prf:proof}

By {prf:ref}`thm-nug-characterisation` the group $X=\mathbb{G}_r(N)$ satisfies the hypotheses of {prf:ref}`lem-nug-compact-step`. If $\varphi$ is isometric, the assertion is {prf:ref}`prop-nug-isometric-extension`.

In general let $s(k)=|\varphi(k)|$ for $k\in K$. This is a continuous semivalue on $K$, and it is bounded by a number $M>0$, which we take to be $1$ if $r=1$. Let $t$ be the semivalue on $H$ given by {prf:ref}`lem-nug-semivalue`, and let $\overline H$ be the quotient of $H$ by $t$. It is separable because $t$ is continuous. Its value is bounded by $M$, so it is of class $\mathcal{O}_0$, and $N\overline H=0$ if $N\geq2$. Therefore $\overline H\in\mathfrak{G}_r(N)$. The map $\varphi$ induces an isometric homomorphism from the image of $K$ in $\overline H$ to $X$, whose range is totally bounded. By {prf:ref}`prop-nug-isometric-extension` it extends to an isometric homomorphism on $\overline H$. The composition with the quotient map is a homomorphism $\Phi\colon H\to X$ that extends $\varphi$ and satisfies $|\Phi(x)|=t(x)$ for $x\in H$. It is continuous, and its kernel $\{t=0\}$ is contained in $K$ and hence equal to $\ker\varphi$. If $\varphi$ is a homeomorphism onto its range, then $s$ defines the topology of $K$. So $t$ defines the topology of $H$, and $\Phi$ is a homeomorphism onto its range.
:::

The condition on the range cannot be omitted. For example, let $H\in\mathfrak{G}_r(N)$ be a group that contains $K=\mathbb{G}_r(N)$ isometrically as a proper subgroup, such as the direct sum of $\mathbb{G}_r(N)$ and a finite cyclic group with a suitable value. The subgroup $K$ is complete and hence closed. But the identity map of $K$ has no extension to an injective homomorphism $H\to\mathbb{G}_r(N)$, since it is already surjective.

(sec-nug-urysohn)=
## Urysohn spaces

A metric space is homogeneous and universal if one can always add one point to a finite subset, with any distances that satisfy the triangle inequality. This observation goes back to Urysohn {cite}`Urysohn1927`, and Katětov based a construction of the Urysohn space on it {cite}`Katetov1988`.

:::{prf:definition} One-point extensions
:label: def-nug-one-point

Let $A$ be a subset of a metric space $(X,d)$. A function $f\colon A\to[0,\infty)$ is a *Katětov function* if

$$
f(a)\leq f(b)+d(a,b)\qquad\text{and}\qquad d(a,b)\leq f(a)+f(b)\qquad\text{for all }a,b\in A.
$$

For $r\in\{1,\infty\}$ the space $X$ has the *one-point extension property* for $r$ if its diameter is at most $r$ and for every finite set $A\subseteq X$ and every Katětov function $f\colon A\to[0,\infty)$ with $f\leq r$ there is a point $x\in X$ with $d(x,a)=f(a)$ for all $a\in A$.

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.IsKatetov`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/MetricBackAndForth.lean#L20-L21); Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.HasPointExtension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/MetricBackAndForth.lean#L26-L28).
:::

If $x$ is a point of a metric space that contains $A$, then $a\mapsto d(x,a)$ is a Katětov function on $A$. Conversely, the values of a Katětov function that vanishes nowhere are the distances of a new point.

:::{prf:theorem} Spaces with the one-point extension property
:label: thm-nug-metric-homogeneity

Let $r\in\{1,\infty\}$. A complete separable metric space of diameter at most $r$ has the one-point extension property for $r$ if and only if it is a Urysohn space of diameter $r$. If $X$ and $Y$ are two such spaces, then every isometry between finite subsets of $X$ and $Y$ extends to an isometry of $X$ onto $Y$. In particular $X$ and $Y$ are isometric.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.HasPointExtension.urysohnSpecification`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/UrysohnGroups.lean#L19-L35); Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.UrysohnSpecification.hasPointExtension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/MetricBackAndForth.lean#L71-L118); Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exists_isometryEquiv_extending`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/MetricBackAndForth.lean#L187-L241).
:::

:::{prf:proof}

Let $X$ and $Y$ be complete separable spaces with the one-point extension property for $r$, let $A\subseteq X$ be finite and let $g\colon A\to Y$ be an isometric map. If $x\in X$, then $g(a)\mapsto d(x,a)$ is a Katětov function on $g(A)$ that is bounded by $r$. So $g$ extends to an isometric map on $A\cup\{x\}$. Starting from $g$ and using dense sequences in $X$ and $Y$ alternately, one obtains an isometry between dense subsets of $X$ and $Y$. It extends to an isometry of $X$ onto $Y$. If one only uses the points of a dense sequence in $X$, the argument needs the one-point extension property of $Y$ alone. So every separable metric space of diameter at most $r$ embeds isometrically into $Y$.

With $Y=X$ this shows that $X$ is a Urysohn space. Its diameter is $r$, because by the one-point extension property for a set with one element there are points of distance $1$, and points of any distance if $r=\infty$.

Conversely, let $X$ be a Urysohn space of diameter $r$, and let $f$ be a Katětov function on a finite set $A\subseteq X$ with $f\leq r$. If $f(a)=0$ for some $a\in A$, then $f(b)=d(a,b)$ for all $b\in A$, and $x=a$ is the required point. Otherwise $A$ together with a new point at distance $f(a)$ from $a$, for all $a\in A$, is a finite metric space of diameter at most $r$. It has an isometric embedding $g$ into $X$. The isometry $g(a)\mapsto a$ from $g(A)$ onto $A$ extends to an isometry of $X$ onto $X$. It maps the image of the new point to the required point $x$.
:::

We show that $\mathbb{G}_r(0)$ and $\mathbb{G}_r(2)$ have the one-point extension property. The main step is to find for a finite group $H$ and a Katětov function $f$ on $H$ a finite group that contains $H$ and an element $b$ with $|b-x|=f(x)$ for all $x\in H$. For $N=2$ there is no choice if $b\notin H$: the group generated by $H$ and $b$ is $H\oplus\mathbb{Z}/2\mathbb{Z}$. For $N=0$ one can give $b$ a large finite order. For $N=3$ such a group need not exist ({prf:ref}`ex-nug-exponent-three`).

:::{prf:lemma} One-point extensions of finite groups, Theorem 2.17 of {cite}`NiemiecValuedGroups2013`
:label: lem-nug-one-point-group

Let $N\in\{0,2\}$, let $H\in\mathfrak{G}_r(N)$ be finite, and let $f\colon H\to(0,\infty)$ be a Katětov function with $f\leq r$. There are a finite group $D\in\mathfrak{G}_r(N)$ that contains $H$ isometrically and an element $b\in D$ with $|b-x|=f(x)$ for all $x\in H$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exists_group_point_extension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/KatetovExtension.lean#L136-L266); Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exists_group_point_extension_two`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/KatetovExtension.lean#L272-L333).
:::

:::{prf:proof}

Let first $N=2$. On $D=H\oplus\mathbb{Z}/2\mathbb{Z}$ let $|(x,0)|=|x|$ and $|(x,1)|=f(x)$. In $H$ we have $x-y=x+y$. So the two inequalities for Katětov functions say that $f(x+y)\leq f(y)+|x|$ and $|x+y|\leq f(x)+f(y)$, and $D$ is a valued group. The element $b=(0,1)$ has the required property.

Now let $N=0$. For $e\in\mathbb{Z}^H$ let

$$
\sigma(e)=\sum_{x\in H}e_x\in\mathbb{Z},\qquad\lambda(e)=\sum_{x\in H}e_xx\in H,\qquad\gamma(e)=\sum_{x\in H}|e_x|f(x).
$$

We need two inequalities.

- (1) *If $\sigma(e)=0$, then $|\lambda(e)|\leq\gamma(e)$.* We use induction on $\sum_x|e_x|$. If $e\neq0$, there are $x,y\in H$ with $e_x>0$ and $e_y<0$. Let $e'$ be obtained from $e$ by subtracting $1$ from $e_x$ and adding $1$ to $e_y$. Then $\sigma(e')=0$, $\lambda(e)=\lambda(e')+(x-y)$ and $\gamma(e)=\gamma(e')+f(x)+f(y)$, and $|x-y|\leq f(x)+f(y)$.

- (2) *If $\sigma(e)=1$, then $f(a)\leq|a-\lambda(e)|+\gamma(e)$ for all $a\in H$.* There is $x\in H$ with $e_x>0$. By (1), applied to $e$ with $e_x$ replaced by $e_x-1$, we have $|\lambda(e)-x|\leq\gamma(e)-f(x)$. So $f(a)\leq f(x)+|a-x|\leq f(x)+|a-\lambda(e)|+\gamma(e)-f(x)$.

Let $c>0$ be the smallest value of $f$, let $M$ be the maximum of all numbers $f(x)$ and $|x|$ for $x\in H$, and choose an integer $l\geq M/c$. Then $\gamma(e)\geq c|\sigma(e)|\geq M$ whenever $|\sigma(e)|\geq l$. Let $m=l+1$, and let $B$ be the group $\mathbb{Z}/m\mathbb{Z}$ in which all elements except $0$ have the value $M$. We glue $B$ and $H$ along $E=\mathbb{Z}^H$ with $\alpha(e)=\sigma(e)+m\mathbb{Z}$, $\beta=\lambda$ and the semivalue $\gamma$. The condition $|\lambda(e)|\leq|\alpha(e)|+\gamma(e)$ holds. For if $m$ does not divide $\sigma(e)$, then $|\alpha(e)|=M$. If $\sigma(e)$ is a multiple of $m$ and different from $0$, then $\gamma(e)\geq M$. If $\sigma(e)=0$, then the condition is (1).

By the second part of {prf:ref}`prop-nug-amalgam` we obtain a finite group $D\in\mathfrak{G}_r(0)$ that contains $H$ isometrically. (If $r=1$, then $M\leq1$, so that $B$ belongs to $\mathfrak{G}_r(0)$ in both cases.) Let $b\in D$ be the image of $1\in B$. If $e$ is the unit vector that belongs to $a\in H$, then $\alpha(e)=1$, $\beta(e)=a$ and $\gamma(e)=f(a)$. So $|b-a|\leq f(a)$. By the definition of the glued semivalue and because $f(a)\leq r$, the inequality $|b-a|\geq f(a)$ means that

$$
f(a)\leq|1-\alpha(e)|+\gamma(e)+|a-\lambda(e)|\qquad\text{for all }e\in\mathbb{Z}^H.
$$

If $m$ does not divide $1-\sigma(e)$, then $|1-\alpha(e)|=M\geq f(a)$. If $1-\sigma(e)$ is a multiple of $m$ and different from $0$, then $|\sigma(e)|\geq m-1=l$ and $\gamma(e)\geq M$. If $\sigma(e)=1$, then the inequality is (2).
:::

:::{prf:example} Exponent three
:label: ex-nug-exponent-three

Let $H=(\mathbb{Z}/3\mathbb{Z})^2$ with generators $x$ and $y$. There is a value on $H$ with

$$
|x|=|y|=|x-y|=2,\qquad|x+y|=4
$$

and $|-z|=|z|$ for all $z\in H$. The triangle inequality holds because the values of any two non-zero elements have a sum of at least $4$. The function $f=1$ on the set $\{0,x,y\}$ is a Katětov function. If a group of exponent $3$ contained $H$ and an element $b$ with $|b|=|b-x|=|b-y|=1$, then $b+(b-x)+(b-y)=-(x+y)$ would have value at most $3$. As $H$ embeds isometrically into $\mathbb{G}_\infty(3)$, the metric space underlying $\mathbb{G}_\infty(3)$ does not have the one-point extension property.
:::

:::{prf:theorem} Niemiec, Theorem 5.1 of {cite}`NiemiecValuedGroups2013`
:label: thm-nug-urysohn

For $r\in\{1,\infty\}$ and $N\in\{0,2\}$ the metric space underlying $\mathbb{G}_r(N)$ is a Urysohn space of diameter $r$. In particular there are Urysohn spaces of diameter $1$ and of infinite diameter, and each of them carries an Abelian group structure for which its metric is invariant.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.niemiecGroup_urysohnSpecification`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/UrysohnGroups.lean#L42-L54); Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exists_urysohnSpaces`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/UrysohnGroups.lean#L58-L62); Formalised in part in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.niemiecUrysohnIsometry_holds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers/KatetovExtension.lean#L391-L405).
:::

:::{prf:proof}

Let $X=\mathbb{G}_r(N)$. This is a complete separable space of diameter at most $r$. By {prf:ref}`thm-nug-metric-homogeneity` it suffices to verify the one-point extension property. Let $f$ be a Katětov function on a finite set $A\subseteq X$ with $f\leq r$. If $f(a)=0$ for some $a\in A$, then $x=a$ has the distances $f(b)=d(a,b)$. So we may assume that $A\neq\emptyset$ and that $f$ is positive.

*Step 1. For every $\varepsilon>0$ there is $x\in X$ with $|d(x,a)-f(a)|\leq\varepsilon$ for all $a\in A$.* The function

$$
F(x)=\min\bigl\{r,\min_{a\in A}(f(a)+d(x,a))\bigr\}
$$

is a positive Katětov function on $X$ that extends $f$. Choose for every $a\in A$ an element $c_a$ of finite order with $d(a,c_a)\leq\varepsilon/2$, and let $P$ be the finite subgroup generated by these elements. By {prf:ref}`lem-nug-one-point-group` there are a finite group $D\in\mathfrak{G}_r(N)$ that contains $P$ and an element $b\in D$ with $|b-y|=F(y)$ for all $y\in P$. By the finite extension property there is an isometric homomorphism $\psi\colon D\to X$ with $\psi(y)=y$ for $y\in P$. The element $x=\psi(b)$ satisfies $d(x,c_a)=F(c_a)$, and both sides change by at most $\varepsilon/2$ if $c_a$ is replaced by $a$.

*Step 2. Exact distances.* Let $c$ be the minimum of $1$ and the values of $f$, and let $\varepsilon_n=2^{-n-1}c$. Let $x_n\in X$ be a point with $|d(x_n,a)-f(a)|\leq\varepsilon_n$ for all $a\in A$. Then $x_n\notin A$, because $f(a)\geq c>\varepsilon_n$. Extend $f$ to the set $A\cup\{x_n\}$ by $f(x_n)=\varepsilon_n$. The extension is a Katětov function, because $\varepsilon_n\leq f(a)$. By Step 1 there is $x_{n+1}\in X$ with $|d(x_{n+1},a)-f(a)|\leq\varepsilon_{n+1}$ for $a\in A$ and $d(x_{n+1},x_n)\leq\varepsilon_n+\varepsilon_{n+1}$. The sequence $(x_n)$ converges, and its limit $x$ satisfies $d(x,a)=f(a)$ for all $a\in A$.
:::

% formalisation-note
Every theorem, proposition and lemma of this entry is formalised in Lean in the [PaperFormalizer toolkit](https://github.com/eulogica/PaperFormalizerToolkit/tree/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/NiemiecUniversalGroups260925151v1/Helpers) (commit `9b008cc`, Lean 4.33.0 with Mathlib). The proofs are in the files `Glue`, `AmalgamationProof`, `TorsionEnlargement`, `RoundValues`, `FiniteExtensionProperty`, `BackAndForth`, `NiemiecCharacterization`, `CompactExtension`, `ExtensionTheorem`, `KatetovExtension`, `MetricBackAndForth` and `UrysohnGroups` of `Papers/NiemiecUniversalGroups260925151v1/Helpers`. The code contains no `sorry`, and the results depend on no axioms other than `propext`, `Classical.choice` and `Quot.sound`. In the formalisation a homomorphism on a subgroup $K$ of $H$ is often replaced by a pair of homomorphisms with equal values from a third group into $H$ and into $X$, and isometric isomorphisms between subgroups are described by their graphs. The formal proof of the existence in {prf:ref}`thm-nug-characterisation` does not use a sequence of finite groups. It takes the completion of the countable group $\Gamma_N$ for a generic value, as in {prf:ref}`thm-uvg-generic-completion`, and the results of [](#sec-nug-extension) are applied to this group. {prf:ref}`ex-nug-exponent-three` is not formalised. Until December 2026 the formalisation of the paper on Niemiec's groups assumed {prf:ref}`lem-nug-amalgamation` and {prf:ref}`thm-nug-characterisation`, {prf:ref}`thm-nug-criterion`, {prf:ref}`thm-nug-extension` and {prf:ref}`thm-nug-urysohn` (for $N=0$).
