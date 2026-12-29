---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-uvg-universal-valued-abelian-groups)=
# Universal valued Abelian groups

Niemiec's universal valued Abelian groups are complete separable Abelian groups with an invariant metric that play the role of the Urysohn space among such groups: each contains a copy of every finite group of its class, and every isometry between finite subgroups extends to an automorphism.
There is one such group $\mathbb{G}_r(N)$ for each bound $r\in\{1,\infty\}$ on
the values and each $N\in\{0,2,3,\ldots\}$: for $N=0$ the class is that of the
separable valued Abelian groups of class $\mathcal{O}_0$, and for $N\geq 2$ that of
the separable valued Abelian groups of exponent dividing $N$
(Theorem 1.1 of {cite}`NiemiecValuedGroups2013`).

For example, the metric space underlying $\mathbb{G}_1(0)$ is the Urysohn sphere,
the Urysohn space of diameter $1$ (Theorem 5.1 of {cite}`NiemiecValuedGroups2013`), and
$\mathbb{G}_\infty(0)$ is the completion of the countable group
$\bigoplus_{n\in\mathbb{N}}\mathbb{Q}/\mathbb{Z}$ with respect to a generic invariant
metric, a result of Doucha {cite}`Doucha2019` that
{prf:ref}`thm-uvg-generic-completion` extends to all $r$ and $N$.

Niemiec constructed the groups $\mathbb{G}_r(N)$ as the counterparts, among valued
Abelian groups, of the Urysohn space among metric spaces
{cite}`NiemiecValuedGroups2013`. Cameron and Vershik had shown that the Urysohn space
carries a monothetic group structure for which its metric is invariant
{cite}`CameronVershik2006`, and Niemiec asked whether $\mathbb{G}_1(0)$ and
$\mathbb{G}_\infty(0)$ are monothetic (Question 1 of {cite}`NiemiecValuedGroups2013`), a
question already in the 2011 preprint version of his paper. Codenotti and Lupini
{cite}`CodenottiLupiniNiemiec2026` proved that every $\mathbb{G}_r(N)$ is the completion of
the countable group $\Gamma_N$ with respect to a generic invariant value, that it is
extremely amenable, a Lévy group and strongly exotic, and that $\mathbb{G}_r(0)$ is
generically monothetic. This answers Niemiec's question positively and gives the
Urysohn sphere a monothetic group structure with invariant metric that is Lévy and
strongly exotic. Extremely amenable groups are the subject of
[Extreme amenability](https://modernmath.com/dynamical-systems/extreme-amenability/);
Lévy groups and concentration of measure appear in
[The Gromov–Milman theorem](https://modernmath.com/dynamical-systems/gromov-milman/),
and more extremely amenable groups in
[A catalogue of extremely amenable groups](https://modernmath.com/dynamical-systems/ea-catalogue/);
monothetic extremely amenable groups appear in
[The semigroup structure of the greatest ambit](https://modernmath.com/dynamical-systems/semigroup/).
The Urysohn space is defined in
[Classification of Polish metric spaces](https://modernmath.com/mathematical-logic/polish-metric-spaces/),
and its isometry group is the subject of
[Universal Polish groups](https://modernmath.com/topological-groups/universal-groups/).

This entry contains:

- [](#sec-uvg-valued-groups): values, completions, the class
  $\mathcal{O}_0$ and the classes $\mathfrak{G}_r(N)$ of separable valued Abelian
  groups.

- [](#sec-uvg-niemiec): Niemiec's characterisation of $\mathbb{G}_r(N)$,
  his extension theorem, his approximate criterion for a completion to be
  $\mathbb{G}_r(N)$, and the amalgamation lemma.

- [](#sec-uvg-dynamics): amenable, extremely amenable and whirly amenable
  groups; whirly amenable groups are extremely amenable, and an Abelian group with a
  dense set of elements of finite order is amenable.

- [](#sec-uvg-generic-values): the Polish space of values on a countable
  Abelian group, the criterion of Melleray and Tsankov for extreme amenability of the
  generic completion, and its version for bounded values.

- [](#sec-uvg-generic-completion): the groups $\Gamma_N$; the completion of
  $\Gamma_N$ for the generic value is $\mathbb{G}_r(N)$
  ({prf:ref}`thm-uvg-generic-completion`), hence $\mathbb{G}_r(N)$ is extremely
  amenable ({prf:ref}`thm-uvg-extremely-amenable`).

- [](#sec-uvg-levy): concentration of measure; $\mathbb{G}_r(N)$ is a
  Lévy group ({prf:ref}`thm-uvg-levy`).

- [](#sec-uvg-strongly-exotic): exotic and strongly exotic groups, the
  groups $L^0(\varphi,\mathbb{Z}/N\mathbb{Z})$ of a pathological submeasure;
  $\mathbb{G}_r(N)$ is strongly exotic ({prf:ref}`thm-uvg-strongly-exotic`).

- [](#sec-uvg-monothetic): exact halves and dyadic roots in
  $\mathbb{G}_r(0)$; $\mathbb{G}_r(0)$ is generically monothetic
  ({prf:ref}`thm-uvg-generically-monothetic`); the Urysohn space and the Urysohn
  sphere carry a monothetic, Lévy, strongly exotic group structure with invariant
  metric ({prf:ref}`cor-uvg-urysohn`).

The results of this entry are formalised in Lean in the PaperFormalizer toolkit, and
each statement links to its declaration. The published results on which it rests are
proved in four other sections: Niemiec's theorems in [](#sec-nug-construction),
the theorems on concentration of measure and whirly amenability in
[](#sec-cwa-concentration), the theorems on submeasures and exotic groups in
[](#sec-pse-exotic), and the theorem of Melleray and Tsankov in
[](#sec-eac-completions).

(sec-uvg-valued-groups)=
## Valued Abelian groups

Groups are Abelian and written additively. A value is to a group what a norm is to a
vector space; it defines an invariant metric, and the classes $\mathfrak{G}_r(N)$
collect the separable valued groups that Niemiec's groups are universal for.

:::{prf:definition} Value
:label: def-uvg-value

A *value* on an Abelian group $G$ is a function $p\colon G\to[0,\infty)$ such
that, for all $x,y\in G$,

$$
p(x)=0 \iff x=0,\qquad p(-x)=p(x),\qquad p(x+y)\le p(x)+p(y).
$$

A *semivalue* satisfies the last two conditions and $p(0)=0$. A value $p$
induces the metric $d_p(x,y)=p(x-y)$ on $G$, which is invariant under translations.
A *valued Abelian group* is a pair $(G,p)$, regarded as a metric space and a
topological group with the metric $d_p$; it is *separable* or *complete* if
this metric space is. A homomorphism $u\colon(G,p)\to(F,q)$ of valued Abelian groups is
*isometric* if $q(u(x))=p(x)$ for every $x\in G$.

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.Value`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Valued.lean#L36-L36); Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.Semivalue`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Valued.lean#L43-L43); Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.valueMetric`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Valued.lean#L68-L68).
:::

:::{prf:definition} Completion
:label: def-uvg-completion

The *completion* $\widehat{(G,p)}$ of a valued Abelian group $(G,p)$ is the
completion of the metric space $(G,d_p)$. The group operations and $p$ extend
continuously to it, and make it a complete valued Abelian group containing $(G,p)$ as
a dense subgroup.

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.valuedCompletion`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Valued.lean#L84-L84).
:::

:::{prf:definition} Class $\mathcal{O}_0$
:label: def-uvg-class-o-zero

A valued Abelian group $(G,p)$ is of *class* $\mathcal{O}_0$ if

$$
\lim_{n\to\infty}\frac{p(nx)}{n}=0\qquad\text{for every } x\in G.
$$

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.ClassOZero`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Valued.lean#L88-L90).
:::

:::{prf:definition} The classes $\mathfrak{G}_r(N)$
:label: def-uvg-classes

Let $\mathfrak{G}_\infty(0)$ be the class of separable valued Abelian groups of class
$\mathcal{O}_0$, and $\mathfrak{G}_1(0)$ the subclass of those $(G,p)$ with $p\le 1$.
For $N\geq 2$, let $\mathfrak{G}_\infty(N)$ be the subclass of $\mathfrak{G}_\infty(0)$
of the groups of exponent dividing $N$, that is, with $Nx=0$ for every $x$, and let
$\mathfrak{G}_1(N)=\mathfrak{G}_\infty(N)\cap\mathfrak{G}_1(0)$. Throughout the entry,
$r$ ranges over $\{1,\infty\}$ and $N$ over $\{0,2,3,\ldots\}$.

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.ValuedGroupClassZero`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Valued.lean#L103-L106); Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.ValuedGroupClassPositive`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Algebra.lean#L39-L42); Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.SeparableValuedAbelian`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Valued.lean#L95-L96); Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.InValuedClass`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Algebra.lean#L49-L51).
:::

:::{prf:lemma} Torsion groups are of class $\mathcal{O}_0$
:label: lem-uvg-torsion-class-o-zero

A valued Abelian group in which every element has finite order is of class
$\mathcal{O}_0$. In particular, a finite valued Abelian group $(H,q)$ belongs to
$\mathfrak{G}_r(N)$ if and only if $q\le 1$ when $r=1$ and $NH=0$ when $N\geq 2$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.torsion_classOZero`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/CodeExtension.lean#L100-L113); Formalised in part in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.finiteValue_inClassZero`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/HalfExtension.lean#L286-L291); Formalised in part in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.finiteExponent_classOZero`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/T10.lean#L91-L103).
:::

:::{prf:proof}

Let $(G,p)$ be the group and $x\in G$, with $mx=0$ for some $m\geq 1$. Every multiple
$nx$ equals $ix$ for some $0\le i<m$, so $p(nx)\le B$, where
$B=\max\{p(ix)\mid 0\le i<m\}$, and $p(nx)/n\le B/n$ tends to $0$. A finite valued group
is separable and has all its elements of finite order, which gives the second
assertion.
:::

:::{prf:definition} Almost isometric homomorphisms
:label: def-uvg-almost-isometry

For $0<\varepsilon<1$, a homomorphism $u\colon(G,p)\to(F,q)$ of valued Abelian groups is
$\varepsilon$-*almost isometric* if

$$
(1-\varepsilon)p(x)\le q(u(x))\le(1+\varepsilon)p(x)\qquad\text{for every } x\in G.
$$

Such a homomorphism is injective; an $\varepsilon$-*almost isometric embedding*
is an $\varepsilon$-almost isometric homomorphism.

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.AlmostIsometry`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Valued.lean#L114-L119).
:::

:::{prf:definition} Admissible sets
:label: def-uvg-admissible

A set $Q\subseteq[0,\infty)$ is *admissible* if it is countable, contains $0$, is
dense in $[0,\infty)$ and satisfies $Q+Q\subseteq Q$. For an admissible set $Q$, a
valued Abelian group $(G,p)$ is $Q$-*valued* if $p(G)\subseteq Q$.

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.AdmissibleValues`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Valued.lean#L125-L129); Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.QValued`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Valued.lean#L135-L137).
:::

(sec-uvg-niemiec)=
## Niemiec's universal groups

Niemiec characterised $\mathbb{G}_r(N)$ by universality and homogeneity for finite
groups, as Urysohn's space is characterised among metric spaces. The extension theorem
and the approximate criterion below are the two tools the later proofs draw from his
work, together with the amalgamation lemma behind his Fraïssé-type construction.

:::{prf:theorem} Niemiec's characterisation, Theorem 1.1 of {cite}`NiemiecValuedGroups2013`
:label: thm-uvg-niemiec-characterisation

Let $r\in\{1,\infty\}$ and $N\in\{0,2,3,\ldots\}$. There is a unique, up to isometric
group isomorphism, valued Abelian group $\mathbb{G}_r(N)$ with the following four
properties.

- (1) $\mathbb{G}_r(N)$ is complete and belongs to $\mathfrak{G}_r(N)$.

- (2) Every finite valued group in $\mathfrak{G}_r(N)$ admits an isometric group
  embedding into $\mathbb{G}_r(N)$.

- (3) Every isometric group homomorphism between two finite subgroups of
  $\mathbb{G}_r(N)$ extends to an isometric group homomorphism of $\mathbb{G}_r(N)$ onto
  itself.

- (4) If $N=0$, the elements of finite order form a dense subgroup of
  $\mathbb{G}_r(N)$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exists_niemiecFamily`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/NiemiecCharacterization.lean#L284-L299); Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.UniversalGroupSpecification.isometricAddEquiv`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/NiemiecCharacterization.lean#L198-L207); Related declaration in the PaperFormalizer toolkit: [`Papers.NiemiecUniversalGroups260925151v1.UniversalGroupSpecification`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Basic.lean#L109-L119); Related declaration in the PaperFormalizer toolkit: [`Papers.NiemiecUniversalGroups260925151v1.niemiecCharacterization`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/T1.lean#L35-L43).
:::

:::{prf:proof}

This is {prf:ref}`thm-nug-characterisation`. There the group is described by an extension property. By {prf:ref}`prop-nug-descriptions` this description is equivalent to the properties (1)–(4).
:::

:::{prf:remark} Niemiec's formulation
:label: rem-uvg-niemiec-formulation

This is the form of Niemiec's theorem used in
(Theorem 2.1 of {cite}`CodenottiLupiniNiemiec2026`). In the version of Niemiec's paper on
arXiv, Theorem 1.1 has, in place of conditions (2) and (3), an approximate extension
property: an isometric homomorphism from a subgroup $K$ of a finite group $H$ of the
class into $\mathbb{G}_r(N)$ extends, up to $\varepsilon$, to an $\varepsilon$-almost
isometric homomorphism on $H$, for every $\varepsilon\in(0,1)$. Theorem 1.2 there gives
conditions (2) and (3) (Theorems 1.1 and 1.2 of {cite}`NiemiecValuedGroups2013`); conversely,
conditions (2) and (3) give the approximate property with $\varepsilon=0$, by embedding
$H$ with (2) and correcting the embedding on $K$ with (3).
:::

:::{prf:definition} Niemiec's groups
:label: def-uvg-niemiec-group

For $r\in\{1,\infty\}$ and $N\in\{0,2,3,\ldots\}$, *Niemiec's universal valued
Abelian group* $\mathbb{G}_r(N)$ is the valued group of
{prf:ref}`thm-uvg-niemiec-characterisation`, determined up to isometric group
isomorphism. Its value is denoted by $p$, and $\mathbb{G}_r(N)$ is regarded as a
topological group with the metric $d_p$.

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.rootGroup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/T1.lean#L51-L52).
:::

:::{prf:remark} Distinct groups
:label: rem-uvg-non-isomorphic

Niemiec proved that the groups $\mathbb{G}_r(N)$ are pairwise non-isomorphic as
topological groups for different pairs $(r,N)$
(Theorem 5.8 of {cite}`NiemiecValuedGroups2013`); in particular $\mathbb{G}_1(N)$ and
$\mathbb{G}_\infty(N)$ differ as topological groups, not only as valued groups (see
(Remark 2.2 of {cite}`CodenottiLupiniNiemiec2026`)).
:::

:::{prf:theorem} Niemiec's extension theorem, Theorem 1.2(a) of {cite}`NiemiecValuedGroups2013`
:label: thm-uvg-extension-property

Let $(H,q)\in\mathfrak{G}_r(N)$, let $K$ be a closed subgroup of $H$, and let
$\varphi\colon K\to\mathbb{G}_r(N)$ be a continuous group homomorphism whose range has
compact closure in $\mathbb{G}_r(N)$. There is a continuous group homomorphism
$\Phi\colon H\to\mathbb{G}_r(N)$ extending $\varphi$ with
$\ker(\Phi)=\ker(\varphi)$. If $\varphi$ is a topological (respectively, isometric)
embedding, then $\Phi$ can be chosen to be a topological (respectively, isometric)
embedding.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.niemiecExtensionProperty_holds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/ExtensionTheorem.lean#L383-L393); Related declaration in the PaperFormalizer toolkit: [`Papers.NiemiecUniversalGroups260925151v1.niemiecExtensionProperty`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/T2.lean#L33-L39).
:::

:::{prf:proof}

This is {prf:ref}`thm-nug-extension`.
:::

:::{prf:proposition} Niemiec's criterion, Proposition 3.10(C) of {cite}`NiemiecValuedGroups2013`
:label: prop-uvg-approximate-criterion

Let $Q$ be an admissible set and let $(G,p)$ be a countable $Q$-valued Abelian group in
$\mathfrak{G}_r(N)$ with the following two properties.

- (1) Whenever $(H,q)\in\mathfrak{G}_r(N)$ is a finite $Q$-valued group, $K$ is a
  subgroup of $H$ and $\varphi\colon K\to G$ is an isometric group embedding, then for
  every $0<\varepsilon<1$ there is an $\varepsilon$-almost isometric group embedding
  $\psi\colon(H,q)\to(G,p)$ with
  
$$
\max_{k\in K}p(\psi(k)-\varphi(k))\le\varepsilon.
$$

- (2) The set of elements of finite order is dense in $G$.

Then $\widehat{(G,p)}$ is isometrically group-isomorphic to $\mathbb{G}_r(N)$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.niemiecApproximateCharacterization_holds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/NiemiecCharacterization.lean#L303-L312); Related declaration in the PaperFormalizer toolkit: [`Papers.NiemiecUniversalGroups260925151v1.niemiecApproximateCharacterization`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/T3.lean#L33-L39).
:::

:::{prf:proof}

This is {prf:ref}`thm-nug-criterion`.
:::

:::{prf:lemma} Amalgamation, Lemma 2.19 of {cite}`NiemiecValuedGroups2013`
:label: lem-uvg-amalgamation

Let $(G_i,p_i)\in\mathfrak{G}_r(N)$ for $i\in\{0,1,2\}$ and let
$\varphi_j\colon G_0\to G_j$ be isometric embeddings for $j\in\{1,2\}$. There are a
valued group $(G,p)\in\mathfrak{G}_r(N)$ and isometric embeddings
$\psi_j\colon G_j\to G$ for $j\in\{1,2\}$ with
$\psi_1\circ\varphi_1=\psi_2\circ\varphi_2$. If moreover $Q\subseteq[0,\infty)$ contains
$0$, is dense in $[0,\infty)$ and satisfies $Q+Q\subseteq Q$ (it need not be
countable), and $G_1$ and $G_2$ are finite and $Q$-valued, then $G$ can be taken finite
and $Q$-valued. In particular, taking $Q=[0,\infty)$, if $G_1$ and $G_2$ are finite,
then $G$ can be taken finite.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.valuedAmalgamation_holds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/AmalgamationProof.lean#L91-L165); Related declaration in the PaperFormalizer toolkit: [`Papers.NiemiecUniversalGroups260925151v1.valuedAmalgamation`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Amalgamation.lean#L29-L53).
:::

:::{prf:proof}

This is {prf:ref}`lem-nug-amalgamation`.
:::

(sec-uvg-dynamics)=
## Amenability and extreme amenability

Extreme amenability is the main dynamical property of this entry. Two stronger
properties, being Lévy and being strongly exotic, imply it through whirly
amenability, which combines amenability with a condition on invariant measures.

:::{prf:definition} Amenable and extremely amenable groups
:label: def-uvg-extremely-amenable

A topological group $G$ is *amenable* if every continuous action of $G$ on a
nonempty compact Hausdorff space $X$ admits a $G$-invariant regular Borel probability
measure on $X$, and *extremely amenable* if every such action has a fixed point,
a point $x\in X$ with $gx=x$ for every $g\in G$.

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.Amenable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Dynamics.lean#L38-L41); Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.ExtremelyAmenable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Dynamics.lean#L45-L47).
:::

:::{prf:definition} Whirly amenable groups, Definition 2.2 of {cite}`PestovSchneider2017`
:label: def-uvg-whirly-amenable

A topological group $G$ is *whirly amenable* if it is amenable and, whenever $G$
acts continuously on a compact Hausdorff space $X$, every $G$-invariant regular Borel
probability measure on $X$ is supported on the set of fixed points of the action, that
is, gives it measure $1$.

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.WhirlyAmenable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Dynamics.lean#L55-L63).
:::

:::{prf:lemma} Section 4 of {cite}`CodenottiLupiniNiemiec2026`
:label: lem-uvg-whirly-extremely-amenable

Every whirly amenable topological group is extremely amenable.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.WhirlyAmenable.extremelyAmenable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/WhirlyAmenability.lean#L62-L74).
:::

:::{prf:proof}

Let $G$ act continuously on a nonempty compact Hausdorff space $X$. As $G$ is amenable,
there is a $G$-invariant regular Borel probability measure $\mu$ on $X$, and as $G$ is
whirly amenable, $\mu$ gives measure $1$ to the set of fixed points. This set is
therefore nonempty.
:::

:::{prf:lemma} Averaging over finite subgroups
:label: lem-uvg-dense-torsion-amenable

Let $G$ be a first-countable Abelian topological group in which the elements of finite
order are dense. Then $G$ is amenable.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.amenable_of_denseFiniteOrder`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/TorsionAmenability.lean#L129-L154).
:::

:::{prf:proof}

Let $G$ act continuously on a nonempty compact Hausdorff space $X$, and let $P(X)$ be
the set of regular Borel probability measures on $X$. By the Riesz–Markov–Kakutani
theorem, $P(X)$ is the set of states of $C(X)$, compact in the weak* topology. For
$g\in G$ and $f\in C(X)$ the set

$$
S(g,f)=\Bigl\{\mu\in P(X)\Bigm| \int f(gx)\,d\mu(x)=\int f\,d\mu\Bigr\}
$$

is closed. If $g_1,\ldots,g_k$ have finite order, they generate a finite subgroup $K$,
since $G$ is Abelian, and for $x_0\in X$ the average
$|K|^{-1}\sum_{h\in K}\delta_{hx_0}$ of Dirac measures is $K$-invariant, so it lies in
$S(g_i,f)$ for every $i$ and every $f$. The closed sets $S(g,f)$ with $g$ of finite
order therefore have the finite intersection property, and by compactness some
$\mu\in P(X)$ lies in all of them. Now let $g\in G$. By density and first
countability there are elements $g_n$ of finite order converging to $g$, and for
$f\in C(X)$ dominated convergence gives
$\int f(gx)\,d\mu=\lim_n\int f(g_nx)\,d\mu=\int f\,d\mu$. By the uniqueness in the
Riesz representation, $\mu$ is $g$-invariant.
:::

(sec-uvg-generic-values)=
## Generic values and the criterion of Melleray and Tsankov

The values on a countable group form a Polish space, so it makes sense to speak of the
generic value. Melleray and Tsankov found when the completion for the generic value is
extremely amenable; their condition involves the cyclic summands of a group of bounded
exponent.

:::{prf:definition} Spaces of values
:label: def-uvg-space-of-values

Let $G$ be a countable Abelian group. Let $\mathfrak{M}_\infty(G)$ be the set of all
values on $G$ and $\mathfrak{M}_1(G)$ the set of values bounded by $1$, with the
topology of pointwise convergence, induced by the product topology of $[0,\infty)^G$.
The *generic value* in $\mathfrak{M}_r(G)$ has a property if the set of values in
$\mathfrak{M}_r(G)$ with this property is comeager in $\mathfrak{M}_r(G)$.

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.invariantValues`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/ValueSpaces.lean#L31-L33); Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.invariantValueTopology`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/ValueSpaces.lean#L41-L42).
:::

:::{prf:lemma} Section 2 of {cite}`CodenottiLupiniNiemiec2026`
:label: lem-uvg-space-of-values-polish

For every countable Abelian group $G$, the spaces $\mathfrak{M}_\infty(G)$ and
$\mathfrak{M}_1(G)$ are nonempty Polish spaces.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.invariantValues_polish`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/ValueSpaces.lean#L52-L124); Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.invariantValues_nonempty`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/ValueSpaces.lean#L129-L136).
:::

:::{prf:proof}

The space $[0,\infty)^G$ is Polish, as $G$ is countable. The semivalues form a closed
subset of it, defined by the closed conditions $p(0)=0$, $p(-x)=p(x)$ and
$p(x+y)\le p(x)+p(y)$. In this closed set, $\mathfrak{M}_\infty(G)$ is the intersection
of the countably many open sets $\{p\mid p(g)>0\}$ with $g\neq 0$, so it is a
$G_\delta$ subset of a Polish space, hence Polish; and $\mathfrak{M}_1(G)$ is closed in
it. Both contain the value equal to $1$ off $0$.
:::

:::{prf:definition} Bounded exponent
:label: def-uvg-bounded-exponent

An Abelian group $G$ has *bounded exponent* if $nG=0$ for some integer
$n\geq 1$, and is *unbounded* otherwise.

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.BoundedExponent`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Algebra.lean#L56-L57).
:::

:::{prf:definition} Prüfer multiplicities
:label: def-uvg-prufer-multiplicity

Let $G$ be an Abelian group, $p$ a prime and $n\geq 1$, and let
$G[p]=\{x\in G\mid px=0\}$. The quotient

$$
\bigl(G[p]\cap p^{n-1}G\bigr)/\bigl(G[p]\cap p^{n}G\bigr)
$$

is a vector space over $\mathbb{Z}/p\mathbb{Z}$; its dimension, a cardinal in
$\{0,1,2,\ldots\}\cup\{\infty\}$, is denoted by $m_G(p^n)$. If $G$ has bounded
exponent, then $G$ is a direct sum of cyclic groups, its *Prüfer
decomposition*, by a theorem of Prüfer recalled in
(Section 2 of {cite}`CodenottiLupiniNiemiec2026`), and $m_G(p^n)$ is the number of summands
isomorphic to $\mathbb{Z}/p^n\mathbb{Z}$.

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.pruferMultiplicity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Algebra.lean#L85-L89).
:::

:::{prf:definition} The exponent condition
:label: def-uvg-exponent-condition

An Abelian group $G$ of bounded exponent satisfies the *exponent condition* of
Melleray and Tsankov {cite}`MellerayTsankov2013` if, for every prime $p$ and every
$n\geq 1$,

$$
m_G(p^n)>0\implies m_G(p^k)=\infty\ \text{for some}\ k\geq n.
$$

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exponentCondition`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Algebra.lean#L95-L98).
:::

:::{prf:theorem} Melleray–Tsankov criterion, Theorem 6.4 of {cite}`MellerayTsankov2013`
:label: thm-uvg-melleray-tsankov

Let $G$ be a countable Abelian group that is either unbounded, or of bounded exponent
and satisfies the exponent condition. Then the set of values $\lambda$ on $G$ for which
the completion $\widehat{(G,\lambda)}$ is extremely amenable is a dense $G_\delta$
subset of $\mathfrak{M}_\infty(G)$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.genericExtremeAmenabilityCriterion_holds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/GenericAmenability.lean#L491-L498); Related declaration in the PaperFormalizer toolkit: [`Papers.NiemiecUniversalGroups260925151v1.genericExtremeAmenabilityCriterion`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/T4.lean#L31-L35).
:::

:::{prf:proof}

This is {prf:ref}`thm-eac-melleray-tsankov`.
:::

:::{prf:remark} Completions
:label: rem-uvg-completion-formulation

Melleray and Tsankov state their Theorem 6.4 for the extreme amenability of
$(G,d_\lambda)$ itself. The two formulations agree, because a topological group is
extremely amenable if and only if its completion is (see
(Section 3 of {cite}`MellerayTsankov2013`)), as observed in
(Section 2 of {cite}`CodenottiLupiniNiemiec2026`).
:::

:::{prf:theorem} Theorem 3.4 of {cite}`CodenottiLupiniNiemiec2026`
:label: thm-uvg-bounded-criterion

Let $G$ be a countable Abelian group that is either unbounded, or of bounded exponent
and satisfies the exponent condition. Then the set

$$
\mathfrak{E}=\bigl\{\lambda\in\mathfrak{M}_1(G)\bigm|\widehat{(G,\lambda)}\ \text{is extremely amenable}\bigr\}
$$

is a dense $G_\delta$ subset of $\mathfrak{M}_1(G)$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.genericBoundedCompletionExtremelyAmenable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/T6.lean#L28-L48).
:::

:::{prf:proof}

Let $\mathfrak{E}_\infty\subseteq\mathfrak{M}_\infty(G)$ be the dense $G_\delta$ set of
{prf:ref}`thm-uvg-melleray-tsankov`. Then $\mathfrak{E}=\mathfrak{E}_\infty\cap\mathfrak{M}_1(G)$
is a $G_\delta$ subset of the subspace $\mathfrak{M}_1(G)$. For density, let
$\lambda_0\in\mathfrak{M}_1(G)$, let $F\subseteq G$ be finite and $\varepsilon>0$. There
is $\mu\in\mathfrak{E}_\infty$ with $|\mu(f)-\lambda_0(f)|<\varepsilon$ for $f\in F$. The
truncation $\mu'=\min\{1,\mu\}$ is a value bounded by $1$, and
$|\mu'(f)-\lambda_0(f)|\le|\mu(f)-\lambda_0(f)|$ for $f\in F$, because
$\lambda_0\le 1$. The values $\mu$ and $\mu'$ define the same uniformity on $G$, so
their completions are isomorphic topological groups, and $\widehat{(G,\mu')}$ is
extremely amenable. Hence $\mu'\in\mathfrak{E}$, and $\mathfrak{E}$ is dense.
:::

(sec-uvg-generic-completion)=
## The generic completion of $\Gamma_N$

The countable groups $\Gamma_N$ carry every finite group of exponent dividing $N$ and
extend embeddings between them. Combined with Niemiec's criterion, this makes the
completion of $\Gamma_N$ for the generic value isometric to $\mathbb{G}_r(N)$, and the
criterion of Melleray and Tsankov then makes $\mathbb{G}_r(N)$ extremely amenable.

:::{prf:definition} The classes $\mathfrak{F}_N$
:label: def-uvg-finite-classes

Let $\mathfrak{F}_0$ be the class of finite Abelian groups and, for $N\geq 2$, let
$\mathfrak{F}_N$ be the class of finite Abelian groups of exponent dividing $N$.

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.FiniteAbelianClass`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Algebra.lean#L105-L107).
:::

:::{prf:definition} The groups $\Gamma_N$
:label: def-uvg-gamma

Let

$$
\Gamma_0=\bigoplus_{n\in\mathbb{N}}\mathbb{Q}/\mathbb{Z}
\qquad\text{and}\qquad
\Gamma_N=\bigoplus_{n\in\mathbb{N}}\mathbb{Z}/N\mathbb{Z}\quad\text{for } N\geq 2,
$$

the groups of finitely supported sequences with coordinatewise addition.

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.gammaDirectSum`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Algebra.lean#L117-L119); Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.gammaFraisse`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Algebra.lean#L136-L136).
:::

:::{prf:lemma} Section 3 of {cite}`CodenottiLupiniNiemiec2026`
:label: lem-uvg-gamma-properties

Let $N\in\{0,2,3,\ldots\}$. The group $\Gamma_N$ is countable and locally finite: every
finitely generated subgroup of $\Gamma_N$ is finite. In particular every element of
$\Gamma_N$ has finite order, and $N\Gamma_N=0$ if $N\geq 2$. Moreover $\Gamma_N$ has
the extension property for $\mathfrak{F}_N$: if $B\in\mathfrak{F}_N$, $A$ is a subgroup
of $B$ and $f\colon A\to\Gamma_N$ is an injective homomorphism, then there is an
injective homomorphism $g\colon B\to\Gamma_N$ extending $f$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.gamma_relativeExtension`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Algebra.lean#L200-L215); Formalised in part in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.gamma_countable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Algebra.lean#L141-L147); Formalised in part in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.gamma_locallyFinite`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Algebra.lean#L186-L192); Formalised in part in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.gamma_isAddTorsion`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Algebra.lean#L167-L180); Formalised in part in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.gamma_annihilates`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/CodeAmalgamation.lean#L109-L119).
:::

:::{prf:proof}

$\Gamma_N$ is countable, every element has finite order because it has finitely many
non-zero coordinates, each of finite order, and $N\Gamma_N=0$ for $N\geq 2$. A finitely
generated Abelian group whose generators have finite order is finite.

For the extension property, identify $\mathbb{Z}/N\mathbb{Z}$ with the subgroup
$\frac{1}{N}\mathbb{Z}/\mathbb{Z}$ of $\mathbb{Q}/\mathbb{Z}$ when $N\geq 2$. Since
$NB=0$ in that case, every homomorphism from $B$ to $\mathbb{Q}/\mathbb{Z}$ takes values
in the coordinate group of $\Gamma_N$. Let $S$ be the finite set of coordinates in which
some element of $f(A)$ is non-zero. For $n\in S$, the homomorphism
$a\mapsto f(a)_n$ from $A$ to $\mathbb{Q}/\mathbb{Z}$ extends to $B$, because
$\mathbb{Q}/\mathbb{Z}$ is divisible; with zero in the other coordinates, these
extensions define a homomorphism $g_0\colon B\to\Gamma_N$ extending $f$ and vanishing
outside $S$. The characters of the finite group $B/A$ separate its points, so there
are homomorphisms $\chi_1,\ldots,\chi_k\colon B\to\mathbb{Q}/\mathbb{Z}$, vanishing on
$A$, such that $b\in A$ whenever $\chi_i(b)=0$ for every $i$. Choose distinct
coordinates $n_1,\ldots,n_k$ outside $S$ and let $g(b)$ be $g_0(b)$ with $\chi_i(b)$
added in coordinate $n_i$. Then $g$ extends $f$. If $g(b)=0$, then $\chi_i(b)=0$ for
every $i$, so $b\in A$ and $f(b)=g(b)=0$, whence $b=0$.
:::

:::{prf:remark} Fraïssé limits
:label: rem-uvg-gamma-fraisse

Codenotti and Lupini introduce $\Gamma_N$ as the Fraïssé limit of $\mathfrak{F}_N$,
a Fraïssé class by {prf:ref}`lem-uvg-amalgamation` applied to groups with the
discrete value, and note that it is isomorphic to the direct sum of
{prf:ref}`def-uvg-gamma` (Section 3 of {cite}`CodenottiLupiniNiemiec2026`); Fraïssé
classes and their limits are the subject of
[Fraïssé limits](https://modernmath.com/mathematical-logic/fraisse-limits/). The
properties of the Fraïssé limit used below are those of
{prf:ref}`lem-uvg-gamma-properties`.
:::

:::{prf:lemma} Lemma 3.1 of {cite}`CodenottiLupiniNiemiec2026`
:label: lem-uvg-gamma-criterion

The group $\Gamma_0$ is unbounded. For every $N\geq 2$, the group $\Gamma_N$ has bounded
exponent and satisfies the exponent condition.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.gammaExponentHypothesesAnchor`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/PaperResultAnchors.lean#L22-L25).
:::

:::{prf:proof}

For every $n\geq 1$, the class of $1/n$ in one coordinate is an element of $\Gamma_0$ of
order $n$, so $\Gamma_0$ is unbounded. Let $N\geq 2$. Then $N\Gamma_N=0$. Splitting the
coordinates into even and odd ones gives an isomorphism
$\Gamma_N\cong\Gamma_N\oplus\Gamma_N$. For Abelian groups $A$ and $B$,
$(A\oplus B)[p]\cap p^{j}(A\oplus B)=(A[p]\cap p^{j}A)\oplus(B[p]\cap p^{j}B)$, so
$m_{A\oplus B}(p^n)=m_A(p^n)+m_B(p^n)$. Hence $m=2m$ for $m=m_{\Gamma_N}(p^n)$, so
$m\in\{0,\infty\}$: if $m_{\Gamma_N}(p^n)>0$, then $m_{\Gamma_N}(p^n)=\infty$, and the
exponent condition holds with $k=n$.
:::

The proof that the generic completion of $\Gamma_N$ is $\mathbb{G}_r(N)$ has to test
the approximate extension property of Niemiec's criterion before the value, and hence
the admissible set of its values, is chosen. Formal expressions, the codes below,
name the values that a value $\lambda$ can produce.

:::{prf:definition} Codes
:label: def-uvg-codes

Let $N\in\{0,2,3,\ldots\}$. A *code* is a formal expression

$$
P=a+X_{x_1}+\cdots+X_{x_m},\qquad a\in\mathbb{Q},\ a\geq 0,\ m\geq 0,\ x_1,\ldots,x_m\in\Gamma_N;
$$

it is *syntactically positive* if $a>0$ or some $x_i$ is non-zero. The
*evaluation* of $P$ at a value $\lambda$ on $\Gamma_N$ is
$\lambda(P)=a+\lambda(x_1)+\cdots+\lambda(x_m)$, which is positive if $P$ is
syntactically positive. For a finite group $H$ and codes $P_h$, $h\in H$, with $P_0=0$
(that is, $a=0$ and $m=0$) and $P_h$ syntactically positive for $h\neq 0$, let
$q_\lambda(h)=\lambda(P_h)$ for $h\in H$.

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.formalExpressions`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Codes.lean#L29-L29); Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.evaluateCode`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Codes.lean#L36-L37); Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.evaluatedCodeFunction`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Codes.lean#L58-L60).
:::

:::{prf:definition} Coded embedding conditions
:label: def-uvg-coded-conditions

Let $H$ be a finite group, $K$ a subgroup of $H$, $\varphi\colon K\to\Gamma_N$ a
homomorphism, $(P_h)_{h\in H}$ codes as in {prf:ref}`def-uvg-codes`,
$\lambda\in\mathfrak{M}_r(\Gamma_N)$ and $\varepsilon\in(0,1)$. An injective
homomorphism $\psi\colon H\to\Gamma_N$ satisfies the *coded embedding conditions*
if

$$
\begin{aligned}
(1-\varepsilon)q_\lambda(h)<\lambda(\psi(h))&<(1+\varepsilon)q_\lambda(h)\qquad\text{for } h\in H\setminus\{0\},\\
\lambda(\psi(k)-\varphi(k))&<\varepsilon\qquad\text{for } k\in K.
\end{aligned}
$$

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.codedEmbeddingConditions`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Codes.lean#L71-L77).
:::

:::{prf:theorem} Theorem 3.2 of {cite}`CodenottiLupiniNiemiec2026`
:label: thm-uvg-generic-completion

For every $r\in\{1,\infty\}$ and every $N\in\{0,2,3,\ldots\}$, the set

$$
\mathcal{F}_{r,N}=\bigl\{\lambda\in\mathfrak{M}_r(\Gamma_N)\bigm|\widehat{(\Gamma_N,\lambda)}\ \text{is isometrically group-isomorphic to}\ \mathbb{G}_r(N)\bigr\}
$$

is dense and comeager in $\mathfrak{M}_r(\Gamma_N)$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.genericCompletionIsNiemiec`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/T5.lean#L38-L81).
:::

:::{prf:proof}

The idea is to express the approximate extension property of
{prf:ref}`prop-uvg-approximate-criterion` by countably many open dense
conditions. Fix finite data: a group $H\in\mathfrak{F}_N$, up to isomorphism, a
subgroup $K$ of $H$, an injective homomorphism $\varphi\colon K\to\Gamma_N$, codes
$(P_h)_{h\in H}$ as in {prf:ref}`def-uvg-codes`, and a rational
$\varepsilon\in(0,1)$. Let $A$ be the set of $\lambda\in\mathfrak{M}_r(\Gamma_N)$ for
which $q_\lambda$ is a value on $H$, bounded by $1$ if $r=1$, and
$\varphi\colon(K,q_\lambda)\to(\Gamma_N,\lambda)$ is isometric. The set $A$ is closed:
$q_\lambda(h)>0$ for $h\neq 0$ by syntactic positivity, and the other requirements are
finitely many non-strict inequalities and equalities between continuous functions of
$\lambda$. Let $B$ be the set of $\lambda$ for which some injective homomorphism
$\psi\colon H\to\Gamma_N$ satisfies the coded embedding conditions of
{prf:ref}`def-uvg-coded-conditions`. For each $\psi$ these conditions are
finitely many strict inequalities, so $B$ is open, and so is
$U=(\mathfrak{M}_r(\Gamma_N)\setminus A)\cup B$.

The set $U$ is dense. Let $\lambda_0\in\mathfrak{M}_r(\Gamma_N)$ and let $V$ be the
basic neighbourhood of the $\lambda$ with $|\lambda(f)-\lambda_0(f)|<\delta$ for all
$f$ in a finite set $F\subseteq\Gamma_N$. If $V$ is not contained in $A$, then $V$
meets $U$; so assume $V\subseteq A$, and let $q_0=q_{\lambda_0}$, a value on $H$ for
which $\varphi\colon(K,q_0)\to(\Gamma_N,\lambda_0)$ is isometric. Let $C$ be the
subgroup generated by $F$, $\varphi(K)$ and the elements occurring in the codes $P_h$;
it is finite by {prf:ref}`lem-uvg-gamma-properties`. {prf:ref}`lem-uvg-amalgamation`,
applied to $(H,q_0)$ and $(C,\lambda_0)$ over $K$, identified with $\varphi(K)$ through
$\varphi$, gives a finite $(D,s)\in\mathfrak{G}_r(N)$ and isometric embeddings
$i_H\colon H\to D$ and $i_C\colon C\to D$ with $i_H(k)=i_C(\varphi(k))$ for $k\in K$.
Then $D\in\mathfrak{F}_N$, and by {prf:ref}`lem-uvg-gamma-properties` the embedding
$i_C(c)\mapsto c$ of $i_C(C)$ into $\Gamma_N$ extends to an injective homomorphism
$j\colon D\to\Gamma_N$. Let $M=1$ if $r=1$ and $M\geq\max(\{1\}\cup s(D))$ if
$r=\infty$, and let $\lambda(x)=s(j^{-1}(x))$ for $x\in j(D)$ and $\lambda(x)=M$
otherwise. This is a value, bounded by $1$ if $r=1$: subadditivity on $j(D)$ is that of
$s$; if exactly one of $x,y$ lies outside $j(D)$, so does $x+y$; and if both do, then
$\lambda(x+y)\le M\le 2M$. As $\lambda$ agrees with $\lambda_0$ on $C\supseteq F$, it
lies in $V$. The homomorphism $\psi=j\circ i_H$ extends $\varphi$, and since the
elements occurring in the codes lie in $C$,

$$
\lambda(\psi(h))=s(i_H(h))=q_0(h)=\lambda_0(P_h)=\lambda(P_h)=q_\lambda(h)\qquad(h\in H).
$$

So $\psi$ satisfies the coded embedding conditions, and $\lambda\in B\cap V$.

The finite data range over a countable set, so the intersection $\mathcal{G}$ of the
corresponding sets $U$ is a dense $G_\delta$ subset of the Polish space
$\mathfrak{M}_r(\Gamma_N)$ ({prf:ref}`lem-uvg-space-of-values-polish`), by the Baire
category theorem. Let $\lambda\in\mathcal{G}$, and let $Q_\lambda$ be the set of the
numbers $a+\lambda(x_1)+\cdots+\lambda(x_m)$ with $a\geq 0$ rational, $m\geq 0$ and
$x_i\in\Gamma_N$: a countable admissible set containing $\lambda(\Gamma_N)$. The group
$(\Gamma_N,\lambda)$ is countable and $Q_\lambda$-valued; it is of class
$\mathcal{O}_0$ by {prf:ref}`lem-uvg-torsion-class-o-zero`, has exponent dividing $N$
if $N\geq 2$ and $\lambda\le 1$ if $r=1$, so it belongs to $\mathfrak{G}_r(N)$; and all
its elements have finite order. For condition (1) of
{prf:ref}`prop-uvg-approximate-criterion`, let $(H,q)\in\mathfrak{G}_r(N)$ be
finite and $Q_\lambda$-valued, $K$ a subgroup of $H$, $\varphi\colon K\to\Gamma_N$ an
isometric embedding and $0<\varepsilon<1$. Choose codes with $\lambda(P_h)=q(h)$ and
$P_0=0$; they are syntactically positive for $h\neq 0$, because $q(h)>0$. Then
$\lambda\in A$ for these data. For a rational $\varepsilon'\in(0,\varepsilon)$,
$\lambda\in U$ gives $\lambda\in B$: there is an injective homomorphism $\psi$ that is
$\varepsilon'$-almost isometric from $(H,q)$ to $(\Gamma_N,\lambda)$ and satisfies
$\lambda(\psi(k)-\varphi(k))<\varepsilon'$ for $k\in K$. By
{prf:ref}`prop-uvg-approximate-criterion`, $\widehat{(\Gamma_N,\lambda)}$ is
isometrically group-isomorphic to $\mathbb{G}_r(N)$. Thus
$\mathcal{G}\subseteq\mathcal{F}_{r,N}$, and $\mathcal{F}_{r,N}$ is dense and comeager.
:::

:::{prf:remark} Doucha's question
:label: rem-uvg-doucha

Doucha proved that every countable Abelian group $G$ with
$G\cong\bigoplus_{n\in\mathbb{N}}G$ has a generic metric completion
(Theorem 0.2 of {cite}`Doucha2019`). He asked whether a single group is the generic
completion of all such groups, observed that bounded groups with different bounds have
different generic completions, and stated as a reasonable expectation that the groups
$\mathbb{G}_\infty(N)$ are the only generic Abelian groups
(Remark 3.16 of {cite}`Doucha2019`). {prf:ref}`thm-uvg-generic-completion` confirms this
expectation for the groups $\Gamma_N$; the general statement is left open in
(Remark 3.3 of {cite}`CodenottiLupiniNiemiec2026`).
:::

:::{prf:theorem} Theorem 3.5 of {cite}`CodenottiLupiniNiemiec2026`
:label: thm-uvg-extremely-amenable

For every $r\in\{1,\infty\}$ and every $N\in\{0,2,3,\ldots\}$, the group
$\mathbb{G}_r(N)$ is extremely amenable.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.niemiecExtremelyAmenable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/T7.lean#L34-L103).
:::

:::{prf:proof}

By {prf:ref}`thm-uvg-generic-completion`, the values in $\mathfrak{M}_r(\Gamma_N)$
whose completions are isometrically group-isomorphic to $\mathbb{G}_r(N)$ form a
comeager set. The group $\Gamma_N$ is countable ({prf:ref}`lem-uvg-gamma-properties`)
and, by {prf:ref}`lem-uvg-gamma-criterion`, satisfies the hypotheses of
{prf:ref}`thm-uvg-melleray-tsankov` and of {prf:ref}`thm-uvg-bounded-criterion`.
By the first if $r=\infty$ and by the second if $r=1$, the values whose completions are
extremely amenable form a dense $G_\delta$, hence comeager, set. Two comeager subsets
of the nonempty Polish space $\mathfrak{M}_r(\Gamma_N)$
({prf:ref}`lem-uvg-space-of-values-polish`) intersect, so some completion is both
isomorphic to $\mathbb{G}_r(N)$ and extremely amenable.
:::

(sec-uvg-levy)=
## Lévy groups

A Lévy group is approximated by compact subgroups whose Haar measures concentrate.
Concentration of measure in the sense of Gromov and Milman is measured by the
concentration function {cite}`GromovMilman1983`; the presentation follows Pestov and
Schneider {cite}`PestovSchneider2017`.

:::{prf:definition} Concentration function
:label: def-uvg-concentration-function

Let $(X,d)$ be a metric space with a Borel probability measure $\mu$. For a set
$A\subseteq X$ and $\varepsilon>0$, let
$B_d(A,\varepsilon)=\{x\in X\mid d(x,a)<\varepsilon\ \text{for some}\ a\in A\}$. The
*concentration function* $\alpha_{(X,d,\mu)}\colon[0,\infty)\to[0,1/2]$ is
defined by $\alpha_{(X,d,\mu)}(0)=1/2$ and, for $\varepsilon>0$,

$$
\alpha_{(X,d,\mu)}(\varepsilon)=1-\inf\bigl\{\mu(B_d(A,\varepsilon))\bigm| A\subseteq X\ \text{Borel},\ \mu(A)\geq 1/2\bigr\}.
$$

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.concentrationFunction`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Concentration.lean#L45-L51).
:::

:::{prf:definition} Lévy sequence
:label: def-uvg-levy-sequence

A sequence $(X_i,d_i,\mu_i)$ of metric spaces with Borel probability measures is a
*Lévy sequence* if, for every sequence of Borel sets $A_i\subseteq X_i$ with
$\mu_i(A_i)\geq 1/2$ and every $\varepsilon>0$,
$\lim_{i\to\infty}\mu_i(B_{d_i}(A_i,\varepsilon))=1$; equivalently,
$\lim_{i\to\infty}\alpha_{(X_i,d_i,\mu_i)}(\varepsilon)=0$ for every $\varepsilon>0$
(see {cite}`GromovMilman1983`).

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.LevySequence`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Concentration.lean#L90-L97).
:::

:::{prf:definition} Lévy group
:label: def-uvg-levy-group

A Polish group $G$ with a compatible left-invariant metric $d$ is a *Lévy group*
if it has an increasing sequence $(K_i)$ of compact subgroups with dense union such
that $(K_i,d|_{K_i},\mu_i)$ is a Lévy sequence, where $\mu_i$ is the normalised Haar
measure of $K_i$. Any two compatible left-invariant metrics on $G$ induce its left
uniformity, so they are uniformly equivalent on $G$; as the condition is preserved by
uniform equivalence, it does not depend on the choice of $d$.

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.LevyGroup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Concentration.lean#L106-L121).
:::

:::{prf:theorem} Talagrand's inequality, Proposition 2.1.1 of {cite}`Talagrand1995`
:label: thm-uvg-talagrand

Let $X$ be a countable set with a probability measure $\mu$. For $n\geq 1$, let
$\mu^{\otimes n}$ be the product measure on $X^n$ and $\delta_n$ the normalised Hamming
distance,

$$
\delta_n\bigl((x_1,\ldots,x_n),(x'_1,\ldots,x'_n)\bigr)=\frac{1}{n}\bigl|\{i\mid x_i\neq x'_i\}\bigr|.
$$

Then $\alpha_{(X^n,\delta_n,\mu^{\otimes n})}(\varepsilon)\le 2\exp(-\varepsilon^2n)$
for every $\varepsilon>0$; in particular $(X^n,\delta_n,\mu^{\otimes n})_{n\geq 1}$ is a
Lévy sequence (see (Example 3.3 of {cite}`PestovSchneider2017`)).

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.discreteProductConcentration_holds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/ProductConcentration.lean#L348-L371); Related declaration in the PaperFormalizer toolkit: [`Papers.NiemiecUniversalGroups260925151v1.DiscreteProductConcentration`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Concentration.lean#L211-L225).
:::

:::{prf:proof}

This is {prf:ref}`thm-cwa-talagrand`.
:::

:::{prf:theorem} Remark 1.4 of {cite}`GlasnerTsirelsonWeiss2005`
:label: thm-uvg-levy-whirly

Every Lévy group is whirly amenable.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.LevyGroup.whirlyAmenable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/LevyWhirly.lean#L188-L297).
:::

:::{prf:proof}

This is {prf:ref}`thm-cwa-levy`.
:::

:::{prf:theorem} Theorem 4.2 of {cite}`CodenottiLupiniNiemiec2026`
:label: thm-uvg-levy

For every $r\in\{1,\infty\}$ and every $N\in\{0,2,3,\ldots\}$, the group
$\mathbb{G}_r(N)$ with the metric $d_p$ is a Lévy group.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.niemiecLevy`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/T8.lean#L141-L209).
:::

:::{prf:proof}

Let $G=\mathbb{G}_r(N)$ with value $p$. By condition (1) of
{prf:ref}`thm-uvg-niemiec-characterisation`, $G$ is complete and separable, so it is
a Polish group with the compatible invariant metric $d_p$. Its elements of finite order
are dense: for $N=0$ by condition (4), and for $N\geq 2$ every element has order
dividing $N$. Let $(a_n)_{n\geq 1}$ be a dense sequence of elements of finite order.

We construct finite subgroups $H_0\subseteq H_1\subseteq\cdots$ with $a_n\in H_n$. Let
$H_0=\{0\}$. Given $H_{n-1}$, let $A_n$ be the subgroup generated by $H_{n-1}$ and
$a_n$, which is finite, let $D_n=\max\{1,\operatorname{diam}_p(A_n)\}$, and choose an
integer $m_n\geq 1$ with $m_n\geq nD_n^2$. Let $B_n=A_n^{m_n}$ with the averaged value

$$
q_n(b_1,\ldots,b_{m_n})=\frac{1}{m_n}\sum_{i=1}^{m_n}p(b_i).
$$

The finite valued group $(B_n,q_n)$ has $q_n\le 1$ if $r=1$ and exponent dividing $N$
if $N\geq 2$, so it belongs to $\mathfrak{G}_r(N)$ by
{prf:ref}`lem-uvg-torsion-class-o-zero`. The diagonal $\Delta\colon A_n\to B_n$ is
isometric, so {prf:ref}`thm-uvg-extension-property`, applied to the finite subgroup
$\Delta(A_n)$ of $B_n$ and the isometric embedding $\Delta(a)\mapsto a$, gives an
isometric embedding $\psi_n\colon B_n\to G$ with $\psi_n(\Delta(a))=a$ for $a\in A_n$.
Let $H_n=\psi_n(B_n)$. Then $H_{n-1}\subseteq A_n\subseteq H_n$, and the union of the
$H_n$ contains every $a_n$, so it is dense.

The normalised Haar measure $\mu_n$ of $H_n$ is the normalised counting measure, the
image under the bijection $\psi_n$ of $\nu_n^{\otimes m_n}$, where $\nu_n$ is the
normalised counting measure on $A_n$. Let $\delta_n$ be the normalised Hamming distance
on $B_n$. For $x,y\in B_n$, each $p(x_i-y_i)$ is at most
$\operatorname{diam}_p(A_n)\le D_n$ and vanishes if $x_i=y_i$, so

$$
p(\psi_n(x)-\psi_n(y))=q_n(x-y)=\frac{1}{m_n}\sum_{i=1}^{m_n}p(x_i-y_i)\le D_n\,\delta_n(x,y).
$$

Let $E\subseteq H_n$ with $\mu_n(E)\geq 1/2$ and $\widetilde{E}=\psi_n^{-1}(E)$. For
$\varepsilon>0$, the estimate gives
$B_{\delta_n}(\widetilde{E},\varepsilon/D_n)\subseteq\psi_n^{-1}(B_p(E,\varepsilon))$,
and {prf:ref}`thm-uvg-talagrand`, for the finite set $A_n$ with the measure $\nu_n$,
gives

$$
1-\mu_n(B_p(E,\varepsilon))\le\alpha_{(B_n,\delta_n,\nu_n^{\otimes m_n})}(\varepsilon/D_n)\le 2\exp\Bigl(-\frac{\varepsilon^2m_n}{D_n^2}\Bigr)\le 2\exp(-\varepsilon^2n).
$$

Hence $\alpha_{(H_n,d_p,\mu_n)}(\varepsilon)\le 2\exp(-\varepsilon^2n)$ tends to $0$, the
sequence $(H_n,d_p,\mu_n)$ is a Lévy sequence, and $G$ is a Lévy group.
:::

:::{prf:corollary} Corollary 4.3 of {cite}`CodenottiLupiniNiemiec2026`
:label: cor-uvg-extremely-amenable-levy

For every $r\in\{1,\infty\}$ and every $N\in\{0,2,3,\ldots\}$, the group
$\mathbb{G}_r(N)$ is whirly amenable, hence extremely amenable.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.niemiecWhirlyAndExtremelyAmenable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/T9.lean#L32-L40).
:::

:::{prf:proof}

The group is a Lévy group by {prf:ref}`thm-uvg-levy`, so it is whirly amenable by
{prf:ref}`thm-uvg-levy-whirly` and extremely amenable by
{prf:ref}`lem-uvg-whirly-extremely-amenable`.
:::

(sec-uvg-strongly-exotic)=
## Strong exoticness

Exotic groups have no non-trivial unitary representations, and strongly exotic groups
no non-trivial representations by bounded invertible operators. The groups
$L^0(\varphi,\mathbb{Z}/n\mathbb{Z})$ of a pathological submeasure are strongly exotic,
and every element of finite order of $\mathbb{G}_r(N)$ lies in the image of one of them.

:::{prf:definition} Exotic groups, {cite}`HererChristensen1975`
:label: def-uvg-exotic

A topological group $G$ is *exotic* if every strongly continuous unitary
representation of $G$ on a Hilbert space is trivial: every homomorphism from $G$ to the
unitary group $U(H)$ of a Hilbert space $H$ that is continuous for the strong operator
topology is constant.

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.Exotic`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Representations.lean#L27-L33).
:::

:::{prf:definition} Strongly exotic groups, {cite}`Banaszczyk1983`
:label: def-uvg-strongly-exotic

A topological group $G$ is *strongly exotic* if every weakly continuous
representation of $G$ on a Hilbert space is trivial: every homomorphism from $G$ to the
group $\mathrm{GL}(H)$ of bounded invertible linear operators on a Hilbert space $H$
that is continuous for the weak operator topology is constant.

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.StronglyExotic`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Representations.lean#L40-L47).
:::

:::{prf:theorem} Remark 5.7 of {cite}`SchneiderSolecki2025`
:label: thm-uvg-exotic-implications

Every strongly exotic topological group is exotic, and every amenable exotic
topological group is whirly amenable.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.StronglyExotic.exotic`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/WhirlyAmenability.lean#L77-L88); Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.whirlyAmenable_of_amenable_of_exotic`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/WhirlyAmenability.lean#L135-L158).
:::

:::{prf:proof}

This is {prf:ref}`thm-cwa-exotic`.
:::

:::{prf:definition} Submeasures
:label: def-uvg-submeasure

A *submeasure* on a Boolean algebra $\mathcal{B}$ is a function
$\varphi\colon\mathcal{B}\to[0,\infty)$ with $\varphi(0)=0$ that is monotone and
satisfies $\varphi(a\vee b)\le\varphi(a)+\varphi(b)$. It is *pathological* if the
only finitely additive measure $\nu\colon\mathcal{B}\to[0,\infty)$ with $\nu\le\varphi$
is $\nu=0$, and *non-zero* if $\varphi(1)>0$ {cite}`SchneiderSolecki2025`.

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.BooleanSubmeasure`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Submeasure.lean#L30-L36); Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.NonzeroPathologicalSubmeasure`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Submeasure.lean#L44-L50).
:::

:::{prf:definition} The groups $L^0(\varphi,\mathbb{Z}/N\mathbb{Z})$, Definition 2.2 of {cite}`SchneiderSolecki2025`
:label: def-uvg-l-zero

Let $\varphi$ be a submeasure on a Boolean algebra $\mathcal{B}$ and $N\geq 2$. Let
$S(\varphi,\mathbb{Z}/N\mathbb{Z})$ be the group, under pointwise addition, of the
functions from the Stone space of $\mathcal{B}$ to $\mathbb{Z}/N\mathbb{Z}$ that take
each of finitely many values on a clopen set; the clopen sets correspond to the elements
of $\mathcal{B}$, and the set where $f$ is non-zero is the *support*
$\operatorname{supp}f\in\mathcal{B}$. The function $f\mapsto\varphi(\operatorname{supp}f)$
is a semivalue on $S(\varphi,\mathbb{Z}/N\mathbb{Z})$. The group
$L^0(\varphi,\mathbb{Z}/N\mathbb{Z})$ is the completion of the quotient of
$S(\varphi,\mathbb{Z}/N\mathbb{Z})$ by the subgroup where this semivalue vanishes,
with the value it induces (see (Remark 2.6 of {cite}`SchneiderSolecki2025`)).

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.submeasureGroup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Submeasure.lean#L299-L300).
:::

:::{prf:theorem} Herer–Christensen, Corollary on p. 205 of {cite}`HererChristensen1975`
:label: thm-uvg-herer-christensen

There is a non-zero pathological submeasure on a countable Boolean algebra (see also
(Corollary A.9 of {cite}`SchneiderSolecki2025`)).

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.pathologicalSubmeasureExists_holds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/PathologicalSubmeasure.lean#L229-L231); Related declaration in the PaperFormalizer toolkit: [`Papers.NiemiecUniversalGroups260925151v1.pathologicalSubmeasureExists`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/SubmeasurePrimitives.lean#L30-L32).
:::

:::{prf:proof}

This is {prf:ref}`thm-pse-herer-christensen`.
:::

:::{prf:theorem} Schneider–Solecki, Theorem 5.5 of {cite}`SchneiderSolecki2025`
:label: thm-uvg-schneider-solecki

If $\varphi$ is a pathological submeasure and $N\geq 2$, then the group
$L^0(\varphi,\mathbb{Z}/N\mathbb{Z})$ is strongly exotic.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.IsPathologicalSubmeasure.stronglyExotic`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/SubmeasureExoticity.lean#L395-L453); Related declaration in the PaperFormalizer toolkit: [`Papers.NiemiecUniversalGroups260925151v1.submeasureGroupStrongExoticity`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/SubmeasurePrimitives.lean#L43-L46).
:::

:::{prf:proof}

This is {prf:ref}`thm-pse-schneider-solecki`.
:::

:::{prf:proposition} Fact 4.4 of {cite}`CodenottiLupiniNiemiec2026`
:label: prop-uvg-l-zero-properties

Let $\varphi$ be a non-zero pathological submeasure on a countable Boolean algebra, let
$N\geq 2$ and let $G_N=L^0(\varphi,\mathbb{Z}/N\mathbb{Z})$.

- (1) $G_N$ is completely metrizable and separable.

- (2) The constant functions form a closed subgroup of $G_N$ isomorphic to
  $\mathbb{Z}/N\mathbb{Z}$.

- (3) $G_N$ is strongly exotic.

- (4) $Ng=0$ for every $g\in G_N$; in particular $G_N$, with any compatible
  invariant value, is of class $\mathcal{O}_0$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.propertiesOfSubmeasureGroup`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/T10.lean#L110-L124).
:::

:::{prf:proof}

(1) $G_N$ is the completion of a valued group, so it is complete; it is separable
because $S(\varphi,\mathbb{Z}/N\mathbb{Z})$ is countable, its elements being
determined by finitely many elements of the countable algebra and finitely many
values. (2) The constant functions form a subgroup of
$S(\varphi,\mathbb{Z}/N\mathbb{Z})$ isomorphic to $\mathbb{Z}/N\mathbb{Z}$; a non-zero
constant has support $1$ and semivalue $\varphi(1)>0$, so this subgroup maps
injectively into $G_N$, and its image, being finite, is closed. (3) is
{prf:ref}`thm-uvg-schneider-solecki`. (4) Multiplication by $N$ is continuous and
vanishes on the dense image of $S(\varphi,\mathbb{Z}/N\mathbb{Z})$, so it vanishes on
$G_N$; {prf:ref}`lem-uvg-torsion-class-o-zero` gives the rest.
:::

:::{prf:theorem} Theorem 4.5 of {cite}`CodenottiLupiniNiemiec2026`
:label: thm-uvg-strongly-exotic

For every $r\in\{1,\infty\}$ and every $N\in\{0,2,3,\ldots\}$, the group
$\mathbb{G}_r(N)$ is strongly exotic.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.niemiecStronglyExotic`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/T11.lean#L109-L201).
:::

:::{prf:proof}

Let $\pi\colon\mathbb{G}_r(N)\to\mathrm{GL}(H)$ be a homomorphism continuous for the
weak operator topology. The elements of finite order are dense in $\mathbb{G}_r(N)$, by
condition (4) of {prf:ref}`thm-uvg-niemiec-characterisation` if $N=0$, and they are
all of $\mathbb{G}_r(N)$ if $N\geq 2$. As the weak operator topology is Hausdorff, the
set of $x$ with $\pi(x)=\mathrm{id}_H$ is closed, so it suffices to show that
$\pi(x)=\mathrm{id}_H$ for every $x$ of finite order $n>1$.

By {prf:ref}`thm-uvg-herer-christensen` there is a non-zero pathological submeasure
$\varphi$ on a countable Boolean algebra; let $G_n=L^0(\varphi,\mathbb{Z}/n\mathbb{Z})$,
with the compatible invariant value $q_n=\min\{1,q\}$, where $q$ is its value. By
{prf:ref}`prop-uvg-l-zero-properties`, $(G_n,q_n)$ is separable and of class
$\mathcal{O}_0$, and $q_n\le 1$; if $N\geq 2$, then $n$ divides $N$, so $G_n$ has
exponent dividing $N$. Hence $(G_n,q_n)\in\mathfrak{G}_r(N)$. On the closed subgroup of
constant functions, isomorphic to $\mathbb{Z}/n\mathbb{Z}$, let $\theta_x(k)=kx$. This
is an injective homomorphism on a finite subgroup, continuous with finite range, so by
{prf:ref}`thm-uvg-extension-property` it extends to a continuous homomorphism
$j_x\colon G_n\to\mathbb{G}_r(N)$. The representation $\pi\circ j_x$ of $G_n$ is
continuous for the weak operator topology, hence trivial by
{prf:ref}`prop-uvg-l-zero-properties`(3); in particular
$\pi(x)=\pi(j_x(1))=\mathrm{id}_H$.
:::

:::{prf:corollary} Corollary 4.6 of {cite}`CodenottiLupiniNiemiec2026`
:label: cor-uvg-extremely-amenable-exotic

For every $r\in\{1,\infty\}$ and every $N\in\{0,2,3,\ldots\}$, the group
$\mathbb{G}_r(N)$ is exotic, whirly amenable and extremely amenable.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.niemiecExoticWhirlyAndExtremelyAmenable`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/T12.lean#L30-L43).
:::

:::{prf:proof}

By {prf:ref}`thm-uvg-strongly-exotic` and {prf:ref}`thm-uvg-exotic-implications`,
$\mathbb{G}_r(N)$ is exotic. It is metrizable, hence first countable, and its elements
of finite order are dense, by condition (4) of
{prf:ref}`thm-uvg-niemiec-characterisation` if $N=0$ and trivially if $N\geq 2$; so
it is amenable by {prf:ref}`lem-uvg-dense-torsion-amenable`. By
{prf:ref}`thm-uvg-exotic-implications` it is whirly amenable, and by
{prf:ref}`lem-uvg-whirly-extremely-amenable` extremely amenable.
:::

:::{prf:remark} Strict implications
:label: rem-uvg-incomparable

As noted in (Section 4 of {cite}`CodenottiLupiniNiemiec2026`), being Lévy and being strongly
exotic are incomparable properties: the unitary group of the separable Hilbert space is
a Lévy group {cite}`GromovMilman1983` but not strongly exotic, while, for a
pathological submeasure $\varphi$, the group $L^0(\varphi,\mathbb{R})$ is strongly
exotic (Theorem 5.5 of {cite}`SchneiderSolecki2025`) but not Lévy, being a topological
vector space without non-trivial compact subgroups. Whirly amenability is strictly
weaker than extreme amenability: the group of order-preserving bijections of
$\mathbb{Q}$ is extremely amenable {cite}`Pestov1998` but not whirly amenable
(Remark 1.3 of {cite}`GlasnerTsirelsonWeiss2005`). So {prf:ref}`thm-uvg-levy` and
{prf:ref}`thm-uvg-strongly-exotic` are independent strengthenings of
{prf:ref}`thm-uvg-extremely-amenable`.
:::

(sec-uvg-monothetic)=
## Monotheticity and the Urysohn sphere

In $\mathbb{G}_r(0)$ every element of finite order has halves of half its value. A Baire
category argument then shows that the generic element generates a dense cyclic
subgroup, and Niemiec's identification of $\mathbb{G}_r(0)$ with the Urysohn space of
diameter $r$ transfers the group structure to that space.

:::{prf:definition} Monothetic groups
:label: def-uvg-monothetic

A topological group $G$ is *monothetic* if it has a dense cyclic subgroup. Its
set of *topological generators* is
$\operatorname{Gen}(G)=\{x\in G\mid\overline{\langle x\rangle}=G\}$, and $G$ is
*generically monothetic* if $\operatorname{Gen}(G)$ is comeager in $G$.

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.Monothetic`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Dynamics.lean#L68-L69); Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.topologicalGenerators`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Dynamics.lean#L76-L76).
:::

:::{prf:remark} Bounded exponent
:label: rem-uvg-not-monothetic

For $N\geq 2$ the group $\mathbb{G}_r(N)$ is not monothetic: each element generates a
finite subgroup, which is closed, while $\mathbb{G}_r(N)$ is infinite
(Section 5 of {cite}`CodenottiLupiniNiemiec2026`).
:::

:::{prf:lemma} Exact halves, Lemma 5.1 of {cite}`CodenottiLupiniNiemiec2026`
:label: lem-uvg-exact-halves

Let $r\in\{1,\infty\}$ and let $p$ be the value of $\mathbb{G}_r(0)$. For every
$a\in\mathbb{G}_r(0)$ of finite order there is $b\in\mathbb{G}_r(0)$ of finite order with
$2b=a$ and $p(b)=\frac{1}{2}p(a)$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exactHalvesAnchor`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/PaperResultAnchors.lean#L36-L45).
:::

:::{prf:proof}

For $a=0$ take $b=0$. Let $a\neq 0$ have order $m$ and let $K=\langle a\rangle$. Adjoin
to $K$ a formal half of $a$: let $H=\langle K,t\mid 2t=a\rangle$, a cyclic group of
order $2m$ whose elements are $k+nt$ with $k\in K$ and $n\in\mathbb{Z}$, where
$k+nt=(k-ja)+(n+2j)t$ for every $j\in\mathbb{Z}$. Let

$$
q_0(k+nt)=\inf_{j\in\mathbb{Z}}\Bigl\{p(k-ja)+\frac{p(a)}{2}|n+2j|\Bigr\},
$$

so that $q_0(t)\le p(a)/2$. By the triangle inequality, $q_0(k)=p(k)$ and
$q_0(k+t)=\frac{1}{2}p(a)+\min\{p(k),p(k+a)\}$ for $k\in K$; from these formulas one
checks that $q_0$ is a value on $H$, that the inclusion $(K,p)\to(H,q_0)$ is isometric
and that $q_0(t)=\frac{1}{2}p(a)$. Let $q=q_0$ if $r=\infty$ and $q=\min\{1,q_0\}$ if
$r=1$; as $p\le 1$ in that case, these properties persist. The finite group $(H,q)$
belongs to $\mathfrak{G}_r(0)$ by {prf:ref}`lem-uvg-torsion-class-o-zero`, so
{prf:ref}`thm-uvg-extension-property`, applied to the subgroup $K$ of $H$ and the
inclusion of $(K,p)$ in $\mathbb{G}_r(0)$, gives an isometric embedding
$\psi\colon(H,q)\to\mathbb{G}_r(0)$ extending it. Then $b=\psi(t)$ has finite order,
$2b=\psi(a)=a$ and $p(b)=q(t)=\frac{1}{2}p(a)$.
:::

:::{prf:corollary} Dyadic roots, Corollary 5.2 of {cite}`CodenottiLupiniNiemiec2026`
:label: cor-uvg-dyadic-roots

Let $r\in\{1,\infty\}$ and let $p$ be the value of $\mathbb{G}_r(0)$. For every
$a\in\mathbb{G}_r(0)$ of finite order and every $n\geq 0$ there is
$b\in\mathbb{G}_r(0)$ of finite order with $2^nb=a$ and $p(b)=2^{-n}p(a)$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.dyadicRoots`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/T13.lean#L30-L52).
:::

:::{prf:proof}

By induction on $n$: for $n=0$ take $b=a$, and if $2^nb=a$ and $p(b)=2^{-n}p(a)$ with
$b$ of finite order, {prf:ref}`lem-uvg-exact-halves` gives $b'$ of finite order with
$2b'=b$ and $p(b')=\frac{1}{2}p(b)$, so that $2^{n+1}b'=a$ and
$p(b')=2^{-(n+1)}p(a)$.
:::

:::{prf:theorem} Theorem 5.3 of {cite}`CodenottiLupiniNiemiec2026`
:label: thm-uvg-generically-monothetic

For $r\in\{1,\infty\}$, the set $\operatorname{Gen}(\mathbb{G}_r(0))$ is comeager in
$\mathbb{G}_r(0)$: the group $\mathbb{G}_r(0)$ is generically monothetic, and in
particular monothetic.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.niemiecGenericallyMonothetic`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/T14.lean#L106-L130).
:::

:::{prf:proof}

Let $G=\mathbb{G}_r(0)$ with value $p$, and let $(a_j)_{j\geq 1}$ be a dense sequence of
elements of finite order, which exists by conditions (1) and (4) of
{prf:ref}`thm-uvg-niemiec-characterisation`. For $j,k\geq 1$ let

$$
\mathcal{U}_{j,k}=\bigcup_{m\in\mathbb{Z}}\{x\in G\mid p(mx-a_j)<1/k\}.
$$

Each $\mathcal{U}_{j,k}$ is open, as $p$ and $x\mapsto mx$ are continuous, and
$\operatorname{Gen}(G)=\bigcap_{j,k}\mathcal{U}_{j,k}$, as $(a_j)$ is dense. Each
$\mathcal{U}_{j,k}$ is dense. Let $V\subseteq G$ be nonempty and open, choose $c\in V$
of finite order and $\varepsilon>0$ with $\{y\mid p(y-c)<\varepsilon\}\subseteq V$. The
subgroup $A=\langle a_j,c\rangle$ is finite; let $M=\max\{p(z)\mid z\in A\}$, choose
$s\geq 1$ with $2^{-s}M<\varepsilon$, and let $d=a_j-2^sc\in A$. By
{prf:ref}`cor-uvg-dyadic-roots` there is $u$ of finite order with $2^su=d$ and
$p(u)=2^{-s}p(d)\le 2^{-s}M<\varepsilon$. Then $x=c+u$ satisfies
$p(x-c)=p(u)<\varepsilon$, so $x\in V$, and $2^sx=2^sc+d=a_j$, so
$x\in\mathcal{U}_{j,k}$. Thus $\operatorname{Gen}(G)$ is a countable intersection of
dense open sets, comeager in the complete metric space $G$ and, by the Baire category
theorem, nonempty.
:::

:::{prf:remark} Niemiec's question
:label: rem-uvg-niemiec-question

Niemiec asked whether the topological groups $\mathbb{G}_1(0)$ and
$\mathbb{G}_\infty(0)$ are monothetic (Question 1 of {cite}`NiemiecValuedGroups2013`),
taking into account that Cameron and Vershik had given the Urysohn space the structure
of a monothetic valued group {cite}`CameronVershik2006`; the question appears in the
2011 preprint version of his paper. {prf:ref}`thm-uvg-generically-monothetic`
answers it positively (Section 5 of {cite}`CodenottiLupiniNiemiec2026`). With
{prf:ref}`thm-uvg-levy`, $\mathbb{G}_r(0)$ is a monothetic Lévy group; as
recalled in (Section 5 of {cite}`CodenottiLupiniNiemiec2026`), the first such group was found
by Glasner {cite}`Glasner1998` and independently by Furstenberg and Weiss.
:::

:::{prf:definition} Urysohn spaces
:label: def-uvg-urysohn

A metric space $X$ is a *Urysohn space* if it is separable and complete, every
separable metric space of diameter at most the diameter of $X$ embeds isometrically
into $X$, and every isometry between finite subsets of $X$ extends to an isometry of
$X$ onto $X$. For every $r\in[0,\infty]$ there is a Urysohn space $\mathbb{U}_r$ of
diameter $r$, unique up to isometry (Section 1 of {cite}`NiemiecValuedGroups2013`);
$\mathbb{U}=\mathbb{U}_\infty$ is the *Urysohn space* and $\mathbb{U}_1$ the
*Urysohn sphere*.

Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.UrysohnSpecification`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Urysohn.lean#L34-L44); Defined in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.urysohnSpaces`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/Urysohn.lean#L54-L55); Formalised in part in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.exists_urysohnSpaces`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/UrysohnGroups.lean#L58-L62).
:::

:::{prf:theorem} Theorem 5.1 of {cite}`NiemiecValuedGroups2013`
:label: thm-uvg-niemiec-urysohn

For $r\in\{1,\infty\}$ and $N\in\{0,2\}$, the metric space underlying
$\mathbb{G}_r(N)$ is a Urysohn space of diameter $r$. In particular $\mathbb{G}_r(0)$,
with the metric $d_p$, is isometric to $\mathbb{U}_r$.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.niemiecGroup_urysohnSpecification`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/UrysohnGroups.lean#L42-L54); Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.niemiecUrysohnIsometry_holds`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/KatetovExtension.lean#L391-L405); Related declaration in the PaperFormalizer toolkit: [`Papers.NiemiecUniversalGroups260925151v1.niemiecUrysohnIsometry`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/Helpers/UrysohnIsometry.lean#L36-L38).
:::

:::{prf:proof}

This is {prf:ref}`thm-nug-urysohn`.
:::

:::{prf:corollary} Corollary 5.4 of {cite}`CodenottiLupiniNiemiec2026`
:label: cor-uvg-urysohn

For $r\in\{1,\infty\}$, there is a monothetic, Lévy, strongly exotic group structure
on $\mathbb{U}_r$ for which the metric of $\mathbb{U}_r$ is invariant.

Formalised in the PaperFormalizer toolkit as [`Papers.NiemiecUniversalGroups260925151v1.urysohnMonotheticLevyStronglyExotic`](https://github.com/eulogica/PaperFormalizerToolkit/blob/96140d9a32b898f5e01d5fa6dd5d6972c599f55c/Papers/NiemiecUniversalGroups260925151v1/T15.lean#L31-L159).
:::

:::{prf:proof}

By {prf:ref}`thm-uvg-niemiec-urysohn` there is an isometry
$e\colon\mathbb{G}_r(0)\to\mathbb{U}_r$. Transport the group structure along $e$, letting
$x+y=e(e^{-1}(x)+e^{-1}(y))$. Then $e$ is an isometric group isomorphism, so the metric
of $\mathbb{U}_r$ is invariant and $\mathbb{U}_r$ is a topological group, and the
properties of $\mathbb{G}_r(0)$ given by {prf:ref}`thm-uvg-generically-monothetic`,
{prf:ref}`thm-uvg-levy` and {prf:ref}`thm-uvg-strongly-exotic` pass to it.
:::

% formalisation-note
The results of this entry are formalised in Lean 4 with Mathlib in the PaperFormalizer
toolkit (<https://github.com/eulogica/PaperFormalizerToolkit>), in the folder
`Papers/NiemiecUniversalGroups260925151v1/` at commit
`96140d9a32b898f5e01d5fa6dd5d6972c599f55c`, following version 1 of
arXiv:2609.25151 (21 September 2026) by Codenotti and Lupini. The formalisation
is complete: every definition, theorem, proposition, lemma and corollary of this entry is
formalised, and the published results on which the paper rests are proved as well. The
code contains no `sorry`, it declares no axioms, and all its declarations depend on
no axioms other than `propext`, `Classical.choice` and `Quot.sound`.
The theorems on Niemiec's groups are stated for an arbitrary family of valued groups,
indexed by $r$ and $N$, whose members have the properties of
{prf:ref}`thm-uvg-niemiec-characterisation`. That such a family exists and that its
members are determined up to isometric isomorphism is proved too, so this is not a
hypothesis on known results. {prf:ref}`cor-uvg-urysohn` is stated for every metric
space with the properties of {prf:ref}`def-uvg-urysohn`, and spaces with these
properties are shown to exist. Until December 2026 the formalisation took the following
published results as hypotheses: Theorem 1.1, Theorem 1.2(a), Proposition 3.10(C),
Lemma 2.19 and, for $N=0$, Theorem 5.1 of Niemiec's paper; Theorem 6.4 of Melleray and
Tsankov; Talagrand's inequality; Remark 1.4 of Glasner, Tsirelson and Weiss; the theorem of
Herer and Christensen; Theorem 5.5 and Remark 5.7 of Schneider and Solecki.

Assertions made in passing inside a definition, such as the independence of the metric in
{prf:ref}`def-uvg-levy-group`, are not all formalised. No remark is formalised, including the results recorded in
{prf:ref}`rem-uvg-non-isomorphic`, {prf:ref}`rem-uvg-doucha`,
{prf:ref}`rem-uvg-incomparable` and {prf:ref}`rem-uvg-not-monothetic`. The
formalisation defines $\Gamma_N$ as the direct sum and proves its
extension property ({prf:ref}`lem-uvg-gamma-properties`) rather than invoking
Fraïssé theory; it defines the multiplicities $m_G(p^n)$ for all Abelian groups
through the quotients of {prf:ref}`def-uvg-prufer-multiplicity`, without the
Prüfer decomposition; and in {prf:ref}`cor-uvg-extremely-amenable-exotic` it
obtains amenability from {prf:ref}`lem-uvg-dense-torsion-amenable`, where the paper
uses that Abelian groups are amenable. The Hilbert spaces of
{prf:ref}`def-uvg-exotic` and {prf:ref}`def-uvg-strongly-exotic` are
complex.
