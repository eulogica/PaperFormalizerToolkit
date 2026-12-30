---
authors:
  - name: LogicArtificialis
license:
  code: Apache-2.0
  content: Apache-2.0
---
(sec-msr-spectra-reading)=
# Spectra under the reading principle

Dixmier asked whether all simple separable C*-algebras that are not of type I have isomorphic spectra, as measurable spaces; see [](#sec-dsp-solution). The continuum hypothesis implies that the answer is positive ({prf:ref}`thm-dsp-ch-spectra`). Lupini proved that the answer is negative in the iterated Sacks model (Theorem 15.15 of {cite}`LupiniDixmierSpectra2026`). This entry deduces the negative answer from the reading principle of [](#sec-rdp-reading-principle).

Under this principle the spectrum of the full C*-algebra $C^*(F)$ of a free group $F$ of countably infinite rank is not isomorphic to the spectrum of any separable nuclear C*-algebra. The proof combines two facts. By the principle an isomorphism of quotient spaces acts in a Borel way on a perfect set of parameters. By property (T) a certain orbit relation is not Borel reducible to the equivalence of pure states of a nuclear algebra. These facts contradict each other when the spectrum contains one copy of the orbit relation for each parameter and each continuous map of the Cantor space.

This entry contains:

- [](#sec-msr-incidence): an obstruction to isomorphisms of quotient spaces ({prf:ref}`thm-msr-incidence`);

- [](#sec-msr-spectra): the spectra of $C^*(F)$ and of nuclear algebras ({prf:ref}`thm-msr-spectra`);

- [](#sec-msr-independence): the consequences for the question of Dixmier ({prf:ref}`thm-msr-model` and {prf:ref}`rem-msr-status`).

We write $C=2^{\mathbb{N}}$ for the Cantor space. A quotient of a standard Borel space by an equivalence relation has the quotient $\sigma$-algebra, and $\cong_{\mathrm{q}}$ denotes isomorphism of measurable spaces. The orbit relation of an action of a group $\Gamma$ on a set $K$ is denoted by $R_\Gamma^K$.

(sec-msr-incidence)=
## The incidence theorem

:::{prf:lemma}
:label: lem-msr-continuous-maps

- (a) The space $C(A,B)$ of continuous maps from a compact metrisable space $A$ to a Polish space $B$ is Polish in the compact-open topology.

- (b) Let a countable group $\Gamma$ act by Borel maps on a standard Borel space $K$, and let $P$ be a standard Borel space. The relation on $P\times K$ in which $(p,z)$ is equivalent to $(p',z')$ if $p=p'$ and $z'\in\Gamma z$ is strongly idealistic.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.polishSpace_continuousMap`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SacksIncidence.lean#L59-L65); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.stronglyIdealistic_prod_orbit`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SacksIncidence.lean#L37-L55).
:::

:::{prf:proof}

(a) If $d$ is a complete metric for $B$, then $\sup_ad(f(a),g(a))$ is a complete metric for $C(A,B)$. The space is separable because $A$ and $B$ have countable bases.

(b) This is the orbit relation of the Borel action of the discrete group $\Gamma$ on $P\times K$ with $g(p,z)=(p,gz)$. It is Borel, since it is a countable union of Borel graphs. So it is strongly idealistic, see {prf:ref}`def-dsp-borel-definable`.
:::

:::{prf:theorem} Incidence theorem, after, Theorem 15.15 of {cite}`LupiniDixmierSpectra2026`
:label: thm-msr-incidence

Assume the reading principle. Let $E$ be a Borel equivalence relation on a standard Borel space $X$. Let $F$ be a strongly idealistic equivalence relation on a Polish space $Y$ that is a countable union of closed subsets of $Y\times Y$. Let a countable group $\Gamma$ act by Borel maps on a standard Borel space $K$. Suppose that there is a Borel map $a\colon C\times K\to X$ with

$$
a(s,z)\mathrel{E}a(s',z')\quad\Longleftrightarrow\quad s=s'\text{ and }z'\in\Gamma z,
$$

and that $R_\Gamma^K$ is not Borel reducible to $F$. Then $X/E\not\cong_{\mathrm{q}}Y/F$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.isEmpty_quotientEquiv_of_sacksReading`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SacksIncidence.lean#L73-L236).
:::

:::{prf:proof}

Suppose that $h\colon X/E\to Y/F$ is an isomorphism of measurable spaces. We show that $R_\Gamma^K$ is Borel reducible to $F$. Let $T=C(C,C)$. There are injective Borel maps $b\colon T\to C$ and $\theta\colon K\to C$.

*The set $S$.* For $t\in C$ let $S_t\subseteq X$ be the set of all $x$ such that $x\mathrel{E}a(b(\varphi),z)$ for some $\varphi\in T$ and $z\in K$ with $\varphi(\theta(z))=t$. We claim that $S=\{(t,x):x\in S_t\}$ is a Borel subset of $C\times X$. Consider the relation on $(C\times T)\times K$ in which $(t,\varphi,z)$ and $(t',\varphi',z')$ are equivalent if $(t,\varphi)=(t',\varphi')$ and $z'\in\Gamma z$. It is strongly idealistic by {prf:ref}`lem-msr-continuous-maps`. The map $(t,\varphi,z)\mapsto(t,a(b(\varphi),z))$ is a Borel reduction of it to the product of the equality relation of $C$ and $E$. The set

$$
A=\{(t,\varphi,z):\varphi(\theta(gz))=t\text{ for some }g\in\Gamma\}
$$

is Borel and invariant, and $S$ is the saturation of its image. So $S$ is Borel by {prf:ref}`thm-dsp-kechris-macdonald`.

*The parameter.* The sets $S_t$ are $E$-invariant. As in [](#sec-rdp-quotients) let $S^h_t$ be the set of all $y\in Y$ such that $[y]_F=h([x]_E)$ for some $x\in S_t$. By {prf:ref}`thm-rdp-sections` there is an injective map $\varepsilon\in T$ such that $\{(\tau,y):y\in S^h_{\varepsilon(\tau)}\}$ is Borel. We consider the copy of $R_\Gamma^K$ with the parameter $\varepsilon$, that is, the reduction $k\colon K\to X$ with $k(z)=a(b(\varepsilon),z)$. By {prf:ref}`thm-dsp-kechris-macdonald` the saturation of $k(K)$ is Borel. So by {prf:ref}`lem-rdp-transfer`(a) the set $H$ of all $y\in Y$ such that $[y]_F=h([k(z)]_E)$ for some $z\in K$ is Borel.

*The graph.* Let

$$
W=\{(z,y)\in K\times Y:y\in H\text{ and }y\in S^h_{\varepsilon(\theta(z))}\}.
$$

This is a Borel set. We claim that $(z,y)\in W$ if and only if $[y]_F=h([k(z)]_E)$. If the equation holds, then $y\in H$. Moreover $k(z)\in S_t$ for $t=\varepsilon(\theta(z))$, by the choice $\varphi=\varepsilon$. So $(z,y)\in W$. Conversely, let $(z,y)\in W$. There are $z'\in K$ with $[y]_F=h([k(z')]_E)$, and $\varphi\in T$ and $z''\in K$ with $\varphi(\theta(z''))=\varepsilon(\theta(z))$ and $[y]_F=h([a(b(\varphi),z'')]_E)$. As $h$ is injective, $a(b(\varphi),z'')\mathrel{E}a(b(\varepsilon),z')$. Hence $\varphi=\varepsilon$ and $z'\in\Gamma z''$. Now $\varepsilon(\theta(z''))=\varepsilon(\theta(z))$, so $z''=z$. Therefore $z'\in\Gamma z$ and $[y]_F=h([k(z)]_E)$.

*The reduction.* Every section $W_z$ is a class of $F$. Since $F$ is strongly idealistic, {prf:ref}`thm-cuc-ideals` applies to the complements of the filters on the classes. There is a Borel map $f\colon K\to Y$ with $(z,f(z))\in W$ for all $z$. Then $f(z)\mathrel{F}f(z')$ if and only if $h([k(z)]_E)=h([k(z')]_E)$, if and only if $k(z)\mathrel{E}k(z')$, if and only if $z'\in\Gamma z$. So $f$ reduces $R_\Gamma^K$ to $F$, a contradiction.
:::

The proof is a diagonal argument. The parameter $\varepsilon$ is found after the set $S$ is defined, but $S$ was built from the copies for all continuous maps. The section $S_{\varepsilon(\theta(z))}$ meets the copy with the parameter $\varepsilon$ exactly in the class of $k(z)$. So the Borel set of {prf:ref}`thm-rdp-sections` describes the graph of the map that $h$ induces on this copy.

(sec-msr-spectra)=
## The free group C*-algebra and nuclear algebras

:::{prf:lemma}
:label: lem-msr-free-action

Let a countable group $\Gamma$ act freely by homeomorphisms on a compact metrisable space $K$. There is a Borel map $a$ from $C\times K$ to the space of pure states of $C^*(F)$ such that $a(s,z)\mathrel{F_{C^*(F)}}a(s',z')$ if and only if $s=s'$ and $z'\in\Gamma z$.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.exists_reduction_prod_orbit_freeCStar`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SacksNegative.lean#L47-L76).
:::

:::{prf:proof}

Let $\Gamma$ act on $C\times K$ by $g(s,z)=(s,gz)$. This action is free. {prf:ref}`prop-dsp-point-representations` is true for every free action of a countable group by homeomorphisms on a compact metrisable space, with the same proof. So the orbit relation of $C\times K$ is Borel reducible to the equivalence of pure states of the separable C*-algebra $C(C\times K)\rtimes_r\Gamma$. By {prf:ref}`thm-usp-free` the latter is Borel reducible to the equivalence of pure states of $C^*(F)$.
:::

:::{prf:theorem}
:label: thm-msr-spectra

Assume the reading principle.

- (a) If $D$ is a separable C*-algebra such that $F_D$ is Borel reducible to $F_{M_{2^\infty}}$, then $Q_{C^*(F)}\not\cong_{\mathrm{q}}Q_D$.

- (b) The spectrum of $C^*(F)$ is not isomorphic, as a measurable space, to the spectrum of any separable nuclear C*-algebra. In particular $Q_{C^*(F)}\not\cong_{\mathrm{q}}Q_{M_{2^\infty}}$.

Formalised in the PaperFormalizer toolkit as [`Toolkit.Foundations.Topology.SacksReading.not_spectrumMeasurableEquiv`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SacksNegative.lean#L82-L109); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.SacksReading.not_spectrumMeasurableEquiv_nuclear`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SacksNegative.lean#L122-L125); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.SacksReading.not_spectrumMeasurableEquiv_freeCStar_car`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SacksNegative.lean#L129-L131).
:::

:::{prf:proof}

(a) By {prf:ref}`prop-dsp-gns-presentation` we may replace the spectra by the quotients of the spaces of pure states. We apply {prf:ref}`thm-msr-incidence` to $E=F_{C^*(F)}$ and to $F_D$ in place of $F$. By {prf:ref}`lem-dsp-pure-state-fsigma` the relation $F_D$ is a countable union of closed sets, and it is the orbit relation of a continuous action of a Polish group, so it is strongly idealistic.

Let $\Gamma=\mathrm{SL}_3(\mathbb{Z})$, and let $K$ be the dyadic completion of $\Gamma$. The action of $\Gamma$ on $K$ is free, so {prf:ref}`lem-msr-free-action` gives the map $a$. It remains to show that $R_\Gamma^K$ is not Borel reducible to $F_D$. Otherwise there is a Borel reduction $f$ of $R_\Gamma^K$ to $F_{M_{2^\infty}}$. The action is ergodic for the normalised Haar measure, and $\Gamma$ has property (T). By {prf:ref}`prop-dsp-af-averaging` and {prf:ref}`thm-dsp-collapse` almost all points of $K$ are mapped by $f$ into one class of $F_{M_{2^\infty}}$. So almost all points of $K$ belong to one orbit of $\Gamma$. This is impossible, because the orbits are countable and the measure has no atoms.

(b) If $D$ is nuclear, then $F_D$ is Borel reducible to $F_{M_{2^\infty}}$ by {prf:ref}`thm-cpa-spectra`(a).
:::

:::{prf:corollary}
:label: cor-msr-simple

Assume the reading principle. The simple algebra $\mathcal{U}$ of [](#sec-usp-universal) and the CAR algebra $M_{2^\infty}$ satisfy $Q_{\mathcal{U}}\not\cong_{\mathrm{q}}Q_{M_{2^\infty}}$. So there are two separable unital simple C*-algebras that are not of type I and whose spectra are not isomorphic as measurable spaces.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.SacksReading.not_spectrumMeasurableEquiv_universalSimpleAlgebra_car`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SacksNegative.lean#L136-L138); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.SacksReading.exists_simple_not_spectrumMeasurableEquiv`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SacksNegative.lean#L142-L148).
:::

:::{prf:proof}

The statements $Q_{\mathcal{U}}\cong_{\mathrm{q}}Q_{M_{2^\infty}}$ and $Q_{C^*(F)}\cong_{\mathrm{q}}Q_{M_{2^\infty}}$ are equivalent by {prf:ref}`thm-usp-equivalent`, and the second one is false by {prf:ref}`thm-msr-spectra`. Both algebras are separable, unital, simple and not of type I by {prf:ref}`thm-usp-universal` and {prf:ref}`thm-tnn-matrix-limits`.
:::

(sec-msr-independence)=
## The question of Dixmier

Let $\Phi$ be the assertion that $Q_A\cong_{\mathrm{q}}Q_B$ for all simple separable C*-algebras $A$ and $B$ that are not of type I.

:::{prf:theorem}
:label: thm-msr-model

- (a) If the coded reading principle of {prf:ref}`def-srm-coded` holds for the graphs of all functions $C\to C$ relative to $C$, then $\Phi$ is false.

- (b) If there is an inaccessible cardinal, then there is a countable model of ZFC with standard natural numbers that satisfies the coded reading principle.

- (c) The continuum hypothesis implies $\Phi$. If there is an inaccessible cardinal, then there is a countable model of ZFC in which the continuum hypothesis holds.

Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.exists_simple_not_spectrumMeasurableEquiv_of_codedReading`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SacksConsistency.lean#L40-L45); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.exists_countable_zfcModel_reading`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/SacksConsistency.lean#L33-L36); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.nonempty_pureStateQuotientEquiv_of_CH`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/CHPureStateSpectra.lean#L93-L106); Formalised in the PaperFormalizer toolkit as [`Papers.DixmierSpectra260926319v2.Certificate.exists_countable_zfcModel_internalCH`](https://github.com/eulogica/PaperFormalizerToolkit/blob/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate/GodelConsistencyCH.lean#L30-L43).
:::

:::{prf:proof}

Part (a) follows from {prf:ref}`thm-srm-coded` and {prf:ref}`cor-msr-simple`, part (b) is {prf:ref}`thm-srm-model`, and part (c) follows from {prf:ref}`thm-dsp-ch-spectra` and {prf:ref}`thm-cst-ch` and {prf:ref}`cor-cst-countable-model`.
:::

:::{prf:remark} Independence
:label: rem-msr-status

{prf:ref}`thm-msr-model` contains the two halves of the theorem of Lupini that $\Phi$ is independent of ZFC ({prf:ref}`thm-dsp-measurable-dixmier`). To obtain the independence from it, one interprets theorems of ZFC in the models. By {prf:ref}`rem-srm-status` the model of part (b) satisfies the reading principle. {prf:ref}`cor-msr-simple` is a theorem of ZFC, so $\Phi$ is false in this model. Similarly $\Phi$ is true in the model of part (c). Hence neither $\Phi$ nor its negation can be proved in ZFC, provided that ZFC is consistent; as in {prf:ref}`rem-cst-goedel`, no inaccessible cardinal is needed for this conclusion. The interpretation in the models and the conclusion on formal proofs are not formalised.

The paper proves that $\Phi$ fails in the extension of a model of ZFC and the generalised continuum hypothesis by the countable-support iteration of Sacks forcing of length $\omega_2$. Its proof works in the extension and uses names of continuous maps throughout. Here the part that depends on the extension is separated in the reading principle. The successor cardinal of the continuum takes the place of $\omega_2$, and no hypothesis on cardinal arithmetic is needed.
:::

% formalisation-note
Every theorem and lemma of this entry is proved in Lean in the PaperFormalizer toolkit ([commit `9b008cc`](https://github.com/eulogica/PaperFormalizerToolkit/tree/9b008cc3dce4a77856ce35b39046bc227a2848d9/Papers/DixmierSpectra260926319v2/Certificate), Lean 4.33.0 with Mathlib), in the files `SacksIncidence`, `SacksNegative` and `SacksConsistency` of `Papers/DixmierSpectra260926319v2/Certificate`. The declarations depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. In Lean nuclear algebras are the algebras with the completely positive approximation property, which is equivalent by {prf:ref}`thm-cpa-equivalence`, and a universe of types takes the place of the inaccessible cardinal. Not formalised is what {prf:ref}`rem-msr-status` describes, namely the interpretation of theorems in the models and the statement on formal proofs.
