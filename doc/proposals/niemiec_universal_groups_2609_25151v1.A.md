# Cited results from niemiec_universal_groups_2609_25151v1 proposed for your toolkit

Created 2026-10-31T09:09:08.039Z. The paper relies on 7 cited result(s) it does not prove that could join your toolkit.
Unbuilt, each stays an assumption of the paper. Decide each by editing the `decision:` line in its
`decision` block:

- `accept` — build it in your toolkit (proved and reviewed before the paper's proofs); the paper then
  uses it instead of assuming it. Building a deep result takes a while.
- `accept_with_edits` — the same, with your changes: add an `edits:` line, then one `<field>: <value>`
  line per change (fields: division, target_module, proposed_name, title, reference, content; indented lines continue a value).
- `decline` — it stays a cited assumption of the paper.
- `defer` — not now; it stays an assumption and may be proposed again.
- Any decision may carry a `note: <text>` line; it is kept in the ledger.

Then run:

    paperformalizer propose niemiec_universal_groups_2609_25151v1 --round A --apply --toolkit .

## a-thm-niemiec-characterization · Existence and uniqueness of universal valued abelian groups

**Goes to.** Tricks › Topology — Meets the judgement bar as a reusable universal construction in metric group theory, using a domain library for valued groups. (The dependency graph reads it as Foundations-shaped: it leans on Mathlib alone.)

**First sighting.** A technique seen in one paper only; deferring it keeps it on record, and it returns when another of your papers proves the same pattern.

**Reference.** Piotr Niemiec, Universal valued Abelian groups, Advances in Mathematics 235 (2013), Theorem 1.1; supplied text from arXiv:1103.1623v2.

**Content.**

> Let [r ∈ {1, ∞}](hyp:hr) and [N be an integer equal to 0 or at least 2](hyp:hN). Then [there exists a unique valued abelian group (G, p), up to isometric group isomorphism, with the following properties: G is complete and separable, p(x) ≤ r for every x, p(nx)/n → 0 for every x as positive integers n → ∞, and Nx = 0 for every x when N ≠ 0; whenever H is a finite abelian group with value q ≤ r and NH = 0 when N ≠ 0, K is a subgroup of H, φ: K → G is an isometric homomorphism, and 0 < ε < 1, there is a homomorphism ψ: H → G such that p(φ(x) − ψ(x)) ≤ ε for every x ∈ K and (1 − ε)q(y) ≤ p(ψ(y)) ≤ (1 + ε)q(y) for every y ∈ H; and, when N = 0, the elements of finite order are dense in G](goal). Here a value is a nonnegative real function that vanishes exactly at zero, is unchanged by negation, and satisfies the triangle inequality; its associated distance is d(x, y) = p(x − y).

**In the paper.** The paper uses this universal family through finite universality and finite homogeneity; the cited characterization instead specifies approximate extension of finite homomorphisms.

**Why it is reusable.** Provides canonical targets for universality and homogeneity arguments in metric abelian groups; no recurrence is supplied, so offered by judgement for the record. Building it requires substantial valued-group amalgamation and approximate back-and-forth theory.

**In your other papers.** first time — no other paper of yours states it.

**Closest existing results.**
  - Supplies the ambient metric group structure, but neither constructs a universal group nor proves its extension property or uniqueness. (Mathlib: NormedAddCommGroup)

**If accepted.** It is built in your toolkit from scratch (stated as above, proved and reviewed); the paper then uses it instead of assuming it.

**Independent check.** agrees — Matches the cited characterization, including sublinear growth and dense torsion when N = 0. No duplicate identified; this specialized construction fits Tricks/Topology.

<details><summary>Lean details</summary>

- Name in the toolkit: `Toolkit.Tricks.Topology.exists_unique_universal_valued_abelian_group` in `Toolkit/Tricks/Topology/UniversalValuedGroups.lean` (Tricks) — a new module: Universal valued abelian groups: construction, extension, completion recognition, and underlying metric spaces.
- Cited by the paper as `thm:niemiec-characterization` (Piotr Niemiec (2013). Universal valued Abelian groups, Theorem 1.1); assumed until built

</details>

```decision
decision: defer
note: as the agent recommended: Defer for this first run. Constructing and proving uniqueness of the universal valued groups is a substantial separate project. Keep the known characterization explicit while proving the new paper results.
```

## a-thm-extension-property-for-g-r-n · Controlled extension into universal valued abelian groups

**Goes to.** Tricks › Topology — Meets the judgement bar as a reusable extension technique for homomorphisms into universal metric groups. (The dependency graph reads it as Foundations-shaped: it leans on Mathlib alone.)

**First sighting.** A technique seen in one paper only; deferring it keeps it on record, and it returns when another of your papers proves the same pattern.

**Reference.** Piotr Niemiec, Universal valued Abelian groups, Advances in Mathematics 235 (2013), Theorem 1.2(A)(i)–(ii); supplied text from arXiv:1103.1623v2.

**Content.**

> Let [r ∈ {1, ∞}](hyp:hr), [N be an integer equal to 0 or at least 2](hyp:hN), and Gᵣ(N) be the universal valued abelian group with value p. Let H be an abelian group with value q such that [H is separable, q ≤ r, q(nx)/n → 0 for every x, and Nx = 0 for every x when N ≠ 0](hyp:hH). Let [K be a closed subgroup of H](hyp:hK), and let [φ: K → Gᵣ(N) be a continuous homomorphism whose image has compact closure](hyp:hφ,hcompact). Then [there exist moduli of continuity ω ≢ 0, ρ ≢ 0, and τ such that p(φ(x)) ≤ ω(q(x)) and τ(dist_q(x, ker φ)) ≤ ρ(p(φ(x))) for every x ∈ K, with τ(t) + ρ(s) ≤ ρ(ω(t) + s) for all s, t ≥ 0 and, if r = 1, τ(1) ≤ ρ(1); τ can be chosen nonzero if φ is open onto its image. Moreover, for every nonzero modulus ω satisfying the first bound on K, there is a continuous homomorphism Φ: H → Gᵣ(N) extending φ, satisfying p(Φ(x)) ≤ ω(q(x)) for every x ∈ H, whose kernel is ker φ viewed as a subgroup of H, and preserving every second bound associated with compatible moduli ρ ≢ 0 and τ as above. In particular, an isometric φ admits an isometric extension](goal). Here dist_q(x, ker φ) = inf {q(x − y): y ∈ ker φ}.

**In the paper.** The paper uses the kernel-preserving extension and its topological and isometric embedding consequences, without the full control by moduli.

**Why it is reusable.** Supports embedding and extension problems for separable metric abelian groups; no recurrence is supplied, so offered by judgement for the record. The proof is substantial and depends on the universal-group construction and controlled extension theory.

**In your other papers.** first time — no other paper of yours states it.

**Closest existing results.**
  - Completion supports extension from dense subspaces under suitable continuity assumptions; this theorem extends from arbitrary closed subgroups while preserving kernels and quantitative bounds. (Mathlib: UniformSpace.Completion)

**If accepted.** It is built in your toolkit from scratch (stated as above, proved and reviewed); the paper then uses it instead of assuming it.

**Independent check.** agrees — Matches the hypotheses, compatible modulus bounds, kernel preservation, and isometric consequence of Theorem 1.2(A). No duplicate identified; Tricks/Topology is appropriate.

<details><summary>Lean details</summary>

- Name in the toolkit: `Toolkit.Tricks.Topology.exists_controlled_extension_to_universal_valued_group` in `Toolkit/Tricks/Topology/UniversalValuedGroups.lean` (Tricks) — a new module: Universal valued abelian groups: construction, extension, completion recognition, and underlying metric spaces.
- Cited by the paper as `thm:extension-property-for-g-r-n` (Piotr Niemiec (2013). Universal valued Abelian groups, Theorem 1.2(a)); assumed until built

</details>

```decision
decision: defer
note: as the agent recommended: Defer for this first run. The full modulus-controlled extension theorem needs substantial additional valued-group machinery; the paper can use it as explicit cited background.
```

## a-prop-characterizing-niemiec-groups-in-terms-of-approximate-extension-property · Recognizing universal valued groups by approximate extension

**Goes to.** Tricks › Topology — Meets the judgement bar as an independent recognition technique for completions of approximate universal constructions. (The dependency graph reads it as Foundations-shaped: it leans on Mathlib alone.)

**First sighting.** A technique seen in one paper only; deferring it keeps it on record, and it returns when another of your papers proves the same pattern.

**Reference.** Piotr Niemiec, Universal valued Abelian groups, Advances in Mathematics 235 (2013), Proposition 3.10(C), with conditions (QG1), (QG2), and equation (2-1); supplied text from arXiv:1103.1623v2.

**Content.**

> Let [r ∈ {1, ∞}](hyp:hr) and [N be an integer equal to 0 or at least 2](hyp:hN). Let [Q ⊆ ℝ contain 0, have its nonnegative part dense in [0, ∞), and be closed under addition of nonnegative members](hyp:hQ). Let G be an abelian group with value p such that [G is separable, p ≤ r, p(nx)/n → 0 for every x, and Nx = 0 for every x when N ≠ 0](hyp:hG). Assume [p takes its values in Q](hyp:hpQ), [the elements of finite order are dense in G](hyp:htorsion), and [whenever H is a finite abelian group with Q-valued value q ≤ r and NH = 0 when N ≠ 0, K is a subgroup of H, φ: K → G is an isometric homomorphism, and 0 < ε < 1, there is a homomorphism ψ: H → G satisfying p(ψ(x) − φ(x)) ≤ ε for every x ∈ K and (1 − ε)q(y) ≤ p(ψ(y)) ≤ (1 + ε)q(y) for every y ∈ H](hyp:hextension). Then [the metric completion of G is isometrically group-isomorphic to the universal valued abelian group Gᵣ(N)](goal).

**In the paper.** The paper applies this recognition criterion to a countable Q-valued group, whereas the cited result requires neither Q nor G to be countable.

**Why it is reusable.** Allows new dense constructions to be identified through finite approximate tests rather than an explicit isomorphism; no recurrence is supplied, so offered by judgement for the record. Building it requires substantial approximation theory beyond the universal-group existence theorem.

**In your other papers.** first time — no other paper of yours states it.

**Closest existing results.**
  - Constructs the completion but does not identify it with a universal group from approximate finite extension properties. (Mathlib: UniformSpace.Completion)

**If accepted.** It is built in your toolkit from scratch (stated as above, proved and reviewed); the paper then uses it instead of assuming it.

**Independent check.** agrees — Faithfully expands the ambient class and QG1–QG2 without imposing countability on Q or G. No duplicate identified; the recognition theorem fits Tricks/Topology.

<details><summary>Lean details</summary>

- Name in the toolkit: `Toolkit.Tricks.Topology.completion_isometric_universal_of_approximate_extension` in `Toolkit/Tricks/Topology/UniversalValuedGroups.lean` (Tricks) — a new module: Universal valued abelian groups: construction, extension, completion recognition, and underlying metric spaces.
- Cited by the paper as `prop:characterizing-niemiec-groups-in-terms-of-approximate-extension-property` (Piotr Niemiec (2013). Universal valued Abelian groups, Proposition 3.10(C)); assumed until built

</details>

```decision
decision: defer
note: as the agent recommended: Defer for this first run. The completion recognition theorem is substantial background. The paper will still prove its own generic-completion argument using this cited criterion.
```

## a-thm-criterion-for-extreme-amenability · Generic extreme amenability of invariant metrics

**Goes to.** Tricks › Topology — Meets the judgement bar as a reusable genericity theorem in topological dynamics, requiring domain vocabulary for extreme amenability. (The dependency graph reads it as Foundations-shaped: it leans on Mathlib alone.)

**First sighting.** A technique seen in one paper only; deferring it keeps it on record, and it returns when another of your papers proves the same pattern.

**Reference.** Julien Melleray and Todor Tsankov, Generic representations of abelian groups and extreme amenability, Israel Journal of Mathematics 198 (2013), Theorem 6.4, p. 149; property (*) in Section 2.

**Content.**

> Let [Γ be a countable abelian group](hyp:hcountable). Assume [either no positive integer annihilates Γ, or some positive integer annihilates Γ and the following multiplicity condition holds: for every prime p and positive integer n, if the cyclic group of order pⁿ occurs in the Prüfer decomposition of Γ, then for some k ≥ n the cyclic group of order pᵏ occurs with infinite multiplicity](hyp:halternative). Then [the set of all bi-invariant metrics ρ on Γ for which the topological group (Γ, ρ) is extremely amenable is a dense Gδ subset of the space of all bi-invariant metrics on Γ equipped with pointwise convergence](goal). Extreme amenability means that every continuous action on a nonempty compact Hausdorff space has a fixed point.

**In the paper.** The paper uses the equivalent formulation in which the metric completion is extremely amenable.

**Why it is reusable.** Gives a general method for obtaining extremely amenable completions of countable abelian groups; no recurrence is supplied, so offered by judgement for the record. Building it is a major project requiring topological dynamics, invariant metric spaces, and bounded abelian-group structure theory.

**In your other papers.** first time — no other paper of yours states it.

**Closest existing results.**
  - Expresses the topological conclusion but supplies no extreme-amenability criterion or density theorem for invariant metrics. (Mathlib: IsGδ)
  - Provides general category theory, not the group-theoretic construction establishing this particular dense Gδ set. (Mathlib: BaireSpace)

**If accepted.** It is built in your toolkit from scratch (stated as above, proved and reviewed); the paper then uses it instead of assuming it.

**Independent check.** agrees — Matches Theorem 6.4, including the bounded-group multiplicity condition and pointwise topology. No duplicate identified; this specialized dynamics theorem fits Tricks/Topology.

<details><summary>Lean details</summary>

- Name in the toolkit: `Toolkit.Tricks.Topology.dense_isGdelta_extremely_amenable_invariant_metrics` in `Toolkit/Tricks/Topology/ExtremeAmenability.lean` (Tricks) — a new module: Extreme amenability of topological groups and genericity in spaces of invariant metrics.
- Cited by the paper as `thm:criterion-for-extreme-amenability` (Melleray, Julien and Tsankov, Todor (2013). Generic representations of abelian groups and extreme amenability, Theorem 6.4); assumed until built

</details>

```decision
decision: defer
note: as the agent recommended: Defer for this first run. Generic extreme amenability for arbitrary countable Abelian groups is a separate proof project. The bounded adaptation and the applications in this paper remain local proof obligations.
```

## a-lem-amalgamation · Isometric amalgamation of valued abelian groups

**Goes to.** Tricks › Topology — Meets the judgement bar as a reusable amalgamation technique for metric abelian groups and finite valued structures. (The dependency graph reads it as Foundations-shaped: it leans on Mathlib alone.)

**First sighting.** A technique seen in one paper only; deferring it keeps it on record, and it returns when another of your papers proves the same pattern.

**Reference.** Piotr Niemiec, Universal valued Abelian groups, Advances in Mathematics 235 (2013), Lemma 2.19 and equation (2-1); supplied text from arXiv:1103.1623v2.

**Content.**

> Let [r ∈ {1, ∞}](hyp:hr) and [N be an integer equal to 0 or at least 2](hyp:hN). For j = 0, 1, 2, let Dⱼ be an abelian group with value λⱼ such that [Dⱼ is separable, λⱼ ≤ r, λⱼ(nx)/n → 0 for every x, and Nx = 0 for every x when N ≠ 0](hyp:hD). Let [φ₁: D₀ → D₁ and φ₂: D₀ → D₂ be isometric homomorphisms](hyp:hφ1,hφ2). Then [there exist a separable valued abelian group (D, λ) satisfying the same value bound, sublinear growth condition, and annihilation condition, and isometric homomorphisms ψ₁: D₁ → D and ψ₂: D₂ → D such that ψ₁ ∘ φ₁ = ψ₂ ∘ φ₂; moreover, whenever Q ⊆ ℝ contains 0, has its nonnegative part dense in [0, ∞), is closed under addition of nonnegative members, and D₁ and D₂ are finite with values in Q, the amalgam D can be chosen finite with values in Q](goal).

**In the paper.** The paper uses this amalgamation theorem, including its finite Q-valued refinement, to combine valued group extensions.

**Why it is reusable.** Amalgamation is an independent construction used in universal structures and compatible metric extensions; no recurrence is supplied, so offered by judgement for the record. Building the positivity and finite Q-valued refinements requires a substantive proof.

**In your other papers.** first time — no other paper of yours states it.

**Closest existing results.**
  - Describes a quotient norm through an infimum, but does not construct the commuting isometric embeddings or prove preservation of finite Q-valued structure. (Mathlib: quotient_norm_mk_eq)

**If accepted.** It is built in your toolkit from scratch (stated as above, proved and reviewed); the paper then uses it instead of assuming it.

**Independent check.** agrees — Matches Lemma 2.19 and its finite Q-valued refinement. Quotient norm machinery is not a duplicate; the specialized metric-group construction fits Tricks/Topology.

<details><summary>Lean details</summary>

- Name in the toolkit: `Toolkit.Tricks.Topology.exists_isometric_amalgam_valued_abelian_groups` in `Toolkit/Tricks/Topology/ValuedGroupAmalgamation.lean` (Tricks) — a new module: Isometric amalgamation of valued abelian groups, including finite amalgams with restricted value sets.
- Cited by the paper as `lem:amalgamation` (Piotr Niemiec (2013). Universal valued Abelian groups, Lemma 2.19); assumed until built

</details>

```decision
decision: defer
note: as the agent recommended: Defer for this first run. General isometric amalgamation and its finite value-range refinement deserve a separate reusable proof. Keep this known ingredient explicit for the first paper.
```

## a-prop-properties-of-g-n · Strong exoticness of groups built from pathological submeasures

**Goes to.** Tricks › Topology — Meets the judgement bar as a general construction of strongly exotic groups using a domain library for submeasures. (The dependency graph reads it as Foundations-shaped: it leans on Mathlib alone.)

**First sighting.** A technique seen in one paper only; deferring it keeps it on record, and it returns when another of your papers proves the same pattern.

**Reference.** Friedrich Martin Schneider and Sławomir Solecki, Groups without unitary representations, submeasures, and the escape property, Mathematische Annalen 391 (2025), Theorem 5.5; construction in Definition 2.2.

**Content.**

> Let [φ be a pathological submeasure on a Boolean algebra](hyp:hφ), meaning that φ is a nonnegative monotone subadditive function vanishing at zero and no nonzero finitely additive nonnegative measure is dominated by φ, and let G be a topological group. Then [both the group S(φ, G) of G-valued simple functions on finite Boolean partitions, with convergence in φ, and its Raikov completion L⁰(φ, G) are strongly exotic: every homomorphism from either group to the group of invertible bounded linear operators on any Hilbert space that is continuous for the weak operator topology is trivial](goal).

**In the paper.** The paper takes G to be the finite cyclic group of order N and the Boolean algebra to be countable, and combines this theorem with separate completion, constant-embedding, separability, and exponent facts.

**Why it is reusable.** Constructs strongly exotic groups for arbitrary topological coefficient groups, well beyond finite cyclic examples; no recurrence is supplied, so offered by judgement for the record. Building it requires substantial new submeasure-group and operator-representation theory; the paper's bundled auxiliary properties are not separate entries here.

**In your other papers.** first time — no other paper of yours states it.

**Closest existing results.**
  - Supplies measurable simple functions, not Boolean-partition groups with submeasure convergence or their representation-theoretic exoticness. (Mathlib: MeasureTheory.SimpleFunc)
  - Supplies completion machinery but no theorem excluding weakly continuous Hilbert-space representations. (Mathlib: UniformSpace.Completion)

**If accepted.** It is built in your toolkit from scratch (stated as above, proved and reviewed); the paper then uses it instead of assuming it.

**Independent check.** agrees — Matches Theorem 5.5 for arbitrary topological coefficient groups and correctly defines strong exoticness. No duplicate identified; Tricks/Topology is the appropriate home.

<details><summary>Lean details</summary>

- Name in the toolkit: `Toolkit.Tricks.Topology.strongly_exotic_submeasure_groups` in `Toolkit/Tricks/Topology/ExoticSubmeasureGroups.lean` (Tricks) — a new module: Simple-function groups over submeasures, their completions, and strong exoticness.
- Cited by the paper as `prop:properties-of-g-n` (Schneider, Friedrich Martin and Solecki, S\lawomir (2025). Groups without unitary representations, submeasures, and the escape property, Definition 2.2; Remarks 2.5-2.6; Theorem 5.5; Corollary A.9); assumed until built

</details>

```decision
decision: defer
note: as the agent recommended: Defer for this first run. The pathological-submeasure representation-rigidity theorem is substantial separate background. It supplies strong exoticness; the full recalled fact also accounts for existence, completion and constant embeddings. The transfer argument of this paper remains to be proved.
```

## a-lem-urysohn-isometry-niemiec-theorem-5-1 · Urysohn metric spaces underlying universal valued groups

**Goes to.** Tricks › Topology — Meets the judgement bar as a reusable identification connecting universal metric groups with Urysohn spaces. (The dependency graph reads it as Foundations-shaped: it leans on Mathlib alone.)

**First sighting.** A technique seen in one paper only; deferring it keeps it on record, and it returns when another of your papers proves the same pattern.

**Reference.** Piotr Niemiec, Universal valued Abelian groups, Advances in Mathematics 235 (2013), Theorem 5.1; supplied text from arXiv:1103.1623v2.

**Content.**

> Let [r ∈ {1, ∞}](hyp:hr) and [N ∈ {0, 2}](hyp:hN). Then [the metric space underlying the universal valued abelian group Gᵣ(N) is complete and separable, contains an isometric copy of every separable metric space of diameter at most r, and extends every isometry between finite subspaces to a surjective isometry of the whole space; consequently it is isometric to the Urysohn sphere of diameter 1 when r = 1 and to the unbounded Urysohn universal metric space when r = ∞](goal).

**In the paper.** The paper uses the N = 0 case to transfer a group structure to the corresponding Urysohn space.

**Why it is reusable.** Transfers constructions and properties between metric abelian groups and Urysohn spaces, including the Boolean case; no recurrence is supplied, so offered by judgement for the record. Building it requires substantial Urysohn-space theory in addition to the universal valued-group construction.

**In your other papers.** first time — no other paper of yours states it.

**Closest existing results.**
  - Expresses an isometric identification but does not establish Urysohn universality or finite ultrahomogeneity for these groups. (Mathlib: IsometryEquiv)

**If accepted.** It is built in your toolkit from scratch (stated as above, proved and reviewed); the paper then uses it instead of assuming it.

**Independent check.** agrees — Correctly expands the Urysohn conclusion for both allowed exponents and diameter bounds. No duplicate identified; it fits the proposed universal-valued-groups module in Tricks/Topology.

<details><summary>Lean details</summary>

- Name in the toolkit: `Toolkit.Tricks.Topology.universal_valued_group_is_urysohn` in `Toolkit/Tricks/Topology/UniversalValuedGroups.lean` (Tricks) — a new module: Universal valued abelian groups: construction, extension, completion recognition, and underlying metric spaces.
- Cited by the paper as `lem:urysohn-isometry-niemiec-theorem-5-1` (Piotr Niemiec (2013). Universal valued Abelian groups, Theorem 5.1); assumed until built

</details>

```decision
decision: defer
note: as the agent recommended: Defer for this first run. Identifying the underlying metric spaces with the Urysohn spaces is substantial background. The paper will still prove its final group-structure corollary using this cited identification.
```
