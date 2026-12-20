# Results from niemiec_universal_groups_2609_25151v1 proposed for your toolkit

Created 2026-11-01T06:42:37.806Z. The paper's formalization proved 6 result(s) that could join your toolkit.
Each is one main result; "If accepted" says how it enters the toolkit. Decide each by editing the
`decision:` line in its `decision` block:

- `accept` — bring it into your toolkit as the entry says; the paper then uses it from there.
- `accept_with_edits` — the same, with your changes: add an `edits:` line, then one `<field>: <value>`
  line per change (fields: division, target_module, proposed_name, title, reference, content; indented lines continue a value).
  What the result proves is not edited; on one of the paper's own results `content` cannot change.
- `generalize_first` — build a general form of it in your toolkit; the paper's result becomes its corollary.
- `decline` — keep it inside the paper.
- `defer` — not now; it stays in the paper and may be proposed again.
- Any decision may carry a `note: <text>` line; it is kept in the ledger.

Then run:

    paperformalizer propose niemiec_universal_groups_2609_25151v1 --round B --apply --toolkit .

## Your toolkit now

- 0 result(s) in the toolkit (main results; helpers counted with them).
- 0 of your 1 verified paper(s) use the toolkit (0%).

## b-amenable-of-densefiniteorder · Amenability of abelian topological groups

**Goes to.** Foundations › Topology — Classical amenability theorem, statable using Mathlib topological actions and regular Borel measures.

**Reference.** Fremlin, Measure Theory, Volume 4, Theorem 449C(f), with Definition 449A. [Source](https://www1.essex.ac.uk/maths/people/fremlin/chap44.pdf)

**Content.**

> Let [G be an abelian topological group](hyp:G). Then [every continuous action of G on a nonempty compact Hausdorff space X admits a regular Borel probability measure μ satisfying μ(g · A) = μ(A) for every g ∈ G and every Borel subset A of X](goal).

**In the paper.** The paper proves the special case where G is first countable and its finite-order elements are dense, by averaging over finite subgroups.

**Why it is reusable.** The classical theorem applies to arbitrary abelian topological groups and removes both additional restrictions in the paper’s lemma.

**In your other papers.** first time — no other paper of yours states it.

**Closest existing results.**
  - Produces a finitely additive invariant probability from a Følner filter; it does not supply a regular Borel probability for every compact continuous action. (Mathlib: IsFoelner.amenable)
  - Regularizes an existing finite measure while preserving continuous integrals; it does not construct an invariant measure. (Mathlib: MeasureTheory.Measure.exists_regular_eq_of_compactSpace)

**Where it attaches.** it uses no result of your toolkit yet — it would start a new topic or sit beside related results.

**If accepted.** Built in general form — the statement above — in your toolkit; the paper's result stays in the paper as a corollary of it. Its Lean is stated over the paper's own setting — objects defined for this paper — so it cannot move as is.

**Independent check.** agrees — Valid classical generalization removing first countability and dense torsion; Foundations/Topology fits. No duplicate found. Supported by [Fremlin](https://www1.essex.ac.uk/maths/people/fremlin/chap44.pdf).

<details><summary>Lean details</summary>

- Name in the toolkit: `Toolkit.Foundations.Topology.exists_invariant_probability_of_commutative` in `Toolkit/Foundations/Topology/Amenability.lean` (Foundations) — a new module: Existence of invariant probability measures for continuous actions of abelian topological groups.
- Proved in the paper as `Papers.NiemiecUniversalGroups260925151v1.amenable_of_denseFiniteOrder`
- Lean statement (the paper's instance):

  ```lean
  ∀ (G : Type u) [inst : AddCommGroup G] [inst_1 : TopologicalSpace G] [IsTopologicalAddGroup G] [FirstCountableTopology G], Dense {g | IsOfFinAddOrder g} → Papers.NiemiecUniversalGroups260925151v1.Amenable G
  ```

- Moves with it (the helper lemmas proving it and the definitions it needs): `Papers.NiemiecUniversalGroups260925151v1.InvariantActionMeasure`, `Papers.NiemiecUniversalGroups260925151v1.Amenable`, `Papers.NiemiecUniversalGroups260925151v1.finiteSubgroup_invariantProbability`
- What ties it to the paper: `InvariantActionMeasure` is the paper's aux_InvariantActionMeasure; `Amenable` is the paper's aux_Amenable

</details>

```decision
decision: pending
```

## b-boundednormvalue-homeomorph · Bounded truncation preserves metric topology

**Goes to.** Foundations › Topology — Textbook bounded-metric construction, statable entirely with Mathlib metric spaces and homeomorphisms.

*One of the paper's own results (boundedNormValue_homeomorph): its general form would be built in your toolkit and the paper's result re-proved from it — accept, decline or defer.*

**Reference.** Munkres, Topology, second edition, Theorem 20.1; arbitrary positive truncation levels follow by rescaling. [Source](https://library.uoh.edu.iq/admin/ebooks/75976-munkres---topology-2nd-ed.pdf)

**Content.**

> Let (X, d) be a metric space, and let c be a real number [with c > 0](hyp:hc). Then [d_c(x, y) = min{c, d(x, y)} is a metric on X, and the identity map is a homeomorphism between (X, d) and (X, d_c)](goal).

**In the paper.** The paper proves the case c = 1 for the translation-invariant metric of a normed abelian group.

**Why it is reusable.** Munkres’s standard bounded-metric theorem allows metric bounds to be imposed without changing topological arguments.

**In your other papers.** first time — no other paper of yours states it.

**Closest existing results.**
  - Describes neighborhoods for an existing metric; it does not construct the truncated metric or identify the two topologies. (Mathlib: Metric.nhds_basis_ball)
  - Supplies a criterion for uniform continuity, without establishing it for the identity between these two metrics. (Mathlib: Metric.uniformContinuous_iff)

**Where it attaches.** it uses no result of your toolkit yet — it would start a new topic or sit beside related results.

**If accepted.** Built in general form — the statement above — in your toolkit; the paper's result stays in the paper as a corollary of it. Its Lean is stated over the paper's own setting — objects defined for this paper — so it cannot move as is.

**Independent check.** agrees — Correct for every positive truncation level; the Lean homeomorphism is its c = 1 special case. Foundations/Topology fits; no duplicate found.

<details><summary>Lean details</summary>

- Name in the toolkit: `Toolkit.Foundations.Topology.exists_homeomorph_min_dist` in `Toolkit/Foundations/Topology/MetricTruncation.lean` (Foundations) — a new module: Truncation of metric distances and preservation of the induced topology.
- Proved in the paper as `Papers.NiemiecUniversalGroups260925151v1.boundedNormValue_homeomorph`
- Lean statement (the paper's instance):

  ```lean
  ∀ (A : Type u) [inst : NormedAddCommGroup A], ∃ e, ∀ (x : A), e x = x
  ```

- Moves with it (the helper lemmas proving it and the definitions it needs): `Papers.NiemiecUniversalGroups260925151v1.WithValue`, `Papers.NiemiecUniversalGroups260925151v1.instNormedAddCommGroupWithValue`, `Papers.NiemiecUniversalGroups260925151v1.truncateValue`, `Papers.NiemiecUniversalGroups260925151v1.instAddCommGroupWithValue`, `Papers.NiemiecUniversalGroups260925151v1.valueMetric_dist`, `Papers.NiemiecUniversalGroups260925151v1.truncateValue_uniformContinuous`, `Papers.NiemiecUniversalGroups260925151v1.truncateValue_uniformContinuous_inv`
- What ties it to the paper: `WithValue` is the paper's aux_WithValue; `instNormedAddCommGroupWithValue` is a definition made for this paper; `truncateValue` is a definition made for this paper; `instAddCommGroupWithValue` is a definition made for this paper

</details>

```decision
decision: pending
```

## b-concentrationfunction-le-of-pushforward-dist-le · Concentration under Lipschitz maps

**Goes to.** Foundations › Probability › Concentration — Standard concentration comparison, expressible using Mathlib measures, metric thickenings and suprema.

**Reference.** Jiménez, Naszódi and Villa, Push forward measures and concentration phenomena, Proposition 2.1. [Source](https://arxiv.org/pdf/1112.4765)

**Content.**

> Let X and Y be metric spaces with Borel probability measures ν and μ. Suppose [f : X → Y is measurable](hyp:hf), [μ is the distribution obtained by applying f to ν](hyp:hmap), [D > 0](hyp:hD), and [d(f(x), f(y)) ≤ D d(x, y) for all x, y ∈ X](hyp:hdist). For a probability measure ρ, define α_ρ(t) as the supremum of 1 − ρ(Aᵗ) over Borel sets A with ρ(A) ≥ 1/2, where Aᵗ consists of points within distance strictly less than t of A. For [ε > 0](hyp:hε), [α_μ(ε) ≤ α_ν(ε/D)](goal).

**In the paper.** The proved comparison uses the paper’s concentration-function definition and is applied to images of finite Hamming powers.

**Why it is reusable.** A standard proposition transferring any concentration bound through a Lipschitz map, independently of the particular spaces or distributions.

**In your other papers.** first time — no other paper of yours states it.

**Closest existing results.**
  - Identifies pushforward probabilities with probabilities of inverse images; it does not compare concentration functions. (Mathlib: MeasureTheory.Measure.map_apply)
  - Characterizes the metric bound on f without drawing any probability conclusion. (Mathlib: lipschitzWith_iff_dist_le_mul)

**Where it attaches.** it uses no result of your toolkit yet — it would start a new topic or sit beside related results.

**If accepted.** Built in general form — the statement above — in your toolkit; the paper's result stays in the paper as a corollary of it. Its Lean is stated over the paper's own setting — objects defined for this paper — so it cannot move as is.

**Independent check.** agrees — Matches the Lean comparison at positive radii. Foundations/Probability/Concentration fits; no duplicate found. See [Proposition 2.1](https://arxiv.org/pdf/1112.4765).

<details><summary>Lean details</summary>

- Name in the toolkit: `Toolkit.Foundations.Probability.Concentration.concentrationFunction_le_of_lipschitz_pushforward` in `Toolkit/Foundations/Probability/Concentration/Lipschitz.lean` (Foundations) — a new module: Concentration functions and their comparison under Lipschitz pushforwards.
- Proved in the paper as `Papers.NiemiecUniversalGroups260925151v1.concentrationFunction_le_of_pushforward_dist_le`
- Lean statement (the paper's instance):

  ```lean
  ∀ {X : Type u_1} {Y : Type u_2} [inst : MetricSpace X] [inst_1 : MetricSpace Y] [inst_2 : MeasurableSpace X] [inst_3 : MeasurableSpace Y] [inst_4 : BorelSpace Y] (ν : MeasureTheory.Measure X) [inst_5 : MeasureTheory.IsProbabilityMeasure ν] [inst_6 : BorelSpace X] (μ : MeasureTheory.Measure Y) [inst_7 : MeasureTheory.IsProbabilityMeasure μ] (f : X → Y), Measurable f → MeasureTheory.Measure.map f ν = μ → ∀ (D : ℝ) (hD : 0 < D), (∀ (x y : X), dist (f x) (f y) ≤ D * dist x y) → ∀ (ε : NNReal), 0 < ε → Papers.NiemiecUniversalGroups260925151v1.concentrationFunction μ ε ≤ Papers.NiemiecUniversalGroups260925151v1.concentrationFunction ν ⟨↑ε / D, ⋯⟩
  ```

- Moves with it (the helper lemmas proving it and the definitions it needs): `Papers.NiemiecUniversalGroups260925151v1.openNeighborhood`, `Papers.NiemiecUniversalGroups260925151v1.concentrationFunction`, `Papers.NiemiecUniversalGroups260925151v1.openNeighborhood_eq_thickening`, `Papers.NiemiecUniversalGroups260925151v1.isOpen_openNeighborhood`, `Papers.NiemiecUniversalGroups260925151v1.openNeighborhood_preimage_of_dist_le`, `Papers.NiemiecUniversalGroups260925151v1.measureReal_openNeighborhood_preimage_le`
- What ties it to the paper: `openNeighborhood` is a definition made for this paper; `concentrationFunction` is a definition made for this paper

</details>

```decision
decision: pending
```

## b-finite-finsupp-relativeextension · Extending finite embeddings by characters

**Goes to.** Tricks › Algebra — Judgement: a general character-based technique for extending prescribed finite embeddings into countable direct sums. (The dependency graph reads it as Foundations-shaped: it leans on Mathlib alone.)

**First sighting.** A technique seen in one paper only; deferring it keeps it on record, and it returns when another of your papers proves the same pattern.

**Reference.** new, from niemiec_universal_groups_2609_25151v1 §3

**Content.**

> Let B be a finite abelian group, D an abelian group, and j : D → ℚ/ℤ a homomorphism into the additive group of rational numbers modulo integers. Suppose [j is injective](hyp:hj), and [every homomorphism χ : B → ℚ/ℤ has the form j ∘ ψ for some homomorphism ψ : B → D](hyp:hlift). Let A be a subgroup of B, and let [f : A → ⊕ₙ∈ℕ D be an injective homomorphism, where the direct sum consists of finitely supported sequences in D](hyp:hf). Then [there exists an injective homomorphism g : B → ⊕ₙ∈ℕ D satisfying g(a) = f(a) for every a ∈ A](goal).

**In the paper.** The paper uses this extension mechanism for countable direct sums of ℚ/ℤ and of finite cyclic groups.

**Why it is reusable.** Combines coordinate extension with extra characters separating the quotient, a reusable method for finite embedding problems; no recurrence is established, so this is offered for the record.

**In your other papers.** first time — no other paper of yours states it.

**Closest existing results.**
  - Extends homomorphisms into an injective abelian group, without ensuring injectivity of the extension into the specified direct sum. (Mathlib: Module.Baer.extension_property_addMonoidHom)
  - Separates an individual nonzero element by a character; it does not assemble an injective extension agreeing with a prescribed subgroup embedding. (Mathlib: CharacterModule.exists_character_apply_ne_zero_of_ne_zero)

**Where it attaches.** it uses no result of your toolkit yet — it would start a new topic or sit beside related results.

**If accepted.** Moves as is into your toolkit, with the helper lemmas proving it; the paper then uses it from there. (`generalize_first` builds a general form instead.)

**Independent check.** agrees — Matches exactly: the source uses AddCircle (1 : ℚ), hence ℚ/ℤ. Tricks/Algebra fits this reusable extension argument despite the Foundations signal. No duplicate found.

<details><summary>Lean details</summary>

- Name in the toolkit: `Toolkit.Tricks.Algebra.exists_injective_extension_finsupp_of_character_lift` in `Toolkit/Tricks/Algebra/FiniteCharacterExtension.lean` (Tricks) — a new module: Relative embeddings of finite abelian groups into countable direct sums using rational-circle characters.
- Proved in the paper as `Papers.NiemiecUniversalGroups260925151v1.finite_finsupp_relativeExtension`
- Lean statement (the paper's instance):

  ```lean
  ∀ {B : Type u_1} {D : Type u_2} [inst : AddCommGroup B] [Finite B] [inst_2 : AddCommGroup D] (j : D →+ AddCircle 1), Function.Injective ⇑j → (∀ (χ : B →+ AddCircle 1), ∃ ψ, j.comp ψ = χ) → ∀ (A : AddSubgroup B) (f : ↥A →+ ℕ →₀ D), Function.Injective ⇑f → ∃ g, Function.Injective ⇑g ∧ ∀ (a : ↥A), g ↑a = f a
  ```

- Moves with it (the helper lemmas proving it and the definitions it needs): nothing else

</details>

```decision
decision: pending
```

## b-generators-residual-of-dyadicroots · Comeager generators from controlled dyadic roots

**Goes to.** Tricks › Topology — Judgement: a general root-perturbation technique for proving generic generation in normed abelian groups. (The dependency graph reads it as Foundations-shaped: it leans on Mathlib alone.)

*One of the paper's own results (generators_residual_of_dyadicRoots): its general form would be built in your toolkit and the paper's result re-proved from it — accept, decline or defer.*

**First sighting.** A technique seen in one paper only; deferring it keeps it on record, and it returns when another of your papers proves the same pattern.

**Reference.** new, from niemiec_universal_groups_2609_25151v1 §5

**Content.**

> Let G be a normed abelian group with a countable topological basis. Suppose [the elements of finite order are dense in G](hyp:hd), and [for every integer n ≥ 0 and every finite-order element a, there exists t ∈ G with 2ⁿt = a and ‖t‖ = ‖a‖/2ⁿ](hyp:hroots). Then [the set of x ∈ G for which {mx : m ∈ ℤ} is dense in G is comeager](goal).

**In the paper.** The paper expresses the generator set through its own predicate and applies the criterion to its universal valued groups with exponent parameter zero.

**Why it is reusable.** The same small-root perturbation can prove generic generation whenever dense torsion and norm-controlled roots are available; no recurrence is established, so this is offered for the record.

**In your other papers.** first time — no other paper of yours states it.

**Closest existing results.**
  - Shows that an established dense open set is residual; it does not prove density of elements whose multiples enter a prescribed open set. (Mathlib: residual_of_dense_open)
  - Characterizes residual sets abstractly, without the algebraic perturbation argument supplied by dyadic roots. (Mathlib: mem_residual_iff)

**Where it attaches.** it uses no result of your toolkit yet — it would start a new topic or sit beside related results.

**If accepted.** Built in general form — the statement above — in your toolkit; the paper's result stays in the paper as a corollary of it. Its Lean is stated over the paper's own setting — objects defined for this paper — so it cannot move as is.

**Independent check.** agrees — Correctly expands the generator predicate and residual conclusion; completeness is unnecessary. Tricks/Topology fits the root-perturbation argument despite the Foundations signal. No duplicate found.

<details><summary>Lean details</summary>

- Name in the toolkit: `Toolkit.Tricks.Topology.residual_generators_of_dyadic_roots` in `Toolkit/Tricks/Topology/DyadicGenerators.lean` (Tricks) — a new module: Baire category criteria for topological generation using small roots of torsion elements.
- Proved in the paper as `Papers.NiemiecUniversalGroups260925151v1.generators_residual_of_dyadicRoots`
- Lean statement (the paper's instance):

  ```lean
  ∀ {G : Type u_1} [inst : NormedAddCommGroup G] [SecondCountableTopology G], Dense {x | IsOfFinAddOrder x} → (∀ (n : ℕ) (a : G), IsOfFinAddOrder a → ∃ t, 2 ^ n • t = a ∧ ‖t‖ = ‖a‖ / 2 ^ n) → Papers.NiemiecUniversalGroups260925151v1.topologicalGenerators G ∈ residual G
  ```

- Moves with it (the helper lemmas proving it and the definitions it needs): `Papers.NiemiecUniversalGroups260925151v1.topologicalGenerators`, `Papers.NiemiecUniversalGroups260925151v1.dense_integerMultiple_hits_of_dyadicRoots`
- What ties it to the paper: `topologicalGenerators` is a definition made for this paper; `dense_integerMultiple_hits_of_dyadicRoots` is the paper's dense_integerMultiple_hits_of_dyadicRoots

</details>

```decision
decision: pending
```

## b-invariantvalues-polish · Polish spaces of invariant group norms

**Goes to.** Foundations › Topology — Standard Polish parameter-space fact, expressible with Mathlib group norms and the topology induced from ℝᴳ.

**Reference.** Melleray and Tsankov, Generic representations of abelian groups and extreme amenability, §3, closing remark; a fixed upper bound gives a closed subspace. [Source](https://math.univ-lyon1.fr/~melleray/ext-amenability.pdf)

**Content.**

> Let G be an abelian group [with countably many elements](hyp:hcount), and let c be an extended nonnegative real number [with c > 0](hyp:hc). A group norm is a function p : G → ℝ with p(x) ≥ 0, p(x) = 0 exactly when x = 0, p(−x) = p(x), and p(x + y) ≤ p(x) + p(y). Then [the space of group norms satisfying p(x) ≤ c for every x ∈ G, equipped with pointwise convergence, is separable and admits a complete compatible metric](goal).

**In the paper.** The paper proves the cases c = 1 and c = ∞ using its diameter-indexed space of invariant values.

**Why it is reusable.** Provides the standard parameter space needed for Baire category arguments about generic invariant metrics on any countable abelian group.

**In your other papers.** first time — no other paper of yours states it.

**Closest existing results.**
  - Transfers Polishness along an established closed embedding; it does not construct the required embedding of group norms. (Mathlib: Topology.IsClosedEmbedding.polishSpace)
  - Handles a closed restriction of an already Polish space, but does not establish Polishness of the space of positive definite group norms. (Mathlib: IsClosed.polishSpace)

**Where it attaches.** it uses no result of your toolkit yet — it would start a new topic or sit beside related results.

**If accepted.** Built in general form — the statement above — in your toolkit; the paper's result stays in the paper as a corollary of it. Its Lean is stated over the paper's own setting — objects defined for this paper — so it cannot move as is.

**Independent check.** agrees — Valid Polish parameter-space statement. Choosing c = 1 or ∞ covers every Lean parameter, since only r = 1 imposes a bound. Foundations/Topology fits; no duplicate found.

<details><summary>Lean details</summary>

- Name in the toolkit: `Toolkit.Foundations.Topology.polishSpace_bounded_addGroupNorm` in `Toolkit/Foundations/Topology/InvariantMetrics.lean` (Foundations) — a new module: Pointwise parameter spaces of group norms and invariant metrics on countable abelian groups.
- Proved in the paper as `Papers.NiemiecUniversalGroups260925151v1.invariantValues_polish`
- Lean statement (the paper's instance):

  ```lean
  ∀ (G : Type u) [inst : AddCommGroup G] (r : ENNReal) [Countable G], PolishSpace (Papers.NiemiecUniversalGroups260925151v1.invariantValues G r)
  ```

- Moves with it (the helper lemmas proving it and the definitions it needs): `Papers.NiemiecUniversalGroups260925151v1.invariantValues`, `Papers.NiemiecUniversalGroups260925151v1.invariantValueTopology`, `Papers.NiemiecUniversalGroups260925151v1.instTopologicalSpaceInvariantValues`
- What ties it to the paper: `invariantValues` is a definition made for this paper; `invariantValueTopology` is a definition made for this paper; `instTopologicalSpaceInvariantValues` is a definition made for this paper

</details>

```decision
decision: pending
```

## Not proposed

- `ext`: not selected: the curator chose the paper's main reusable results from its index
- `ext_iff`: not selected: the curator chose the paper's main reusable results from its index
- `admissibleValues_codeValues`: not selected: the curator chose the paper's main reusable results from its index
- `approximateExtensionProperty_of_codedTests`: not selected: the curator chose the paper's main reusable results from its index
- `approximateExtensionProperty_transport`: not selected: the curator chose the paper's main reusable results from its index
- `averagedPowerNorm_apply`: not selected: the curator chose the paper's main reusable results from its index
- `averagedPowerNorm_bounded`: not selected: the curator chose the paper's main reusable results from its index
- `averagedPowerNorm_diagonal`: not selected: the curator chose the paper's main reusable results from its index
- `averagedPowerNorm_diagonal_isometry`: not selected: the curator chose the paper's main reusable results from its index
- `averagedPowerNorm_hamming_bound`: not selected: the curator chose the paper's main reusable results from its index
- `averagedPowerNorm_inValuedClass`: not selected: the curator chose the paper's main reusable results from its index
- `averagedPowerNorm_realization_dist`: not selected: the curator chose the paper's main reusable results from its index
- `averagedPower_finite_subgroup_realization`: not selected: the curator chose the paper's main reusable results from its index
- `averagedPower_isometric_realization`: not selected: the curator chose the paper's main reusable results from its index
- `booleanPoint_finite_union`: not selected: the curator chose the paper's main reusable results from its index
- `booleanPoint_le`: not selected: the curator chose the paper's main reusable results from its index
- `booleanStepSupport_spec`: not selected: the curator chose the paper's main reusable results from its index
- `booleanStepValue_add`: not selected: the curator chose the paper's main reusable results from its index
- `booleanStepValue_neg`: not selected: the curator chose the paper's main reusable results from its index
- `booleanStepValue_zero`: not selected: the curator chose the paper's main reusable results from its index
- `booleanSteps_countable`: not selected: the curator chose the paper's main reusable results from its index
- `booleanSteps_finite_partition`: not selected: the curator chose the paper's main reusable results from its index
- `booleanSteps_support_exists`: not selected: the curator chose the paper's main reusable results from its index
- `codeValues_add_mem`: not selected: the curator chose the paper's main reusable results from its index
- `codeValues_countable`: not selected: the curator chose the paper's main reusable results from its index
- `codeValues_dense`: not selected: the curator chose the paper's main reusable results from its index
- `codeValues_zero_mem`: not selected: the curator chose the paper's main reusable results from its index
- `codedEmbeddingConditions_almostIsometry`: not selected: the curator chose the paper's main reusable results from its index
- `codedEmbeddingConditions_mono`: not selected: the curator chose the paper's main reusable results from its index
- `codedEmbeddingConditions_of_exact`: not selected: the curator chose the paper's main reusable results from its index
- `codedExtensionParameters_of_isometry`: not selected: the curator chose the paper's main reusable results from its index
- `codedExtensionTest_finiteAgreement`: not selected: the curator chose the paper's main reusable results from its index
- `codedExtensionTest_of_finite_realization`: not selected: the curator chose the paper's main reusable results from its index
- `codedTests_imply_niemiecCompletion_base`: not selected: the curator chose the paper's main reusable results from its index
- `concentrationFunction_range`: not selected: the curator chose the paper's main reusable results from its index
- `constantExtensionValue_apply_subgroup`: not selected: the curator chose the paper's main reusable results from its index
- `constantExtensionValue_le`: not selected: the curator chose the paper's main reusable results from its index
- `constantStep_add`: not selected: the curator chose the paper's main reusable results from its index
- `constantStep_mem`: not selected: the curator chose the paper's main reusable results from its index
- `constantStep_support`: not selected: the curator chose the paper's main reusable results from its index
- `constantStep_zero`: not selected: the curator chose the paper's main reusable results from its index
- `continuous_evaluateCode`: not selected: the curator chose the paper's main reusable results from its index
- `continuous_pullInvariantValue`: not selected: the curator chose the paper's main reusable results from its index
- `continuous_valueEvaluation`: not selected: the curator chose the paper's main reusable results from its index
- `continuous_valueForgetBound`: not selected: the curator chose the paper's main reusable results from its index
- `continuous_valueTruncate`: not selected: the curator chose the paper's main reusable results from its index
- `countableTorsion_inValuedClass`: not selected: the curator chose the paper's main reusable results from its index
- `countable_finiteCodedTestData`: not selected: the curator chose the paper's main reusable results from its index
- `countable_standardCodedTestData`: not selected: the curator chose the paper's main reusable results from its index
- `dense_codedExtensionTest`: not selected: the curator chose the paper's main reusable results from its index
- `dense_integerMultiple_hits_of_dyadicRoots`: not selected: the curator chose the paper's main reusable results from its index
- `dense_invariantValues_of_finiteAgreement`: not selected: the curator chose the paper's main reusable results from its index
- `dense_residual_standardCodedGenericValues`: not selected: the curator chose the paper's main reusable results from its index
- `descendValuedAmalgam`: not selected: the curator chose the paper's main reusable results from its index
- `evaluateCode_add`: not selected: the curator chose the paper's main reusable results from its index
- `evaluateCode_eq_of_agree`: not selected: the curator chose the paper's main reusable results from its index
- `evaluateCode_nonneg`: not selected: the curator chose the paper's main reusable results from its index
- `evaluateCode_pos_iff`: not selected: the curator chose the paper's main reusable results from its index
- `exactHalves`: not selected: the curator chose the paper's main reusable results from its index
- `exactHalvesAnchor`: not selected: the curator chose the paper's main reusable results from its index
- `exists_finite_levy_chain`: not selected: the curator chose the paper's main reusable results from its index
- `exists_finite_levy_enlargement`: not selected: the curator chose the paper's main reusable results from its index
- `exists_finite_levy_step`: not selected: the curator chose the paper's main reusable results from its index
- `exists_levy_power_dimension`: not selected: the curator chose the paper's main reusable results from its index
- `extremelyAmenableCompletion_pullInvariantValue`: not selected: the curator chose the paper's main reusable results from its index
- `extremelyAmenable_of_surjective`: not selected: the curator chose the paper's main reusable results from its index
- `extremelyAmenable_surjective_transport`: not selected: the curator chose the paper's main reusable results from its index
- `extremelyAmenable_truncateValue`: not selected: the curator chose the paper's main reusable results from its index
- `finiteExponent_classOZero`: not selected: the curator chose the paper's main reusable results from its index
- `finiteSubgroupValue_extension`: not selected: the curator chose the paper's main reusable results from its index
- `finiteSubgroup_invariantProbability`: not selected: the curator chose the paper's main reusable results from its index
- `finiteUniform_hamming_gaussian`: not selected: the curator chose the paper's main reusable results from its index
- `finiteUniform_isAddHaarMeasure`: not selected: the curator chose the paper's main reusable results from its index
- `finiteUniform_map_equiv`: not selected: the curator chose the paper's main reusable results from its index
- `finiteValue_classOZero`: not selected: the curator chose the paper's main reusable results from its index
- `finiteValue_inClassZero`: not selected: the curator chose the paper's main reusable results from its index
- `finite_addCommGroup_structures`: not selected: the curator chose the paper's main reusable results from its index
- `finite_adjoin_finiteOrder`: not selected: the curator chose the paper's main reusable results from its index
- `finite_inValuedClass`: not selected: the curator chose the paper's main reusable results from its index
- `finite_isometric_amalgam`: not selected: the curator chose the paper's main reusable results from its index
- `finite_isometric_extension`: not selected: the curator chose the paper's main reusable results from its index
- `finite_value_positive_bound`: not selected: the curator chose the paper's main reusable results from its index
- `finsupp_isAddTorsion`: not selected: the curator chose the paper's main reusable results from its index
- `gammaExponentHypotheses`: not selected: the curator chose the paper's main reusable results from its index
- `gammaExponentHypothesesAnchor`: not selected: the curator chose the paper's main reusable results from its index
- `gamma_annihilates`: not selected: the curator chose the paper's main reusable results from its index
- `gamma_boundedExponent`: not selected: the curator chose the paper's main reusable results from its index
- `gamma_countable`: not selected: the curator chose the paper's main reusable results from its index
- `gamma_finiteValue_extension`: not selected: the curator chose the paper's main reusable results from its index
- `gamma_isAddTorsion`: not selected: the curator chose the paper's main reusable results from its index
- `gamma_locallyFinite`: not selected: the curator chose the paper's main reusable results from its index
- `gamma_relativeExtension`: not selected: the curator chose the paper's main reusable results from its index
- `gamma_unboundedExponent`: not selected: the curator chose the paper's main reusable results from its index
- `halfExtensionNorm_even`: not selected: the curator chose the paper's main reusable results from its index
- `halfExtensionNorm_generator`: not selected: the curator chose the paper's main reusable results from its index
- `halfExtension_bounded_value`: not selected: the curator chose the paper's main reusable results from its index
- `halfExtension_mk_add`: not selected: the curator chose the paper's main reusable results from its index
- `halfExtension_mk_neg`: not selected: the curator chose the paper's main reusable results from its index
- `halfExtension_zero`: not selected: the curator chose the paper's main reusable results from its index
- `halfGenerator_double`: not selected: the curator chose the paper's main reusable results from its index
- `halfWordValue_add`: not selected: the curator chose the paper's main reusable results from its index
- `halfWordValue_add_even_odd`: not selected: the curator chose the paper's main reusable results from its index
- `halfWordValue_add_odd_odd`: not selected: the curator chose the paper's main reusable results from its index
- `halfWordValue_neg`: not selected: the curator chose the paper's main reusable results from its index
- `halfWordValue_nonneg`: not selected: the curator chose the paper's main reusable results from its index
- `hammingPower_borelSpace`: not selected: the curator chose the paper's main reusable results from its index
- `hamming_pushforward_gaussian_bound`: not selected: the curator chose the paper's main reusable results from its index
- `hamming_uniform_productLaw`: not selected: the curator chose the paper's main reusable results from its index
- `inValuedClass_transport`: not selected: the curator chose the paper's main reusable results from its index
- `invariantValues_nonempty`: not selected: the curator chose the paper's main reusable results from its index
- `isClosed_codedExtensionParameters`: not selected: the curator chose the paper's main reusable results from its index
- `isOpen_codedEmbeddingConditions`: not selected: the curator chose the paper's main reusable results from its index
- `isOpen_codedExtensionTest`: not selected: the curator chose the paper's main reusable results from its index
- `isOpen_openNeighborhood`: not selected: the curator chose the paper's main reusable results from its index
- `isometricCompletion_of_codedTests`: not selected: the curator chose the paper's main reusable results from its index
- `isometry_of_preservesGroupValue`: not selected: the curator chose the paper's main reusable results from its index
- `levySequence_of_concentration_tendsto_zero`: not selected: the curator chose the paper's main reusable results from its index
- `levySequence_of_gaussian_bound`: not selected: the curator chose the paper's main reusable results from its index
- `levySequence_of_hamming_realizations`: not selected: the curator chose the paper's main reusable results from its index
- `measureReal_openNeighborhood_preimage_le`: not selected: the curator chose the paper's main reusable results from its index
- `neighborhood_deficit_le_concentrationFunction`: not selected: the curator chose the paper's main reusable results from its index
- `normalizedHamming_axioms`: not selected: the curator chose the paper's main reusable results from its index
- `openNeighborhood_eq_thickening`: not selected: the curator chose the paper's main reusable results from its index
- `openNeighborhood_preimage_of_dist_le`: not selected: the curator chose the paper's main reusable results from its index
- `pruferMultiplicity_zero_or_top_of_prodEquiv`: not selected: the curator chose the paper's main reusable results from its index
- `qValued_codeValues`: not selected: the curator chose the paper's main reusable results from its index
- `rationalCircle_character_lift_zmod`: not selected: the curator chose the paper's main reusable results from its index
- `small_of_inValuedClass`: not selected: the curator chose the paper's main reusable results from its index
- `submeasureConstantMap_closedEmbedding`: not selected: the curator chose the paper's main reusable results from its index
- `submeasureConstantMap_norm`: not selected: the curator chose the paper's main reusable results from its index
- `submeasureGroup_complete_separable`: not selected: the curator chose the paper's main reusable results from its index
- `submeasureGroup_exponent`: not selected: the curator chose the paper's main reusable results from its index
- `tendsto_levy_gaussian`: not selected: the curator chose the paper's main reusable results from its index
- `torsionLayer_mem_equiv`: not selected: the curator chose the paper's main reusable results from its index
- `torsionLayer_mem_iff`: not selected: the curator chose the paper's main reusable results from its index
- `torsionLayer_mem_prod`: not selected: the curator chose the paper's main reusable results from its index
- `torsion_classOZero`: not selected: the curator chose the paper's main reusable results from its index
- `transportedGroupValue_isometry`: not selected: the curator chose the paper's main reusable results from its index
- `truncateValue_apply`: not selected: the curator chose the paper's main reusable results from its index
- `truncateValue_uniformContinuous`: not selected: the curator chose the paper's main reusable results from its index
- `truncateValue_uniformContinuous_inv`: not selected: the curator chose the paper's main reusable results from its index
- `universalFamily_annihilates`: not selected: the curator chose the paper's main reusable results from its index
- `universalFamily_denseFiniteOrder`: not selected: the curator chose the paper's main reusable results from its index
- `validCodes_of_qValued`: not selected: the curator chose the paper's main reusable results from its index
- `validCodes_reindex`: not selected: the curator chose the paper's main reusable results from its index
- `valueMetric_dist`: not selected: the curator chose the paper's main reusable results from its index
- `valueTruncate_forget`: not selected: the curator chose the paper's main reusable results from its index
- `value_preserving_of_isometry`: not selected: the curator chose the paper's main reusable results from its index
- `valuedAmalgamation_universe_down`: not selected: the curator chose the paper's main reusable results from its index
- `zmodRationalCircle_injective`: not selected: the curator chose the paper's main reusable results from its index
- `zmodRationalCircle_intCast`: not selected: the curator chose the paper's main reusable results from its index
