# Cited results from pedersen_fell_moore_ranks proposed for your toolkit

Created 2026-11-07T12:36:36.223Z. The paper relies on 1 cited result(s) it does not prove that could join your toolkit.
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

    paperformalizer propose pedersen_fell_moore_ranks --round A --apply --toolkit .

## Your toolkit now

- 20 result(s) in the toolkit (main results; helpers counted with them).
- 0 of your 1 verified paper(s) use the toolkit (0%).
- Used by nothing yet: instSchatten1Complete, instSchatten2Complete, instSchatten2InnerProduct, instSchatten2NormedSpace, palmer_theorem_9_1_39, powers_stormer_lemma_4_1.
- Stated twice: hsData = palmer_theorem_9_1_32; IsFiniteRank = IsHilbertSchmidt; Schatten1 = Schatten2 = TraceDuality.
- Gardening: HilbertSchmidtIdeal, hsData, instSchatten1Complete, instSchatten2Complete, instSchatten2InnerProduct, instSchatten2NormedAddGroup, instSchatten2NormedSpace, IsFiniteRank, IsHilbertSchmidt, IsTraceClass, palmer_theorem_9_1_32, palmer_theorem_9_1_35, palmer_theorem_9_1_39, powers_stormer_lemma_4_1, Schatten1, Schatten2, TraceClassIdeal, traceData, TraceDuality in Foundations build on other toolkit results, as Tricks usually do.

## a-lem-primitive-dual-fell-space · Topology of primitive spectra and Type I duals

**Goes to.** Tricks › Analysis › Normed — Meets the judgement bar as a general spectrum-topology bridge using C*-algebra domain vocabulary beyond the supplied Mathlib interfaces. (The dependency graph reads it as Foundations-shaped: it leans on Mathlib alone.)

**First sighting.** A technique seen in one paper only; deferring it keeps it on record, and it returns when another of your papers proves the same pattern.

**Reference.** M. Lupini, A new characterization of (pre)liminary C*-algebras, arXiv:2509.20980v1, §3.4 opening paragraph and Proposition 2.5(3)–(4); see Definition 3.2. [Source](https://arxiv.org/html/2509.20980v1#S3.SS4)

**Content.**

> Let A be a complex C*-algebra. If [A is separable](hyp:hsep), then [its primitive spectrum, the set of kernels of irreducible representations, is locally compact, second countable and T₀ in the Jacobson topology, whose closed sets consist of the primitive ideals containing a fixed closed two-sided ideal. Here local compactness means that each point has a basis of compact neighborhoods, and T₀ means that distinct points are distinguished by an open set. If A is additionally Type I, the canonical map from its unitary dual, the space of unitary equivalence classes of irreducible representations with the Jacobson topology, to its primitive spectrum, sending each representation class to its kernel, is a homeomorphism; consequently, its unitary dual has the same three topological properties](goal).

**In the paper.** The paper uses these general spectrum properties to apply its topological constructions to separable C*-algebras and their Type I duals.

**Why it is reusable.** Reusable in separable C*-algebra representation theory whenever topological arguments pass through primitive spectra; offered on judgement alone, with no confirmed recurrence. Building requires substantial primitive-spectrum and representation infrastructure.

**In your other papers.** first time — no other paper of yours states it.

**Closest existing results.**
  - Identifies the character space of a commutative elemental algebra; it does not establish primitive-spectrum topology for arbitrary separable C*-algebras or identify Type I unitary duals. (Mathlib: StarAlgebra.elemental.characterSpaceHomeo)
  - Describes finite-rank operators, without constructing primitive spectra, their topology or the irreducible-kernel map. (Toolkit: Toolkit.Foundations.Operator.Schatten.IsFiniteRank)

**If accepted.** It is built in your toolkit from scratch (stated as above, proved and reviewed); the paper then uses it instead of assuming it.

**Independent check.** agrees — Matches the [cited source](https://arxiv.org/html/2509.20980v1), including its non-Hausdorff local compactness convention. No duplicate found. Despite the Foundations signal, Tricks is appropriate for the additional C*-representation vocabulary; Analysis/Normed is a suitable topic.

<details><summary>Lean details</summary>

- Name in the toolkit: `Toolkit.Tricks.Analysis.Normed.primitiveSpectrum_isFellSpace` in `Toolkit/Tricks/Analysis/Normed/PrimitiveSpectrum.lean` (Tricks) — a new module: Primitive-spectrum topology and its canonical identification with Type I unitary duals.
- Cited by the paper as `lem:primitive-dual-fell-space` (M.~Lupini, \emph{A new characterization of (pre)liminary {C*}-algebras}, 2025. \href{https://doi.org/10.48550/arXiv.2509.20980}{\path{doi:10.48550/arXiv.2509.20980}}, §3.4, opening paragraph; Proposition 2.5(3)–(4)); assumed until built

</details>

```decision
decision: defer
note: On 2026-11-11, the user chose to defer Round A and resume the paper proofs, preserving all 123 nodes and the existing source-axiom ledger.
```

## Not proposed

- `thm:robertson`: Previously deferred as isMoore_iff_exists_characteristic_finiteIndex_subgroup; no new recurrence or reuse evidence justifies reopening that decision.
- `thm:pahor`: Previously deferred as exists_homogeneous_c0Sum_of_typeI_compact_commutator; no new recurrence or reuse evidence is supplied.
- `thm:mu-char`: Previously deferred as upperMultiplicity_le_iff_exists_local_rank_bound; the source transcription clarifies the statement but supplies no new reuse evidence.
- `lem:blackadar-full-group-cstar-representation`: Previously deferred as fullGroupCStarAlgebra_representation_equiv; no new recurrence or reuse evidence warrants proposing the same correspondence again.
- `lem:blackadar-hereditary-generated`: Previously deferred as isLeast_hereditary_subalgebra_closure_star_mul; no new recurrence or reuse evidence is supplied.
- `lem:blackadar-hereditary-ideal-correspondence`: Previously deferred as hereditary_closedIdeal_orderIso; no new recurrence or reuse evidence justifies another proposal.
- `lem:murphy-hereditary-dual`: Previously deferred as hereditary_dual_primitive_homeomorphisms; no new recurrence or reuse evidence is supplied.
- `lem:murphy-hereditary-representation`: Previously deferred as hereditary_restriction_closed_irreducible; no new reuse evidence is supplied, and this restriction construction can accompany the hereditary-duality result.
- `lem:fell-homogeneous-local-form`: Previously deferred in its general form as homogeneousCStarAlgebra_exists_matrix_bundle; no new recurrence or reuse evidence warrants reopening it.
- `lem:blackadar-quotient-positive-lift`: Previously deferred in the stronger norm-preserving form exists_nonneg_preimage_norm_eq; the positive-factorization proof bridge does not supply new reuse evidence for another proposal.
- `lem:moore-type-i`: Previously deferred as irreducible_dimension_properties_iff_of_isOpen_finiteIndex; no new recurrence or reuse evidence is supplied.
- `lem:archbold-kaniuth-upper-multiplicity`: Previously deferred as upperMultiplicity_eq_inducedMultiplicity_of_isMoore; no new recurrence or reuse evidence justifies proposing it again.
