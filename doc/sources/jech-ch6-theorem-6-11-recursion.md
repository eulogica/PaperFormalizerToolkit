# Jech, Chapter 6, Theorem 6.11: well-founded recursion

**Update, December 2026.** Both forms of Jech's Theorem 6.11 are now theorems, not axioms. See [`doc/proved-source-results.md`](../proved-source-results.md) for the results that are proved and those that are still assumed. The rest of this file is an older record.

## Source

Thomas Jech, *Set Theory: The Third Millennium Edition, revised and expanded*, Springer, 2003, Chapter 6, Theorem 6.11, printed p. 68 (scanned PDF p. 73). Publisher record: https://doi.org/10.1007/3-540-44761-X.

The scanned theorem states: for a well-founded relation E on a set P and a function G on V × V, there is a unique function F on P such that F(x) = G(x, F↾ext_E(x)). The source notation ext_E(x) denotes the E-predecessors of x. Corazza’s §2 cites Jech’s 1978 Academic Press Set Theory for rank-pair recursion; the formalized theorem statement here is verified against the 2003 Springer edition. No theorem or page locator is asserted for the 1978 edition. The citation is for the 2003 Theorem 6.11 statement only.

## Toolkit translation

Toolkit.Foundations.SetTheory.JechRecursion.jech_ch6_theorem6_11 is the named source gate. Its second argument to G is the set-coded graph {(y,F(y)) : y∈P and E(y,x)}. The recursion equation and uniqueness are explicit in the Lean type. IsWellFoundedOn uses the equivalent minimal-subset formulation, with E(y,x) meaning y is a predecessor of x.

## Scope and blocker

This source gate formalizes the external class-function recursion interface. The Dixmier formalization needs the recursion graph to exist inside an arbitrary semantic ZFC model, which may be externally ill-founded. The gate does not imply that result. The current model-internal relation is only proved internally well-founded; the class operation must also be represented or definable in the model and the recursion graph shown to be model-coded. A model-relativization and amenability/definability bridge remains open.

The new gate is available in Toolkit.Foundations but is not imported or consumed by CorazzaForcing or any paper claim. It must remain unconsumed until that bridge is checked. Do not treat a Lean WellFounded proof over the external carrier as a substitute for the model-internal argument.
## Verification and index

The module and Foundations barrel compiled with lake build Toolkit.Foundations.SetTheory.JechRecursion Toolkit.Foundations (2733 jobs), and the complete Toolkit target then compiled with lake build Toolkit (2736 jobs). The toolkit_index executable refreshed doc/toolkit_index.json and included the JechRecursion module and jech_ch6_theorem6_11 declaration. A lean_verify audit reports the named source axiom itself as the sole non-standard dependency, with no source-scan warnings. The source axiom remains unconsumed by paper claims.
## Model-relative formula interface (2026-11-05; current location)

`Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion.jech_ch6_theorem6_11_model_relative` is a second typed interface to the same published Chapter 6, Theorem 6.11, not a second literature result. Its operation is a membership-language formula `operation : BoundedFormula Empty (n + 3)` with explicit carrier parameters `params : Fin n → M.Carrier`; the assignment order is `params`, node, predecessor-restriction code, output code. The totality and functionality assumptions use those same parameters and are interpreted in `M` for every pair of input carrier elements.

The remaining hypotheses give an M-coded relation on P and `IsInternallyWellFounded`, which quantifies over M-coded subsets. The conclusion is a unique graph element of M whose domain is exactly P and whose equation uses an M-coded set of exact E-predecessors and the corresponding graph restriction. No external well-foundedness of `M.Carrier` is assumed. This is a formalized source schema for the theorem inside a semantic ZFC model, conditional on the formula interpretation and in-model totality/functionality hypotheses; it is not a proof that Corazza's atomic Boolean step has such a formula or satisfies those hypotheses.

The two Jech declarations are alternative interfaces to one published result. The external Toolkit gate remains unconsumed; a paper certificate using an internal recursion should use only this model-relative interface. `lean_verify` reports `trust=custom`, with this declaration itself as the sole non-standard axiom and no source-scan warnings. The fresh combined build of the Toolkit Jech module, Foundations barrel, Papers model-relative helper, and Papers Helpers barrel passed (2741 jobs) on Lean 4.33.0.

The model-relative interface is in the Papers helper layer because its semantic model and formula definitions currently depend on paper-specific helpers. The generic external gate remains in Toolkit. The existing `Toolkit.Foundations.SetTheory.ModelInternalRecursion` module still publicly imports `Papers...Helpers.ForcingSemantics`, contrary to the intended Papers → Toolkit → base rule; that broader migration remains open, and this development is not described as clean Toolkit layering.

## Stage-value uniqueness checkpoint (2026-11-06)

After proving coherence for two arbitrary supplied closed stages, `Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanGlobalValue.atomicBooleanStageValueCode_exists` and `atomicBooleanStageValueCode_unique` give existence and uniqueness of the model-carrier output code for each fixed pair of internal names. Uniqueness identifies the model-coded pair-domain and exact dependency-relation sets by extensionality before applying uniqueness of stage graphs and overlap-value agreement. The imported `#print axioms` audit reports the same two nonstandard source gates as the stage theorem: the model-relative Jech §6 Theorem 6.11 interface and the Jech §6 Lemma 6.3 definable-rank gate. This adds no new literature result and does not duplicate either published proof.

The external unique code is not yet decoded as a `B × B` value, assembled into an all-pairs function, or shown to satisfy the atomic Boolean recursion equations. No M-coded graph on the proper class of all name pairs is claimed. Those obligations remain beyond this set-stage use of Jech recursion.

## External Boolean-pair selection checkpoint (FM-34, 2026-11-06)

The Papers helper `atomicBooleanValuationOfNames` selects an external `B × B` value for every pair of internally named objects. It is defined on subtype pairs of internal names by classical choice from the per-pair stage-code and decoder uniqueness results. Its specification says that encoding the two chosen Boolean elements yields exactly the Kuratowski pair at the selected stage recursion node. The decoder and uniqueness proof are standard-only; the choice layer consumes the existing model-relative Jech §6 Theorem 6.11 and Jech §6 Lemma 6.3 gates. These are applications of the named source gates, not Lean proofs of Jech's recursion theorem.

This external function is still not an M-coded graph for the proper class of all pairs, and its decoded atomic recursion equations are not yet proved. The derivation implements the atomic membership/equality recursion described in Corazza §2, pp. 27–28. Once the equations are formalized, flag the derived result for review as a possible replacement by a separately named, precisely quoted Corazza source result; do not count that result as consumed yet.
## Set-size scope and formula syntax checkpoint (2026-11-05)

Both Lean interfaces quantify over a set P. In the model-relative declaration, `P : M.1.Carrier`, so P is represented by one set of M. The full Boolean-name universe and the collection of all name pairs are proper classes; the current gate cannot be applied directly to all names. A faithful use must choose a rank-bounded set stage for each input and prove uniqueness/coherence between stages, or use a separately verified class-recursion result. The stage relation and coherence proof are still absent.

The existing Corazza fragments `membershipTermFormula` and `equalityImplicationFormula` have type `MembershipLanguage.Formula (Fin n)`, while the recursion gate takes `BoundedFormula Empty (n + 3)`. `NameRankFormula.asBounded` and the new Papers declarations `boundedFormulaAt_realizes` and `OperationFormulaRealizes_asOperationFormula` bridge these syntaxes with proved realization equivalences. That resolves syntax conversion only: there is still no combined atomic-step formula, default branch, or proof of totality/functionality for arbitrary predecessor-code inputs. The two Jech declarations remain interfaces to one result, and neither is consumed by a paper claim.

## One-step external-value bridge (FM-35, 2026-11-06)

The checked declaration `atomicBooleanValuationOfNames_oneStep` builds the term subsets and their supremum/infimum witnesses over one exact-dependency stage restriction. It identifies the selected value at the parent pair with `(leftInf ⊓ rightInf, membershipValue)` and proves that every exact child represented in that restriction has the graph entry encoded by the selected external valuation at that child. Its imported axiom audit adds no new source gate: it depends on the same model-relative Jech §6 Theorem 6.11 and Jech §6 Lemma 6.3 gates used to obtain coherent set-stage solutions.

The term predicates are still expressed against a coded restriction, rather than directly through the external valuation; this is therefore a one-step bridge, not yet a formal statement of the complete atomic equations. The local construction may reproduce part of Corazza §2, pp. 27–28. Preserve the replacement-review flag and do not treat it as a proof of Jech or as a new Jech source result.

## Atomic rank/dependency comparison (FM-62/63, 2026-11-14)

The installed `Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepLocality` proves that the atomic operation is invariant under restriction to its actual child reads and under changing the fallback at a genuine pair node. Its imported axiom audit reports only standard Lean axioms. `Papers.DixmierSpectra260926319v2.Helpers.HereditaryAtomicRankRecursion` then compares a broader rank recursion with the exact dependency recursion on a represented hereditary set-sized name domain. The Jech 6.3 definable-rank gate supplies containment of dependency edges; this model-relative Jech 6.11 gate supplies uniqueness of the resulting graph. The selected-value recognition theorem uses both gates, with no additional literature source.

The explicit Papers Helpers build passed (2,774 jobs), and all 13 imported FM-62/63 axiom checks passed. Exact statements, source boundaries, and SHA-256 hashes are recorded in `doc/sources/dixmier-atomic-rank-locality-fm63.md` and the linked audit ledgers. The comparison is still limited to hereditary set-sized stages. It does not yield an all-names graph or generic extension, and it does not clear F2.
