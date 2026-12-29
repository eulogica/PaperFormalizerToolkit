module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.C0SumRealization
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceCofinalBlocks
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SaintRaymondRecursiveCompactness

/-!
# Compact ranges of exact multiplicative class

J. Saint-Raymond (1976, Theorems 21 and 23 and Corollary 24, pp. 221–227) constructed compact
injections with ranges of every exact multiplicative class of successor rank. The conclusion is
proved here with other operators: the weighted sums, over null sequences, of copies of an operator
whose range has the exact additive class of the preceding rank. The recursive system of the source
is kept as the structure `SaintRaymondRealizations.PublishedRecursiveSystem`. No result of this file
uses it.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BanachRealizations BorelHierarchy FractionalOrdinal
open BidualImages CanonicalModels
open scoped ZeroAtInfty Ordinal

attribute [local instance] AdditiveHilbertRangeWitness.instNormedAddCommGroup
  AdditiveHilbertRangeWitness.instNormedSpace AdditiveHilbertRangeWitness.instCompleteSpace

/-- The exact compact multiplicative factor used in the Banach list. -/
-- @node: lem:saint-raymond-multiplicative-realizations
theorem saintRaymond_multiplicative_realizations (a : CountableOrdinal) :
    Nonempty (BanachRealizations.ExactMultiplicativeCompactFactor a.succ) := by
  obtain ⟨W, _⟩ := exists_norm_le_one_additiveHilbertRangeWitness a
  have : SeparableSpace RealSequenceHilbert := realSequenceHilbert_separable
  have : SeparableSpace (StrongBidual W.Domain) := W.separable_bidual
  have : SeparableSpace W.Domain := separableSpace_of_separable_bidual W.Domain
  have : SeparableSpace C₀(ℕ, W.Domain) := separableSpace_c0Target
  have : SeparableSpace C₀(ℕ, RealSequenceHilbert) := separableSpace_c0Target
  have hrank : successorRank a.succ.val = 1 + a.val + 2 := by
    rw [successorRank, CountableOrdinal.succ_val, ← add_assoc, add_assoc (1 + a.val),
      one_add_one_eq_two]
  have hclass := C0Sum.sumOperator_range_class W.operator a W.range_sigma W.range_not_pi W.injective
  rw [← hrank] at hclass
  exact ⟨{
    Target := C₀(ℕ, RealSequenceHilbert)
    witness := {
      Domain := C₀(ℕ, W.Domain)
      operator := C0Sum.sumOperator W.operator
      injective := C0Sum.sumOperator_injective W.operator W.injective
      compact := C0Sum.sumOperator_compact W.operator W.compact }
    pi := hclass.1
    not_sigma := hclass.2 }⟩

end Papers.ComplexityPolishSubgroups20261115

#print axioms Papers.ComplexityPolishSubgroups20261115.saintRaymond_multiplicative_realizations
