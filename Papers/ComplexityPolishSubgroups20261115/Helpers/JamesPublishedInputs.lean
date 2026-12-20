module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.JamesSourceAPI

/-!
# Exact published James inputs and their actual local consumers

These are paper-local source-axiom candidates from James, PNAS37(1951),174–177.
They may enter the run only with exact source/type and both provenance validators passing.
The space, its cyclic norm, completeness, coordinate evaluations and all conversion/dual
transport lemmas are implemented and proved in the imported modules.
No lp-sum, fourth-dual-of-lp, nuclear-seed or Borel-rank conclusion is a source axiom here.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open TopologicalSpace
open scoped Topology

noncomputable section

namespace Literature

open James

/-- James1951, Example p176 (basis definition on p174): the actual coordinate unit vectors
form a basis of the cyclic-norm null-sequence space. The positive indices are shifted by one.
This is a disclosed published-source input, not a definition of the sequence space. -/
axiom jamesCanonicalBasis :
  ∃ e : ℕ → JamesSpace,
    (∀ (n : ℕ) (k : ℕ+), sequence (e n) k = if (k : ℕ) = n + 1 then 1 else 0) ∧
    ∀ x : JamesSpace, Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        sequence x (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) • e n) Filter.atTop (𝓝 x)

/-- James1951, Example pp175–177: an abstract linear isometry of the actual space with its
actual second strong dual exists. This is not the canonical evaluation map. -/
axiom jamesAbstractBidualIsometry :
  Nonempty (JamesSpace ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ JamesSpace))

/-- James1951, Example p175: the actual canonical second-dual image is maximal proper.
Its closedness is proved locally from the constructed Banach structure, not assumed here. -/
axiom jamesCanonicalImageMaximal :
  IsCoatom (LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ JamesSpace).toLinearMap)

end Literature

namespace James

/-- The source's literal coordinate expansion supplies an actual library Schauder basis. -/
-- @node: helper:james-canonical-schauder-basis
def canonicalSchauderBasis : SchauderBasis ℝ JamesSpace :=
  (coordinate_basis_of_canonical_basis Literature.jamesCanonicalBasis).choose

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual first through fourth strong duals of J are separable. This local proof uses
the primal coordinate basis, the abstract bidual isometry and the checked Hahn–Banach bridge. -/
-- @node: helper:james-duals-separable
theorem james_duals_separable :
    SeparableSpace JamesSpace ∧ SeparableSpace (StrongDual ℝ JamesSpace) ∧
      SeparableSpace (StrongDual ℝ (StrongDual ℝ JamesSpace)) ∧
      SeparableSpace (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ JamesSpace))) ∧
      SeparableSpace (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ JamesSpace)))) :=
  james_duals_separable_of_coordinate_basis_and_bidual
    (coordinate_basis_of_canonical_basis Literature.jamesCanonicalBasis)
    Literature.jamesAbstractBidualIsometry

/-- Maximality gives the exact one-dimensional algebraic canonical-bidual defect. -/
-- @node: helper:james-canonical-quotient-finrank
theorem james_canonical_quotient_finrank :
    Module.finrank ℝ (StrongDual ℝ (StrongDual ℝ JamesSpace) ⧸
      LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ JamesSpace).toLinearMap) = 1 :=
  canonical_defect_finrank_of_maximal Literature.jamesCanonicalImageMaximal

/-- In particular the actual canonical-bidual quotient is finite dimensional. -/
-- @node: helper:james-canonical-quotient-finite
theorem james_canonical_quotient_finite :
    FiniteDimensional ℝ (StrongDual ℝ (StrongDual ℝ JamesSpace) ⧸
      LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ JamesSpace).toLinearMap) := by
  apply FiniteDimensional.of_finrank_pos
  rw [james_canonical_quotient_finrank]
  exact zero_lt_one

end James

set_option pp.explicit true in
#print Literature.jamesCanonicalBasis
set_option pp.explicit true in
#print Literature.jamesAbstractBidualIsometry
set_option pp.explicit true in
#print Literature.jamesCanonicalImageMaximal
#print axioms Literature.jamesCanonicalBasis
#print axioms Literature.jamesAbstractBidualIsometry
#print axioms Literature.jamesCanonicalImageMaximal
#print axioms James.canonicalSchauderBasis
#print axioms James.james_duals_separable
#print axioms James.james_canonical_quotient_finrank
#print axioms James.james_canonical_quotient_finite

end

end Papers.ComplexityPolishSubgroups20261115
