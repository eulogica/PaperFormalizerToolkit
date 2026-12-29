module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.JamesSecondDual
public import Papers.ComplexityPolishSubgroups20261115.Helpers.JamesSourceAPI

/-!
# The results on James's space that the paper uses

The basis, the isometry with the second dual and the codimension of the canonical image are proved
in the module `JamesSecondDual`.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open TopologicalSpace
open scoped Topology

noncomputable section

namespace Literature

open James

/-- James 1951, Example, p. 176 (basis as defined on p. 174): [the coordinate unit vectors form a
basis of James's space](goal). The positive indices are shifted by one. -/
theorem jamesCanonicalBasis :
  ∃ e : ℕ → JamesSpace,
    (∀ (n : ℕ) (k : ℕ+), sequence (e n) k = if (k : ℕ) = n + 1 then 1 else 0) ∧
    ∀ x : JamesSpace, Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        sequence x (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) • e n) Filter.atTop (𝓝 x) :=
  jamesCanonicalBasisStatement

/-- James 1951, Example, pp. 175–177: [there is a linear isometry of James's space onto its second
dual](goal). It is not the canonical map. -/
theorem jamesAbstractBidualIsometry :
    Nonempty (JamesSpace ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ JamesSpace)) :=
  jamesBidualIsometryStatement

/-- James 1951, Example, p. 175: [the canonical image of James's space in its second dual is a
maximal proper subspace](goal). -/
theorem jamesCanonicalImageMaximal :
    IsCoatom (LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ JamesSpace).toLinearMap) :=
  jamesCanonicalMaximalStatement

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
