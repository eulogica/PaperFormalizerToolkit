module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.DerivedSetsNormClosure
public import Papers.ComplexityPolishSubgroups20261115.Helpers.GeometricNuclearAdjointRange
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OstrovskiiDerivedOrderSource
public import Papers.ComplexityPolishSubgroups20261115.TRangeInverseAdjointCriterion

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set TopologicalSpace BorelHierarchy CanonicalModels BidualImages WeakStarDerivative
open scoped Ordinal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SeparableSpace E] [SeparableSpace (StrongDual ℝ E)]

/-- A strict adjacent pair of positive weak-star stages gives the two exact
ambient range bounds through the locally proved operator criterion. -/
theorem exists_nuclear_seed_of_adjacent_stages (Γ : Submodule ℝ (StrongDual ℝ E))
    (η : CountableOrdinal) (hη : 1 ≤ η.val)
    (hProper : transfinite (pMWeakSubspace Γ) η ≠ univ)
    (hFull : transfinite (pMWeakSubspace Γ) η.succ = univ) :
    ∃ T : E →L[ℝ] RealSequenceHilbert, Function.Injective T ∧ HasNuclearRepresentation T ∧
      IsPi RealSequenceHilbert (1 + η.val + 2) (range T) ∧
      ¬ IsPi RealSequenceHilbert (1 + η.val + 1) (range T) := by
  let : SeparableSpace RealSequenceHilbert := realSequenceHilbert_separable
  let : BanachTree.FrechetSpace RealSequenceHilbert := realBanachFrechet RealSequenceHilbert
  let : PolynormableSpace ℝ RealSequenceHilbert := LocallyConvexSpace.toPolynormableSpace
  let M := Γ.topologicalClosure
  have hΓ : MTotal Γ := total_of_weakStar_transfinite_eq_univ Γ η.succ hFull
  have hM : MTotal M := fun x hx ↦ hΓ x fun φ ↦ hx ⟨φ, Γ.le_topologicalClosure φ.property⟩
  obtain ⟨T, hNuclear, _, hClosure, hInjective⟩ :=
    exists_geometricNuclearOperator_transposeClosure M (Submodule.isClosed_topologicalClosure Γ)
  have hT := hInjective hM
  have hClosureΓ : closure (strongTransposeRange T : Set (StrongDual ℝ E)) =
      closure (Γ : Set (StrongDual ℝ E)) := hClosure.trans (Submodule.topologicalClosure_coe Γ)
  have hStages (δ : CountableOrdinal) (hδ : δ.val ≠ 0) :
      transfinite (adjointImage T) δ = transfinite (pMWeakSubspace Γ) δ := by
    rw [← pMWeakSubspace_strongTransposeRange]
    exact transfinite_weakification_eq_of_normClosure_eq hClosureΓ δ hδ
  have hη0 : η.val ≠ 0 := (zero_lt_one.trans_le hη).ne'
  have hSucc0 : η.succ.val ≠ 0 := by
    simpa only [CountableOrdinal.succ_val, ← Order.succ_eq_add_one] using
      ((zero_lt_one.trans_le hη).trans (Order.lt_succ η.val)).ne'
  refine ⟨T, hT, hNuclear, ?_, ?_⟩
  · have hPi := (range_inverse_adjoint_criterion.2 T hT η.succ).1.mpr
      ((hStages η.succ hSucc0).trans hFull)
    simpa only [CountableOrdinal.succ_val, add_assoc, one_add_one_eq_two] using hPi
  · intro hPi
    exact hProper ((hStages η hη0).symm.trans ((range_inverse_adjoint_criterion.2 T hT η).1.mp hPi))

end Papers.ComplexityPolishSubgroups20261115
