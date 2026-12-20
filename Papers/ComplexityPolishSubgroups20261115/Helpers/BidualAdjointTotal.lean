module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BidualAdjointKernel

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BidualImages

open CanonicalModels

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- Weakening the strong transpose range uses exactly the existing derived-set carrier. -/
theorem pMWeakSubspace_strongTransposeRange [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [T2Space F] [PolynormableSpace ℝ F] (R : E →L[ℝ] F) :
    pMWeakSubspace (strongTransposeRange R) = WeakStarDerivative.adjointImage R := by
  ext φ
  change (∃ ψ : StrongDual ℝ F, strongTranspose R ψ = WeakDual.toStrongDual φ) ↔
    ∃ ψ : StrongDual ℝ F, ψ.comp R = WeakDual.toStrongDual φ
  rfl

/-- The actual transpose range separates points exactly when the original map is injective. -/
theorem MTotal_strongTransposeRange_iff [SeparatingDual ℝ F] (R : E →L[ℝ] F) :
    MTotal (strongTransposeRange R) ↔ Function.Injective R := by
  constructor
  · intro hTotal x y hxy
    apply sub_eq_zero.mp
    apply hTotal
    intro φ
    obtain ⟨ψ, hψ⟩ := φ.property
    change strongTranspose R ψ = (φ : StrongDual ℝ E) at hψ
    rw [← hψ]
    change ψ (R (x - y)) = 0
    rw [map_sub, hxy, sub_self, map_zero]
  · intro hR x hx
    have hx0 : R x = 0 := by
      apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
      intro ψ
      exact hx ⟨strongTranspose R ψ, ⟨ψ, rfl⟩⟩
    exact hR (hx0.trans R.map_zero.symm)

end Papers.ComplexityPolishSubgroups20261115.BidualImages
