module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorLemmas
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology CanonicalModels CompletionUniqueness
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [TopologicalSpace.SeparableSpace E]

attribute [local instance] pMDomainAddCommGroup pMDomainModule
  pMDomainNormedAddCommGroup pMDomainNormedSpace
attribute [local instance] instDualAdd instDualNorm instDoubleDualAdd instDoubleDualNorm

/-- The closed sum associated to a full first weak-star derived space. The
kernel in the quotient is the pointwise annihilator of the original submodule. -/
theorem isClosed_doubleDual_range_sup_annihilator_of_first_eq_univ
    (M : Submodule ℝ (StrongDual ℝ E)) (hM : MTotal M)
    (hFirst : WeakStarDerivative.first (pMWeakSubspace M) = univ) :
    IsClosed (((NormedSpace.inclusionInDoubleDual ℝ E).toLinearMap.range ⊔ MPerp M :
      Submodule ℝ (StrongDual ℝ (StrongDual ℝ E))) : Set (StrongDual ℝ (StrongDual ℝ E))) := by
  let : Fact (MTotal M) := ⟨hM⟩
  have hDense := (add_lem_quotient M hM).1.2
  have hAdj : Function.Surjective (adjoint (jM M)) := by
    intro φ
    have hMem : StrongDual.toWeakDual φ ∈ range (jMstar M) := by
      rw [range_jMstar_eq_first, hFirst]
      exact mem_univ _
    obtain ⟨Ψ, hΨ⟩ := hMem
    refine ⟨Ψ, ?_⟩
    have hEq := congrArg WeakDual.toStrongDual hΨ
    have hComp : Ψ.comp (jM M) = φ := by
      simpa only [jMstar, StrongDual.toStrongDual_toWeakDual] using hEq
    ext x
    rw [adjoint_apply]
    exact congrArg (fun g : StrongDual ℝ E ↦ g x) hComp
  obtain ⟨c, hc, hNorm⟩ := norm_bound_of_adjoint_range_subset
    (ContinuousLinearMap.id ℝ E) (jM M) hDense
    (fun _ _ ↦ hAdj _)
  let : IsClosed (MPerp M : Set (StrongDual ℝ (StrongDual ℝ E))) := MPerp_isClosed M
  let Q : Type _ := StrongDual ℝ (StrongDual ℝ E) ⧸ MPerp M
  let q : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] Q := (MPerp M).mkQL
  let ev := NormedSpace.inclusionInDoubleDual ℝ E
  let f : E →L[ℝ] Q := quotientEval M
  have hBound (x : E) : ‖x‖ ≤ c * ‖f x‖ := by
    simpa only [ContinuousLinearMap.id_apply, jM_norm_apply, pM_eq_quotientEval_norm] using hNorm x
  have hAnti : AntilipschitzWith (⟨c, hc.le⟩ : ℝ≥0) f := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    change dist x y ≤ c * dist (f x) (f y)
    simpa only [dist_eq_norm, map_sub] using hBound (x - y)
  have hClosed := hAnti.isClosed_range f.uniformContinuous
  have hPre : q ⁻¹' range f =
      ((ev.toLinearMap.range ⊔ MPerp M : Submodule ℝ (StrongDual ℝ (StrongDual ℝ E))) :
        Set (StrongDual ℝ (StrongDual ℝ E))) := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      have hk : x - ev y ∈ MPerp M := by
        apply (Submodule.Quotient.mk_eq_zero (MPerp M)).mp
        change q (x - ev y) = 0
        rw [map_sub]
        change q x - f y = 0
        rw [hy, sub_self]
      exact Submodule.mem_sup.mpr ⟨ev y, ⟨y, rfl⟩, x - ev y, hk, by abel⟩
    · intro hx
      obtain ⟨_, ⟨y, rfl⟩, z, hz, hEq⟩ := Submodule.mem_sup.mp hx
      refine ⟨y, ?_⟩
      change f y = q x
      rw [← hEq, map_add]
      have hqz : q z = 0 := (Submodule.Quotient.mk_eq_zero (MPerp M)).mpr hz
      rw [hqz, add_zero]
      rfl
  rw [← hPre]
  exact hClosed.preimage q.continuous

end Papers.ComplexityPolishSubgroups20261115
