module
public import Papers.DixmierSpectra260926319v2.Certificate.PublishedResults

/-!
PF-040: the scalar phase in the composition defect of three unitary intertwiners, used in §4,
Theorem 4.1, equation (4.4).

The scalar-multiple statement is the separately cited Schur axiom in `PublishedResults`. This module
proves that the scalar has modulus one by using the isometry of each intertwiner.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ScalarPhaseDefect

open Papers.DixmierSpectra260926319v2.Certificate
open Toolkit.Tricks.Analysis.Normed

universe u

/-- The composite of two unitary intertwiners differs from a third unitary intertwiner by a scalar
of modulus one. This is the pointwise scalar-defect assertion in §4, Theorem 4.1, equation (4.4). -/
theorem exists_unit_scalar_for_composite_intertwiners
    {A : Type u} [NonUnitalCStarAlgebra A]
    (π₀ π₁ π₂ : IrreducibleRepresentation A)
    (U : π₁.val.H ≃ₗᵢ[ℂ] π₂.val.H)
    (V : π₀.val.H ≃ₗᵢ[ℂ] π₁.val.H)
    (W : π₀.val.H ≃ₗᵢ[ℂ] π₂.val.H)
    (hU : ∀ a x, U (π₁.val.hom a x) = π₂.val.hom a (U x))
    (hV : ∀ a x, V (π₀.val.hom a x) = π₁.val.hom a (V x))
    (hW : ∀ a x, W (π₀.val.hom a x) = π₂.val.hom a (W x))
    (η : π₀.val.H) (hη : η ≠ 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, U (V x) = c • W x := by
  let T : π₀.val.H →L[ℂ] π₂.val.H :=
    U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      V.toContinuousLinearEquiv.toContinuousLinearMap
  let S : π₀.val.H →L[ℂ] π₂.val.H := W.toContinuousLinearEquiv.toContinuousLinearMap
  have hTη : T η ≠ 0 := by
    intro hzero
    apply hη
    apply V.injective
    apply U.injective
    simpa [T] using hzero
  have hSη : S η ≠ 0 := by
    intro hzero
    apply hη
    apply W.injective
    simpa [S] using hzero
  have hTne : T ≠ 0 := by
    intro hzero
    exact hTη (by
      have hEval := congrArg (fun f : π₀.val.H →L[ℂ] π₂.val.H => f η) hzero
      simpa using hEval)
  have hSne : S ≠ 0 := by
    intro hzero
    exact hSη (by
      have hEval := congrArg (fun f : π₀.val.H →L[ℂ] π₂.val.H => f η) hzero
      simpa using hEval)
  have hTinter : ∀ a x, T (π₀.val.hom a x) = π₂.val.hom a (T x) := by
    intro a x
    change U (V (π₀.val.hom a x)) = π₂.val.hom a (U (V x))
    rw [hV a x, hU a (V x)]
  obtain ⟨c, hScalar⟩ := derezinskiGerard_theorem_6_29_intertwiners_scalar_multiple
    π₀ π₂ T S hTne hSne hTinter hW
  have hPoint (x : π₀.val.H) : U (V x) = c • W x := by
    have hx := congrArg (fun f : π₀.val.H →L[ℂ] π₂.val.H => f x) hScalar
    simpa [T, S] using hx
  have hNorm : ‖η‖ = ‖c‖ * ‖η‖ := by
    calc
      ‖η‖ = ‖V η‖ := (V.norm_map η).symm
      _ = ‖U (V η)‖ := (U.norm_map (V η)).symm
      _ = ‖c • W η‖ := by rw [hPoint]
      _ = ‖c‖ * ‖W η‖ := norm_smul _ _
      _ = ‖c‖ * ‖η‖ := by rw [W.norm_map]
  have hcNorm : ‖c‖ = 1 := by
    have hηNorm : 0 < ‖η‖ := norm_pos_iff.mpr hη
    nlinarith
  exact ⟨c, hcNorm, hPoint⟩

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ScalarPhaseDefect

end
