module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.JamesSumDualFinite
public import Mathlib.Analysis.Normed.Lp.lpHolder

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.JamesSumDual

open Function Set
open scoped ENNReal NNReal

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
attribute [local instance] dualFamilyNormedAddCommGroup dualFamilyNormedSpace

variable {ι : Type*} {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)]
  [∀ i, NormedSpace ℝ (X i)]

/-- The sum of the actual coordinate evaluations. -/
noncomputable def lpTwoDualPairing : lp (fun i ↦ StrongDual ℝ (X i)) 2 →L[ℝ] StrongDual ℝ (lp X 2) :=
  lp.dualPairing 2 2 (fun i ↦ ContinuousLinearMap.id ℝ (StrongDual ℝ (X i)))
    (K := 1) (fun _ ↦ ContinuousLinearMap.norm_id_le)

@[simp] theorem lpTwoDualPairing_apply (a : lp (fun i ↦ StrongDual ℝ (X i)) 2) (x : lp X 2) :
    lpTwoDualPairing a x = ∑' i, a i (x i) := rfl

theorem norm_lpTwoDualPairing_le (a : lp (fun i ↦ StrongDual ℝ (X i)) 2) :
    ‖lpTwoDualPairing a‖ ≤ ‖a‖ := by
  have hPair : ‖lpTwoDualPairing (X := X)‖ ≤ 1 := by
    exact lp.norm_dualPairing (p := 2) (q := 2)
      (fun i ↦ ContinuousLinearMap.id ℝ (StrongDual ℝ (X i))) (K := 1)
      (fun _ ↦ ContinuousLinearMap.norm_id_le)
  simpa only [one_mul] using (lpTwoDualPairing (X := X)).le_of_opNorm_le hPair a

variable [DecidableEq ι]

@[simp] theorem coordinateRestriction_lpTwoDualPairing (a : lp (fun i ↦ StrongDual ℝ (X i)) 2) (i : ι) :
    coordinateRestriction (lpTwoDualPairing a) i = a i := by
  apply ContinuousLinearMap.ext
  intro x
  rw [coordinateRestriction_apply, lpTwoDualPairing_apply, tsum_eq_single i]
  · rw [lp.single_apply_self]
  · intro j hj
    rw [lp.single_apply_ne _ _ _ hj, map_zero]

@[simp] theorem lpTwoDualCoordinates_pairing (a : lp (fun i ↦ StrongDual ℝ (X i)) 2) :
    lpTwoDualCoordinates (lpTwoDualPairing a) = a := by
  apply lp.ext
  funext i
  exact coordinateRestriction_lpTwoDualPairing a i

@[simp] theorem lpTwoDualPairing_coordinates (f : StrongDual ℝ (lp X 2)) :
    lpTwoDualPairing (lpTwoDualCoordinates f) = f := by
  apply lp.ext_continuousLinearMap (p := 2) (by norm_num)
  intro i
  change coordinateRestriction (lpTwoDualPairing (lpTwoDualCoordinates f)) i = coordinateRestriction f i
  exact (coordinateRestriction_lpTwoDualPairing (lpTwoDualCoordinates f) i).trans rfl

set_option maxHeartbeats 600000 in
/-- The dual of the Hilbertian Banach sum is isometric to the Hilbertian sum of the
actual strong duals, via the coordinate pairing. -/
noncomputable def lpTwoDualLinearIsometryEquiv :
    lp (fun i ↦ StrongDual ℝ (X i)) 2 ≃ₗᵢ[ℝ] StrongDual ℝ (lp X 2) where
  toLinearEquiv := LinearEquiv.ofBijective (lpTwoDualPairing (X := X)).toLinearMap
    ⟨(show Function.LeftInverse lpTwoDualCoordinates (lpTwoDualPairing (X := X))
        from lpTwoDualCoordinates_pairing).injective,
      fun f ↦ ⟨lpTwoDualCoordinates f, lpTwoDualPairing_coordinates f⟩⟩
  norm_map' a := by
    change ‖lpTwoDualPairing a‖ = ‖a‖
    apply le_antisymm (norm_lpTwoDualPairing_le a)
    have h := norm_lpTwoDualCoordinates_le (lpTwoDualPairing a)
    rwa [lpTwoDualCoordinates_pairing] at h

@[simp] theorem lpTwoDualLinearIsometryEquiv_apply (a : lp (fun i ↦ StrongDual ℝ (X i)) 2)
    (x : lp X 2) : lpTwoDualLinearIsometryEquiv a x = ∑' i, a i (x i) := rfl

end Papers.ComplexityPolishSubgroups20261115.JamesSumDual
