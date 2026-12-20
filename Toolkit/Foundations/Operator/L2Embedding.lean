module

public import Toolkit.Foundations.Operator.L2Fubini
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Extension by zero of a Hilbert sum

An injection of index sets induces a linear isometry by extension by
zero. For Hilbert-space coefficients its adjoint is coordinate restriction.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open scoped ENNReal

variable {I J H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

local notation "L2" => HilbertSumL2
local notation "q₂" => ENNReal.toReal (2 : ℝ≥0∞)

theorem l2Extend_norm_rpow (e : I ↪ J) (v : L2 I H) (j : J) :
    ‖Function.extend e (fun i => v i) 0 j‖ ^ q₂ =
      Function.extend e (fun i => ‖v i‖ ^ q₂) 0 j := by
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    simp only [e.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj]
    simp

/-- Extend a square-summable family by zero outside the image. -/
def l2Extend (e : I ↪ J) (v : L2 I H) : L2 J H :=
  ⟨Function.extend e (fun i => v i) 0, memℓp_gen <| by
    simp only [l2Extend_norm_rpow]
    exact (summable_extend_zero e.injective).2 ((lp.memℓp v).summable l2Exponent_pos)⟩

@[simp]
theorem l2Extend_apply_image (e : I ↪ J) (v : L2 I H) (i : I) :
    l2Extend e v (e i) = v i :=
  e.injective.extend_apply _ _ _

theorem l2Extend_apply_outside (e : I ↪ J) (v : L2 I H) {j : J} (hj : j ∉ Set.range e) :
    l2Extend e v j = 0 :=
  Function.extend_apply' _ _ _ hj

theorem norm_l2Extend (e : I ↪ J) (v : L2 I H) : ‖l2Extend e v‖ = ‖v‖ := by
  apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) l2Exponent_pos.ne').mp
  rw [lp.norm_rpow_eq_tsum l2Exponent_pos, lp.norm_rpow_eq_tsum l2Exponent_pos]
  change (∑' j, ‖Function.extend e (fun i => v i) 0 j‖ ^ q₂) =
    ∑' i, ‖v i‖ ^ q₂
  simp only [l2Extend_norm_rpow, tsum_extend_zero e.injective]

/-- Extending the index set is a linear isometry. -/
def l2ExtendLinearIsometry (e : I ↪ J) : L2 I H →ₗᵢ[ℂ] L2 J H where
  toFun := l2Extend e
  map_add' v w := by
    apply lp.ext
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simp only [l2Extend_apply_image, lp.coeFn_add, Pi.add_apply]
    · simp only [lp.coeFn_add, Pi.add_apply, l2Extend_apply_outside _ _ hj, add_zero]
  map_smul' c v := by
    apply lp.ext
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simp only [l2Extend_apply_image, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
    · simp only [lp.coeFn_smul, Pi.smul_apply, l2Extend_apply_outside _ _ hj, smul_zero]
  norm_map' := norm_l2Extend e

theorem l2Extend_single [DecidableEq I] [DecidableEq J] (e : I ↪ J) (i : I) (x : H) :
    l2Extend e (lp.single 2 i x) = lp.single 2 (e i) x := by
  apply lp.ext
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨k, rfl⟩ := hj
    rw [l2Extend_apply_image]
    by_cases hki : k = i
    · subst k
      simp only [lp.single_apply_self]
    · exact (lp.single_apply_ne (E := fun _ : I => H) 2 i x hki).trans
        (lp.single_apply_ne (E := fun _ : J => H) 2 (e i) x
          (fun h => hki (e.injective h))).symm
  · rw [l2Extend_apply_outside _ _ hj]
    exact (lp.single_apply_ne (E := fun _ : J => H) 2 (e i) x
      (fun h => hj ⟨i, h.symm⟩)).symm

/-- The adjoint of extension by zero restricts to the original indices. -/
theorem l2Extend_adjoint_apply {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : I ↪ J) (v : L2 J K) (i : I) :
    ((l2ExtendLinearIsometry (H := K) e).toContinuousLinearMap.adjoint v) i =
      v (e i) := by
  classical
  apply ext_inner_left ℂ
  intro x
  let L := (l2ExtendLinearIsometry (H := K) e).toContinuousLinearMap
  have h : L (lp.single 2 i x) = lp.single 2 (e i) x :=
    l2Extend_single e i x
  simpa only [h, lp.inner_single_left] using L.adjoint_inner_right (lp.single 2 i x) v

#print axioms l2Extend_adjoint_apply

end Toolkit.Foundations.Operator
