module

public import Toolkit.Foundations.Operator.L2Fubini

/-!
# Product index for nested Hilbert sums

A square-summable family of square-summable families identifies with a
single Hilbert sum indexed by pairs.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open scoped ENNReal

variable {I J H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

local notation "L2" => HilbertSumL2
local notation "q₂" => ENNReal.toReal (2 : ℝ≥0∞)

def l2Flatten (v : L2 I (L2 J H)) : L2 (I × J) H :=
  ⟨fun p => v p.1 p.2, memℓp_gen (summable_l2_nested_norm v)⟩

def l2Nest (v : L2 (I × J) H) : L2 I (L2 J H) := by
  have h := (summable_prod_of_nonneg (fun p : I × J =>
    Real.rpow_nonneg (norm_nonneg (v p)) q₂)).mp ((lp.memℓp v).summable l2Exponent_pos)
  let rows (i : I) : L2 J H := ⟨fun j => v (i, j), memℓp_gen (h.1 i)⟩
  refine ⟨rows, memℓp_gen ?_⟩
  convert h.2 using 1
  funext i
  exact lp.norm_rpow_eq_tsum l2Exponent_pos (rows i)

theorem norm_l2Flatten (v : L2 I (L2 J H)) : ‖l2Flatten v‖ = ‖v‖ := by
  apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) l2Exponent_pos.ne').mp
  calc
    ‖l2Flatten v‖ ^ q₂ = ∑' p : I × J, ‖v p.1 p.2‖ ^ q₂ :=
      lp.norm_rpow_eq_tsum l2Exponent_pos (l2Flatten v)
    _ = ∑' i : I, ∑' j : J, ‖v i j‖ ^ q₂ := (summable_l2_nested_norm v).tsum_prod
    _ = ‖v‖ ^ q₂ := by
      rw [lp.norm_rpow_eq_tsum l2Exponent_pos]
      exact tsum_congr fun i => (lp.norm_rpow_eq_tsum l2Exponent_pos (v i)).symm

/-- A nested Hilbert sum and the Hilbert sum on pairs are isometrically equivalent. -/
def l2ProductIndexEquiv : L2 I (L2 J H) ≃ₗᵢ[ℂ] L2 (I × J) H where
  toFun := l2Flatten
  invFun := l2Nest
  left_inv v := by
    apply lp.ext
    funext i
    apply lp.ext
    funext j
    rfl
  right_inv v := by
    apply lp.ext
    funext p
    rfl
  map_add' v w := by
    apply lp.ext
    funext p
    rfl
  map_smul' c v := by
    apply lp.ext
    funext p
    rfl
  norm_map' := norm_l2Flatten

@[simp]
theorem l2ProductIndexEquiv_apply (v : L2 I (L2 J H)) (i : I) (j : J) :
    l2ProductIndexEquiv v (i, j) = v i j := rfl

@[simp]
theorem l2ProductIndexEquiv_symm_apply (v : L2 (I × J) H) (i : I) (j : J) :
    l2ProductIndexEquiv.symm v i j = v (i, j) := rfl

#print axioms l2ProductIndexEquiv

end Toolkit.Foundations.Operator
