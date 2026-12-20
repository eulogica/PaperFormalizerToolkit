module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Interchange two indices in a Hilbert sum

The sums of squared norms over two indices may be interchanged, including
for arbitrary index types. The resulting transpose is a linear isometric
equivalence.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator

open scoped ENNReal

variable {I J H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The Hilbert-sum carrier over an arbitrary index type. -/
abbrev HilbertSumL2 (I E : Type*) [NormedAddCommGroup E] := lp (fun _ : I => E) 2
local notation "L2" => HilbertSumL2
local notation "q₂" => ENNReal.toReal (2 : ℝ≥0∞)

theorem l2Exponent_pos : 0 < q₂ := by norm_num

theorem summable_l2_nested_norm (v : L2 I (L2 J H)) :
    Summable (fun p : I × J => ‖v p.1 p.2‖ ^ q₂) := by
  apply (summable_prod_of_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)).2
  constructor
  · intro i
    exact (lp.memℓp (v i)).summable l2Exponent_pos
  · convert (lp.memℓp v).summable l2Exponent_pos using 1
    funext i
    exact (lp.norm_rpow_eq_tsum l2Exponent_pos (v i)).symm

/-- Swap the outer and inner indices of a square-summable family. -/
noncomputable def l2Transpose (v : L2 I (L2 J H)) : L2 J (L2 I H) := by
  have h : Summable (fun p : J × I => ‖v p.2 p.1‖ ^ q₂) :=
    (Equiv.prodComm J I).summable_iff.mpr (summable_l2_nested_norm v)
  have hFamilies :=
    (summable_prod_of_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)).1 h
  let w (j : J) : L2 I H := ⟨fun i => v i j, memℓp_gen (hFamilies.1 j)⟩
  refine ⟨w, memℓp_gen ?_⟩
  convert hFamilies.2 using 1
  funext j
  exact lp.norm_rpow_eq_tsum l2Exponent_pos (w j)

@[simp]
theorem l2Transpose_apply (v : L2 I (L2 J H)) (j : J) (i : I) :
    l2Transpose v j i = v i j := rfl

theorem norm_l2Transpose (v : L2 I (L2 J H)) : ‖l2Transpose v‖ = ‖v‖ := by
  let F (i : I) (j : J) := ‖v i j‖ ^ q₂
  have hF : Summable (Function.uncurry F) := summable_l2_nested_norm v
  apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) l2Exponent_pos.ne').mp
  calc
    ‖l2Transpose v‖ ^ q₂ = ∑' j, ∑' i, F i j := by
      rw [lp.norm_rpow_eq_tsum l2Exponent_pos]
      apply tsum_congr
      intro j
      rw [lp.norm_rpow_eq_tsum l2Exponent_pos] <;> rfl
    _ = ∑' i, ∑' j, F i j := hF.tsum_comm
    _ = ‖v‖ ^ q₂ := by
      rw [lp.norm_rpow_eq_tsum l2Exponent_pos]
      exact tsum_congr fun i => (lp.norm_rpow_eq_tsum l2Exponent_pos (v i)).symm

/-- Transposing the two Hilbert-sum indices is an isometric equivalence. -/
noncomputable def l2TransposeEquiv : L2 I (L2 J H) ≃ₗᵢ[ℂ] L2 J (L2 I H) where
  toFun := l2Transpose
  invFun := l2Transpose
  left_inv v := by
    apply lp.ext
    funext i
    apply lp.ext
    funext j
    rfl
  right_inv v := by
    apply lp.ext
    funext j
    apply lp.ext
    funext i
    rfl
  map_add' v w := by
    apply lp.ext
    funext j
    apply lp.ext
    funext i
    rfl
  map_smul' c v := by
    apply lp.ext
    funext j
    apply lp.ext
    funext i
    rfl
  norm_map' := norm_l2Transpose

@[simp]
theorem l2TransposeEquiv_apply (v : L2 I (L2 J H)) (j : J) (i : I) :
    l2TransposeEquiv v j i = v i j := rfl

#print axioms l2TransposeEquiv

end Toolkit.Foundations.Operator
