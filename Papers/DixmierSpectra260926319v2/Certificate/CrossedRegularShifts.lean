module

public import Papers.DixmierSpectra260926319v2.Certificate.CrossedRegularDiagonal
public import Mathlib.Algebra.Group.Units.Equiv

/-!
# The regular shifts on ℓ²

The left and right translations in the point representations are
linear isometric permutations of the actual square-summable functions.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate


theorem regularPointL2_two_pos : 0 < (2 : ENNReal).toReal := by simp

/-- Precompose a square-summable function by an equivalence of its indices. -/
noncomputable def regularPointL2Reindex {I J : Type*} (e : I ≃ J)
    (v : CrossedPointL2 J) : CrossedPointL2 I :=
  ⟨fun t => v (e t), memℓp_gen <|
    (e.summable_iff (f := fun j => ‖v j‖ ^ (2 : ENNReal).toReal)).mpr
      ((lp.memℓp v).summable regularPointL2_two_pos)⟩

@[simp]
theorem regularPointL2Reindex_apply {I J : Type*} (e : I ≃ J)
    (v : CrossedPointL2 J) (t : I) :
    regularPointL2Reindex e v t = v (e t) :=
  rfl

/-- An index permutation preserves the ℓ² norm and the complex linear structure. -/
noncomputable def regularPointL2ReindexIso {I J : Type*} (e : I ≃ J) :
    CrossedPointL2 J ≃ₗᵢ[ℂ] CrossedPointL2 I where
  toFun := regularPointL2Reindex e
  invFun := regularPointL2Reindex e.symm
  left_inv v := by
    apply lp.ext
    funext t
    change v (e (e.symm t)) = v t
    rw [e.apply_symm_apply]
  right_inv v := by
    apply lp.ext
    funext t
    change v (e.symm (e t)) = v t
    rw [e.symm_apply_apply]
  map_add' v w := by
    apply lp.ext
    funext t
    rfl
  map_smul' c v := by
    apply lp.ext
    funext t
    rfl
  norm_map' v := by
    change ‖regularPointL2Reindex e v‖ = ‖v‖
    simp only [lp.norm_eq_tsum_rpow regularPointL2_two_pos,
      regularPointL2Reindex_apply]
    rw [e.tsum_eq (fun j => ‖v j‖ ^ (2 : ENNReal).toReal)]

/-- The left regular unitary representation, acting by inverse left reindexing. -/
noncomputable def regularPointLeftShift (Γ : Type*) [Group Γ] :
    Γ →* (CrossedPointL2 Γ ≃ₗᵢ[ℂ] CrossedPointL2 Γ) where
  toFun g := regularPointL2ReindexIso (Equiv.mulLeft g⁻¹)
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro v
    apply lp.ext
    funext t
    change v ((1 : Γ)⁻¹ * t) = v t
    rw [inv_one, one_mul]
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro v
    apply lp.ext
    funext t
    change v ((g * h)⁻¹ * t) = v (h⁻¹ * (g⁻¹ * t))
    rw [mul_inv_rev, mul_assoc]

@[simp]
theorem regularPointLeftShift_apply {Γ : Type*} [Group Γ]
    (g t : Γ) (v : CrossedPointL2 Γ) :
    regularPointLeftShift Γ g v t = v (g⁻¹ * t) :=
  rfl

/-- The right shift used to intertwine the regular representations at orbit points. -/
noncomputable def regularPointRightShift {Γ : Type*} [Group Γ] (g : Γ) :
    CrossedPointL2 Γ ≃ₗᵢ[ℂ] CrossedPointL2 Γ :=
  regularPointL2ReindexIso (Equiv.mulRight g)

@[simp]
theorem regularPointRightShift_apply {Γ : Type*} [Group Γ]
    (g t : Γ) (v : CrossedPointL2 Γ) :
    regularPointRightShift g v t = v (t * g) :=
  rfl

end Papers.DixmierSpectra260926319v2.Certificate
