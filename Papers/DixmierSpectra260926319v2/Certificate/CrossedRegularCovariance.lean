module

public import Papers.DixmierSpectra260926319v2.Certificate.CrossedRegularDiagonal
public import Papers.DixmierSpectra260926319v2.Certificate.CrossedRegularShifts
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Covariance of the regular operators at a point

Left shifts implement the action on the continuous coefficient algebra.
Right shifts identify the pairs of regular generators at orbit points.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X] [CompactSpace X]

/-- The coefficient action sends `f` to `z ↦ f (g⁻¹ • z)`. -/
noncomputable def crossedPointCoefficientTranslate [ContinuousConstSMul Γ X] (g : Γ) (f : C(X, ℂ)) :
    C(X, ℂ) :=
  f.comp ⟨fun z => g⁻¹ • z, continuous_const_smul g⁻¹⟩

theorem regularPointLeftShift_covariant [ContinuousConstSMul Γ X]
    (x : X) (g : Γ) (f : C(X, ℂ)) (v : CrossedPointL2 Γ) :
    regularPointLeftShift Γ g (regularPointDiagonal x f v) =
      regularPointDiagonal x (crossedPointCoefficientTranslate g f)
        (regularPointLeftShift Γ g v) := by
  apply lp.ext
  funext t
  change regularPointLeftShift Γ g (regularPointDiagonal x f v) t =
    regularPointDiagonal x (crossedPointCoefficientTranslate g f)
      (regularPointLeftShift Γ g v) t
  simp only [regularPointLeftShift_apply, regularPointDiagonal_apply,
    crossedPointCoefficientTranslate, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_smul]

theorem regularPointRightShift_intertwines_diagonal
    (x : X) (g : Γ) (f : C(X, ℂ)) (v : CrossedPointL2 Γ) :
    regularPointRightShift g (regularPointDiagonal x f v) =
      regularPointDiagonal (g • x) f (regularPointRightShift g v) := by
  apply lp.ext
  funext t
  change regularPointRightShift g (regularPointDiagonal x f v) t =
    regularPointDiagonal (g • x) f (regularPointRightShift g v) t
  simp only [regularPointRightShift_apply, regularPointDiagonal_apply, mul_smul]

theorem regularPointRightShift_intertwines_left
    (g h : Γ) (v : CrossedPointL2 Γ) :
    regularPointRightShift g (regularPointLeftShift Γ h v) =
      regularPointLeftShift Γ h (regularPointRightShift g v) := by
  apply lp.ext
  funext t
  change regularPointRightShift g (regularPointLeftShift Γ h v) t =
    regularPointLeftShift Γ h (regularPointRightShift g v) t
  simp only [regularPointLeftShift_apply, regularPointRightShift_apply, mul_assoc]

end Papers.DixmierSpectra260926319v2.Certificate
