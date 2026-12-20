module

public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.DixmierSpectra260926319v2.Certificate.CrossedRegularDiagonal

/-!
# The regular coefficient representation

The actual diagonal operators on the complex ℓ² space form a unital star
representation of the continuous functions. The adjoint identity follows
by taking the inner product coordinate by coordinate.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

variable {Γ X : Type*} [SMul Γ X] [TopologicalSpace X] [CompactSpace X]

/-- The diagonal for the pointwise conjugate satisfies the adjoint inner-product identity. -/
theorem regularPointDiagonal_star_inner (x : X) (f : C(X, ℂ)) (v w : CrossedPointL2 Γ) :
    inner ℂ (regularPointDiagonal x (star f) v) w =
      inner ℂ v (regularPointDiagonal x f w) := by
  simp only [lp.inner_eq_tsum]
  apply tsum_congr
  intro t
  simp only [regularPointDiagonal_apply, ContinuousMap.star_apply]
  let c : ℂ := f (t • x)
  change inner ℂ (star c • v t) (w t) = inner ℂ (v t) (c • w t)
  calc
    inner ℂ (star c • v t) (w t) = star (star c) * inner ℂ (v t) (w t) :=
      inner_smul_left (v t) (w t) (star c)
    _ = c * inner ℂ (v t) (w t) := by rw [star_star]
    _ = inner ℂ (v t) (c • w t) := (inner_smul_right (v t) (w t) c).symm

/-- In the operator algebra, the adjoint is the regular diagonal for the conjugate function. -/
theorem regularPointDiagonal_star (x : X) (f : C(X, ℂ)) :
    regularPointDiagonal (Γ := Γ) x (star f) = star (regularPointDiagonal x f) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (regularPointDiagonal_star_inner x f)

theorem crossedPointL2_operator_ext
    {S T : CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ}
    (h : ∀ (v : CrossedPointL2 Γ) (t : Γ), S v t = T v t) : S = T := by
  apply ContinuousLinearMap.ext
  intro v
  exact lp.ext (funext (h v))

/-- The unital star representation of the continuous functions at the point `x`. -/
noncomputable def regularPointDiagonalStarAlgHom (x : X) :
    C(X, ℂ) →⋆ₐ[ℂ] (CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ) where
  toFun := regularPointDiagonal x
  map_one' := by
    apply crossedPointL2_operator_ext
    intro v t
    change regularPointDiagonal x (1 : C(X, ℂ)) v t = v t
    simp only [regularPointDiagonal_apply, ContinuousMap.one_apply, one_mul]
  map_mul' f g := by
    apply crossedPointL2_operator_ext
    intro v t
    change regularPointDiagonal x (f * g) v t =
      regularPointDiagonal x f (regularPointDiagonal x g v) t
    simp only [regularPointDiagonal_apply, ContinuousMap.mul_apply, mul_assoc]
  map_zero' := by
    apply crossedPointL2_operator_ext
    intro v t
    change regularPointDiagonal x (0 : C(X, ℂ)) v t = (0 : ℂ)
    simp only [regularPointDiagonal_apply, ContinuousMap.zero_apply, zero_mul]
  map_add' f g := by
    apply crossedPointL2_operator_ext
    intro v t
    change regularPointDiagonal x (f + g) v t =
      regularPointDiagonal x f v t + regularPointDiagonal x g v t
    simp only [regularPointDiagonal_apply, ContinuousMap.add_apply, add_mul]
  commutes' c := by
    apply crossedPointL2_operator_ext
    intro v t
    change regularPointDiagonal x (algebraMap ℂ C(X, ℂ) c) v t = c * v t
    simp only [regularPointDiagonal_apply, _root_.algebraMap_apply, smul_eq_mul, mul_one]
  map_star' := regularPointDiagonal_star x

@[simp]
theorem regularPointDiagonalStarAlgHom_apply (x : X) (f : C(X, ℂ))
    (v : CrossedPointL2 Γ) (t : Γ) :
    regularPointDiagonalStarAlgHom x f v t = f (t • x) * v t :=
  regularPointDiagonal_apply x f v t

theorem norm_regularPointDiagonalStarAlgHom_le (x : X) (f : C(X, ℂ)) :
    ‖regularPointDiagonalStarAlgHom (Γ := Γ) x f‖ ≤ ‖f‖ :=
  norm_regularPointDiagonal_le x f

end Papers.DixmierSpectra260926319v2.Certificate
