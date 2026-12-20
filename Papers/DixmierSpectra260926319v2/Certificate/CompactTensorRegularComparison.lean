module

public import Papers.DixmierSpectra260926319v2.Certificate.RegularHilbertCovariance
public import Papers.DixmierSpectra260926319v2.Certificate.RegularHilbertTensorIntertwining
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

/-!
# Compare the regular operators for the trivial tensor action

The action on the continuous coefficient field is on the first coordinate
only. For a simple tensor coefficient, the Hilbert-valued point diagonal
is the amplified scalar diagonal. The Hilbert-valued shifts agree with the
amplified scalar shifts as well.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open scoped CStarAlgebra

variable {Γ X D H : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X] [CompactSpace X]
  [ContinuousConstSMul Γ X] [NonUnitalCStarAlgebra D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The induced action on continuous coefficient fields, with inverse
translation on the argument of a field. -/
def compactCoefficientTranslation (Γ X D : Type*) [Group Γ] [MulAction Γ X]
    [TopologicalSpace X] [CompactSpace X] [ContinuousConstSMul Γ X]
    [NonUnitalCStarAlgebra D] : Γ →* (C(X, D) →⋆ₙₐ[ℂ] C(X, D)) where
  toFun g :=
    { toFun := fun f => f.comp ⟨fun x => g⁻¹ • x, continuous_const_smul _⟩
      map_zero' := by ext x; rfl
      map_add' := by intro f k; ext x; rfl
      map_mul' := by intro f k; ext x; rfl
      map_smul' := by intro c f; ext x; rfl
      map_star' := by intro f; ext x; rfl }
  map_one' := by
    apply NonUnitalStarAlgHom.ext
    intro f
    apply ContinuousMap.ext
    intro x
    change f ((1 : Γ)⁻¹ • x) = f x
    rw [inv_one, one_smul]
  map_mul' g h := by
    apply NonUnitalStarAlgHom.ext
    intro f
    apply ContinuousMap.ext
    intro x
    change f ((g * h)⁻¹ • x) = f (h⁻¹ • (g⁻¹ • x))
    rw [mul_inv_rev, mul_smul]

/-- Evaluate a continuous coefficient field and represent its value. -/
def compactCoefficientPointRep
    (π : D →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (x : X) :
    C(X, D) →⋆ₙₐ[ℂ] (H →L[ℂ] H) where
  toFun f := π (f x)
  map_zero' := map_zero π
  map_add' f k := map_add π (f x) (k x)
  map_mul' f k := map_mul π (f x) (k x)
  map_smul' c f := map_smul π c (f x)
  map_star' f := map_star π (f x)

/-- The continuous field determined by a scalar function and one
coefficient-algebra element. -/
def compactSimpleTensorCoefficient (f : C(X, ℂ)) (d : D) : C(X, D) :=
  ⟨fun x => f x • d, f.continuous.smul continuous_const⟩

/-- Diagonal operator correspondence on a simple tensor coefficient. -/
theorem regularHilbertCoefficient_eq_tensorConjugate
    (π : D →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (x : X) (f : C(X, ℂ)) (d : D) :
    regularHilbertCoefficient (compactCoefficientTranslation Γ X D)
        (compactCoefficientPointRep π x) (compactSimpleTensorCoefficient f d) =
      regularHilbertTensorConjugate (regularPointDiagonal (Γ := Γ) x f) (π d) := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext t
  rw [regularHilbertCoefficient_apply, regularHilbertTensorConjugate_diagonal_apply]
  change π (f ((t⁻¹)⁻¹ • x) • d) (v t) = f (t • x) • π d (v t)
  simp only [inv_inv, map_smul, ContinuousLinearMap.smul_apply]

/-- The group shift is the same in both regular representations. -/
theorem regularHilbertShift_eq_tensorConjugate (g : Γ) :
    regularHilbertShift (H := H) g =
      regularHilbertTensorConjugate
        (regularPointLeftShift Γ g).toLinearIsometry.toContinuousLinearMap
        (ContinuousLinearMap.id ℂ H) := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext t
  rw [regularHilbertShift_apply, regularHilbertTensorConjugate_leftShift_apply]

#print axioms regularHilbertCoefficient_eq_tensorConjugate
#print axioms regularHilbertShift_eq_tensorConjugate

end Papers.DixmierSpectra260926319v2.Certificate
