module

public import Toolkit.Foundations.Operator.L2Fubini
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedDirectSum
public import Papers.DixmierSpectra260926319v2.Certificate.CompactTensorRegularComparison

/-!
# Identify the concrete crossed product with one faithful regular representation

Take the sum of all scalar evaluations as the coefficient representation.
Transposing the two Hilbert-sum indices identifies the point family with
the regular representation induced from this faithful coefficient
representation. The identification respects both generators and their
closed star algebra.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator
open scoped CStarAlgebra ENNReal InnerProductSpace

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X] [CompactSpace X]
  [ContinuousConstSMul Γ X]

local notation "A" => ReducedPointCrossedAmbient Γ X
local notation "PointSum" => RegularHilbertL2 X (CrossedPointL2 Γ)
local notation "CoeffH" => RegularHilbertL2 X ℂ
local notation "RegularSum" => RegularHilbertL2 Γ CoeffH
local notation "RegularOp" => RegularSum →L[ℂ] RegularSum
local notation "α" => compactCoefficientTranslation Γ X ℂ
local notation "V" => (l2TransposeEquiv : PointSum ≃ₗᵢ[ℂ] RegularSum)

def allEvaluationOperator (f : C(X, ℂ)) : CoeffH →L[ℂ] CoeffH :=
  regularOperatorDiagonal
    (fun x => f x • ContinuousLinearMap.id ℂ ℂ) ‖f‖ (norm_nonneg f) fun x => by
      simpa only [norm_smul, ContinuousLinearMap.norm_id, mul_one] using f.norm_coe_le_norm x

@[simp]
theorem allEvaluationOperator_apply (f : C(X, ℂ)) (v : CoeffH) (x : X) :
    allEvaluationOperator f v x = f x * v x := rfl

/-- The sum of all point evaluations is a faithful coefficient representation. -/
def allEvaluationRepresentation : C(X, ℂ) →⋆ₙₐ[ℂ] (CoeffH →L[ℂ] CoeffH) where
  toFun := allEvaluationOperator
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext x
    change 0 * v x = 0
    exact zero_mul _
  map_add' f k := by
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext x
    change (f x + k x) * v x = f x * v x + k x * v x
    exact add_mul _ _ _
  map_mul' f k := by
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext x
    change (f x * k x) * v x = f x * (k x * v x)
    exact mul_assoc _ _ _
  map_smul' c f := by
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext x
    change (c * f x) * v x = c * (f x * v x)
    exact mul_assoc _ _ _
  map_star' f := by
    change allEvaluationOperator (star f) = star (allEvaluationOperator f)
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro v w
    simp only [lp.inner_eq_tsum, allEvaluationOperator_apply, ContinuousMap.star_apply]
    apply tsum_congr
    intro x
    let c : ℂ := f x
    change inner ℂ (star c • v x) (w x) = inner ℂ (v x) (c • w x)
    calc
      inner ℂ (star c • v x) (w x) = star (star c) * inner ℂ (v x) (w x) :=
        inner_smul_left (v x) (w x) (star c)
      _ = c * inner ℂ (v x) (w x) := by rw [star_star]
      _ = inner ℂ (v x) (c • w x) := (inner_smul_right (v x) (w x) c).symm

@[simp]
theorem allEvaluationRepresentation_apply (f : C(X, ℂ)) (v : CoeffH) (x : X) :
    allEvaluationRepresentation f v x = f x * v x := rfl

theorem allEvaluationRepresentation_injective :
    Function.Injective (allEvaluationRepresentation (X := X)) := by
  classical
  intro f k h
  apply ContinuousMap.ext
  intro x
  have hx := congrArg (fun T : CoeffH →L[ℂ] CoeffH => T (lp.single 2 x (1 : ℂ)) x) h
  simpa only [allEvaluationRepresentation_apply, lp.single_apply_self, mul_one] using hx

/-- Transposition intertwines the concrete coefficient with the regular coefficient. -/
theorem l2Transpose_pointCoefficient (f : C(X, ℂ)) (v : PointSum) :
    V (reducedPointCrossedDirectSum (reducedPointCrossedCoefficient Γ X f) v) =
      regularHilbertCoefficient α allEvaluationRepresentation f (V v) := by
  apply lp.ext
  funext t
  apply lp.ext
  funext x
  simp only [l2TransposeEquiv_apply, reducedPointCrossedDirectSum_coefficient,
    regularHilbertCoefficient_apply, allEvaluationRepresentation_apply]
  change f (t • x) * v x t = f ((t⁻¹)⁻¹ • x) * v x t
  rw [inv_inv]

/-- Transposition intertwines the concrete left shift with the regular left shift. -/
theorem l2Transpose_pointGenerator (g : Γ) (v : PointSum) :
    V (reducedPointCrossedDirectSum (reducedPointCrossedGenerator Γ X g) v) =
      regularHilbertShift g (V v) := by
  apply lp.ext
  funext t
  apply lp.ext
  funext x
  simp only [l2TransposeEquiv_apply, reducedPointCrossedDirectSum_generator,
    regularHilbertShift_apply]

/-- Represent a bounded family as an operator in the regular order of the two indices. -/
def pointFamilyInRegularOrder : A →⋆ₐ[ℂ] RegularOp :=
  (V).conjStarAlgEquiv.toStarAlgHom.comp pointFamilyDirectSum

theorem pointFamilyInRegularOrder_isometry :
    Isometry (pointFamilyInRegularOrder (Γ := Γ) (X := X)) :=
  (StarAlgEquiv.isometry ((V).conjStarAlgEquiv)).comp
    (AddMonoidHomClass.isometry_of_norm _ norm_pointFamilyDirectSumOperator)

theorem pointFamilyInRegularOrder_coefficients (f : C(X, ℂ)) :
    pointFamilyInRegularOrder (reducedPointCrossedCoefficients Γ X f) =
      regularHilbertCoefficient α allEvaluationRepresentation f := by
  apply ContinuousLinearMap.ext
  intro w
  change (V).conjStarAlgEquiv
    (reducedPointCrossedDirectSum (reducedPointCrossedCoefficient Γ X f)) w = _
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, l2Transpose_pointCoefficient,
    LinearIsometryEquiv.apply_symm_apply]

theorem pointFamilyInRegularOrder_shift (g : Γ) :
    pointFamilyInRegularOrder ((reducedPointCrossedShift Γ X g).val) =
      regularHilbertShift g := by
  apply ContinuousLinearMap.ext
  intro w
  change (V).conjStarAlgEquiv
    (reducedPointCrossedDirectSum (reducedPointCrossedGenerator Γ X g)) w = _
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, l2Transpose_pointGenerator,
    LinearIsometryEquiv.apply_symm_apply]

/-- The closed algebra in the representation induced from all evaluations. -/
def allEvaluationRegularCrossedAlgebra : StarSubalgebra ℂ RegularOp :=
  (StarAlgebra.adjoin ℂ
    (Set.range (regularHilbertCoefficient α allEvaluationRepresentation) ∪
      Set.range (regularHilbertShift (H := CoeffH) (Γ := Γ)))).topologicalClosure

/-- The image of the concrete algebra is the closed algebra generated by the
regular coefficients and the regular shifts for the faithful evaluation sum. -/
theorem reducedPointCrossedSubalgebra_map_regularOrder :
    (reducedPointCrossedSubalgebra Γ X).map pointFamilyInRegularOrder =
      allEvaluationRegularCrossedAlgebra (Γ := Γ) (X := X) := by
  let φ := pointFamilyInRegularOrder (Γ := Γ) (X := X)
  have hφ : Isometry φ := pointFamilyInRegularOrder_isometry
  have hCoeff : φ '' Set.range (reducedPointCrossedCoefficients Γ X) =
      Set.range (regularHilbertCoefficient α allEvaluationRepresentation) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext pointFamilyInRegularOrder_coefficients)
  have hShift : φ '' Set.range
      (fun g : Γ => (reducedPointCrossedShift Γ X g).val) =
      Set.range (regularHilbertShift (H := CoeffH) (Γ := Γ)) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext pointFamilyInRegularOrder_shift)
  unfold reducedPointCrossedSubalgebra allEvaluationRegularCrossedAlgebra
  rw [← StarSubalgebra.topologicalClosure_map _ φ
    hφ.isClosedEmbedding.isClosedMap hφ.continuous, StarAlgHom.map_adjoin, Set.image_union,
    hCoeff, hShift]

/-- Identify the paper's crossed product with the standard operator closure for
the faithful evaluation-sum coefficient representation. -/
def reducedPointCrossedRegularEquiv :
    ReducedPointCrossedProduct Γ X ≃⋆ₐ[ℂ]
      ↥(allEvaluationRegularCrossedAlgebra (Γ := Γ) (X := X)) := by
  let φ := pointFamilyInRegularOrder (Γ := Γ) (X := X)
  let B := allEvaluationRegularCrossedAlgebra (Γ := Γ) (X := X)
  have hB : (reducedPointCrossedSubalgebra Γ X).map φ = B :=
    reducedPointCrossedSubalgebra_map_regularOrder
  have hmem (b : ReducedPointCrossedProduct Γ X) : φ b.val ∈ B := by
    rw [← hB]
    exact StarSubalgebra.mem_map.mpr ⟨b.val, b.property, rfl⟩
  let f := (φ.comp (reducedPointCrossedSubalgebra Γ X).subtype).codRestrict B hmem
  apply StarAlgEquiv.ofBijective f
  constructor
  · intro b c h
    apply Subtype.ext
    exact pointFamilyInRegularOrder_isometry.injective (congrArg Subtype.val h)
  · intro b
    have hb : b.val ∈ (reducedPointCrossedSubalgebra Γ X).map φ :=
      (congrArg (fun S : StarSubalgebra ℂ RegularOp => b.val ∈ S) hB).mpr b.property
    obtain ⟨c, hc, hcb⟩ := StarSubalgebra.mem_map.mp hb
    exact ⟨⟨c, hc⟩, Subtype.ext hcb⟩

#print axioms allEvaluationRepresentation_injective
#print axioms reducedPointCrossedRegularEquiv

end Papers.DixmierSpectra260926319v2.Certificate
