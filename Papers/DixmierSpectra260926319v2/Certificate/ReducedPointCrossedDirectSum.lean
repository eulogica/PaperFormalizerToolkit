module

public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedProduct
public import Papers.DixmierSpectra260926319v2.Certificate.RegularHilbertCovariance

/-!
# The Hilbert direct sum of all regular point representations

The concrete crossed product uses bounded families over all evaluation
points. Acting by each operator on its coordinate embeds these families
isometrically into the bounded operators on the Hilbert direct sum.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open scoped CStarAlgebra ENNReal

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X] [CompactSpace X]

local notation "A" => ReducedPointCrossedAmbient Γ X
local notation "PointSum" => RegularHilbertL2 X (CrossedPointL2 Γ)
local notation "Op" => PointSum →L[ℂ] PointSum

/-- The diagonal operator determined by a bounded family. -/
def pointFamilyDirectSumOperator (T : A) : Op :=
  regularOperatorDiagonal (fun x : X => T x) ‖T‖ (norm_nonneg T)
    (lp.norm_apply_le_norm (p := ∞) (by simp) T)

@[simp]
theorem pointFamilyDirectSumOperator_apply (T : A) (v : PointSum) (x : X) :
    pointFamilyDirectSumOperator T v x = T x (v x) := rfl

set_option maxHeartbeats 1000000 in
-- The nested operator and Hilbert-sum coercions are reducible but expensive.
theorem norm_pointFamilyDirectSumOperator (T : A) :
    ‖pointFamilyDirectSumOperator T‖ = ‖T‖ := by
  apply le_antisymm
  · exact norm_regularOperatorDiagonal_le (fun x : X => T x) ‖T‖ (norm_nonneg T)
      (lp.norm_apply_le_norm (p := ∞) (by simp) T)
  · apply lp.norm_le_of_forall_le (norm_nonneg _)
    intro x
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    classical
    let w : PointSum := lp.single 2 x v
    have hEval : w x = v :=
      lp.single_apply_self (E := fun _ : X => CrossedPointL2 Γ) 2 x v
    calc
      ‖T x v‖ = ‖pointFamilyDirectSumOperator T w x‖ := by
        rw [pointFamilyDirectSumOperator_apply, hEval]
      _ ≤ ‖pointFamilyDirectSumOperator T w‖ :=
        lp.norm_apply_le_norm (p := 2) (by simp) _ x
      _ ≤ ‖pointFamilyDirectSumOperator T‖ * ‖w‖ :=
        (pointFamilyDirectSumOperator T).le_opNorm w
      _ = ‖pointFamilyDirectSumOperator T‖ * ‖v‖ :=
        congrArg (fun n : ℝ => ‖pointFamilyDirectSumOperator T‖ * n)
          (show ‖w‖ = ‖v‖ from
            lp.norm_single (E := fun _ : X => CrossedPointL2 Γ) (p := 2) (by simp) x v)

/-- Direct sum as a star algebra homomorphism of the bounded operator families. -/
def pointFamilyDirectSum : A →⋆ₐ[ℂ] Op where
  toFun := pointFamilyDirectSumOperator
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext x
    simp only [pointFamilyDirectSumOperator_apply, lp.coeFn_zero, Pi.zero_apply,
      ContinuousLinearMap.zero_apply]
  map_one' := by
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext x
    change pointFamilyDirectSumOperator (1 : A) v x = v x
    rw [pointFamilyDirectSumOperator_apply] <;> rfl
  map_add' T S := by
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext x
    change pointFamilyDirectSumOperator (T + S) v x =
      pointFamilyDirectSumOperator T v x + pointFamilyDirectSumOperator S v x
    simp only [pointFamilyDirectSumOperator_apply, lp.coeFn_add, Pi.add_apply,
      ContinuousLinearMap.add_apply]
  map_mul' T S := by
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext x
    change pointFamilyDirectSumOperator (T * S) v x =
      pointFamilyDirectSumOperator T (pointFamilyDirectSumOperator S v) x
    rw [pointFamilyDirectSumOperator_apply, pointFamilyDirectSumOperator_apply,
      pointFamilyDirectSumOperator_apply] <;> rfl
  commutes' c := by
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext x
    rw [pointFamilyDirectSumOperator_apply, reducedPointCrossedAmbient_algebraMap_apply,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] <;> rfl
  map_star' T := by
    change pointFamilyDirectSumOperator (star T) = star (pointFamilyDirectSumOperator T)
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro v w
    simp only [lp.inner_eq_tsum, pointFamilyDirectSumOperator_apply, lp.star_apply,
      ContinuousLinearMap.star_eq_adjoint]
    exact tsum_congr fun x => (T x).adjoint_inner_left (w x) (v x)

/-- Realize the reduced crossed-product algebra on the sum of its regular point spaces. -/
def reducedPointCrossedDirectSum :
    ReducedPointCrossedProduct Γ X →⋆ₐ[ℂ] Op :=
  pointFamilyDirectSum.comp (reducedPointCrossedSubalgebra Γ X).subtype

@[simp]
theorem reducedPointCrossedDirectSum_apply
    (b : ReducedPointCrossedProduct Γ X) (v : PointSum) (x : X) :
    reducedPointCrossedDirectSum b v x = reducedPointCrossedRepresentation Γ X x b (v x) :=
  rfl

theorem reducedPointCrossedDirectSum_isometry :
    Isometry (reducedPointCrossedDirectSum (Γ := Γ) (X := X)) :=
  AddMonoidHomClass.isometry_of_norm _ fun b => norm_pointFamilyDirectSumOperator b.val

theorem reducedPointCrossedDirectSum_coefficient
    (f : C(X, ℂ)) (v : PointSum) (x : X) (t : Γ) :
    reducedPointCrossedDirectSum (reducedPointCrossedCoefficient Γ X f) v x t =
      f (t • x) * v x t := reducedPointCrossedRepresentation_coefficient Γ X x f (v x) t

theorem reducedPointCrossedDirectSum_generator
    (g : Γ) (v : PointSum) (x : X) (t : Γ) :
    reducedPointCrossedDirectSum (reducedPointCrossedGenerator Γ X g) v x t =
      v x (g⁻¹ * t) := reducedPointCrossedRepresentation_generator Γ X x g (v x) t

#print axioms reducedPointCrossedDirectSum_isometry
#print axioms reducedPointCrossedDirectSum_coefficient
#print axioms reducedPointCrossedDirectSum_generator

end Papers.DixmierSpectra260926319v2.Certificate
