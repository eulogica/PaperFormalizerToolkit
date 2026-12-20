module

public import Toolkit.Foundations.Operator.L2Fubini
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Lp.lpHolder

/-!
# Operators on Hilbert sums

The same bounded operator acting in every coordinate defines an operator
on the whole Hilbert sum. This construction preserves composition and
adjoints. Isometric equivalences of the coefficient spaces act in the
same way.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open scoped ENNReal

variable {I H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]
  [NormedSpace ℂ H] [NormedSpace ℂ K]

local notation "L2" => HilbertSumL2

/-- Apply an operator at each index of a Hilbert sum. -/
def l2Amplify (I : Type*) (T : H →L[ℂ] K) : L2 I H →L[ℂ] L2 I K :=
  lp.mapCLM 2 (fun _ : I => T) (norm_nonneg T) (fun _ => le_rfl)

@[simp]
theorem l2Amplify_apply (T : H →L[ℂ] K) (v : L2 I H) (i : I) :
    l2Amplify I T v i = T (v i) := rfl

section InnerProduct

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]

theorem l2Amplify_adjoint (T : E →L[ℂ] F) :
    l2Amplify I T.adjoint = (l2Amplify I T).adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun i => T.adjoint_inner_left (y i) (x i)

/-- The coordinatewise amplification of endomorphisms is a star-algebra map. -/
def l2AmplifyStarAlgHom (I : Type*) : (E →L[ℂ] E) →⋆ₐ[ℂ] (L2 I E →L[ℂ] L2 I E) where
  toFun := l2Amplify I
  map_one' := ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => rfl)
  map_mul' _ _ := ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => rfl)
  map_zero' := ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => rfl)
  map_add' _ _ := ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => rfl)
  commutes' _ := ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => rfl)
  map_star' T := by
    simpa only [ContinuousLinearMap.star_eq_adjoint] using l2Amplify_adjoint (I := I) T

end InnerProduct

/-- Replace each coordinate by its image under an isometric equivalence. -/
def l2AmplifyEquiv (I : Type*) (e : H ≃ₗᵢ[ℂ] K) : L2 I H ≃ₗᵢ[ℂ] L2 I K where
  toFun := l2Amplify I e.toLinearIsometry.toContinuousLinearMap
  invFun := l2Amplify I e.symm.toLinearIsometry.toContinuousLinearMap
  left_inv v := lp.ext (funext fun i => e.symm_apply_apply (v i))
  right_inv v := lp.ext (funext fun i => e.apply_symm_apply (v i))
  map_add' v w := map_add (l2Amplify I e.toLinearIsometry.toContinuousLinearMap) v w
  map_smul' c v := map_smul (l2Amplify I e.toLinearIsometry.toContinuousLinearMap) c v
  norm_map' v := by
    apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) l2Exponent_pos.ne').mp
    rw [lp.norm_rpow_eq_tsum l2Exponent_pos, lp.norm_rpow_eq_tsum l2Exponent_pos]
    exact tsum_congr fun i : I =>
      congrArg (fun r : ℝ => r ^ ENNReal.toReal 2) (e.norm_map (v i))

@[simp]
theorem l2AmplifyEquiv_apply (e : H ≃ₗᵢ[ℂ] K) (v : L2 I H) (i : I) :
    l2AmplifyEquiv I e v i = e (v i) := rfl

#print axioms l2AmplifyStarAlgHom
#print axioms l2AmplifyEquiv

end Toolkit.Foundations.Operator
