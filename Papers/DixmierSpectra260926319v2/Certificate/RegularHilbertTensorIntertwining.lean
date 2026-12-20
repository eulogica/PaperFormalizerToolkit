module

public import Papers.DixmierSpectra260926319v2.Certificate.RegularHilbertTensor
public import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Regular Hilbert tensor intertwining

Conjugation by the completed scalar-to-Hilbert-valued tensor identification
turns the completed tensor products of the regular diagonal and regular
shift operators into their pointwise Hilbert-valued forms.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open UniformSpace
open scoped ENNReal TensorProduct

variable {Γ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "L2" => CrossedPointL2 Γ
local notation "L2H" => lp (fun _ : Γ => H) 2
local notation "AlgTensor" => L2 ⊗[ℂ] H
local notation "CompletedTensor" => Completion AlgTensor
local notation "U" => (regularHilbertTensorEquiv (Γ := Γ) (H := H))

/-- The completed tensor operator, viewed on the Hilbert-valued regular space. -/
noncomputable def regularHilbertTensorConjugate
    (S : L2 →L[ℂ] L2) (T : H →L[ℂ] H) : L2H →L[ℂ] L2H :=
  (U).toLinearIsometry.toContinuousLinearMap.comp
    ((TensorProduct.mapL S T).completion.comp (U).symm.toLinearIsometry.toContinuousLinearMap)

@[simp] theorem regularHilbertTensorConjugate_apply_coe
    (S : L2 →L[ℂ] L2) (T : H →L[ℂ] H) (a : AlgTensor) :
    regularHilbertTensorConjugate S T (U (a : CompletedTensor)) =
      U ((TensorProduct.mapL S T a : AlgTensor) : CompletedTensor) := by
  change U ((TensorProduct.mapL S T).completion ((U).symm (U (a : CompletedTensor)))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, ContinuousLinearMap.completion_apply_coe]

@[simp] theorem regularHilbertTensorConjugate_tmul_apply
    (S : L2 →L[ℂ] L2) (T : H →L[ℂ] H) (f : L2) (v : H) (t : Γ) :
    regularHilbertTensorConjugate S T (U ((f ⊗ₜ[ℂ] v : AlgTensor) : CompletedTensor)) t =
      (S f) t • T v := by
  rw [regularHilbertTensorConjugate_apply_coe, TensorProduct.mapL_tmul,
    regularHilbertTensorEquiv_tmul_apply]

private theorem regularHilbertTensorConjugate_apply_eq_of_tmul
    (S : L2 →L[ℂ] L2) (T : H →L[ℂ] H) (t : Γ) (J : L2H →L[ℂ] H)
    (h : ∀ (f : L2) (v : H), (S f) t • T v =
      J (U ((f ⊗ₜ[ℂ] v : AlgTensor) : CompletedTensor))) (w : L2H) :
    regularHilbertTensorConjugate S T w t = J w := by
  let Uclm : CompletedTensor →L[ℂ] L2H := (U).toLinearIsometry.toContinuousLinearMap
  let ev : L2H →L[ℂ] H := lp.evalCLM ℂ (fun _ : Γ => H) 2 t
  let L : CompletedTensor →L[ℂ] H := ev.comp ((regularHilbertTensorConjugate S T).comp Uclm)
  let R : CompletedTensor →L[ℂ] H := J.comp Uclm
  have hDense (a : CompletedTensor) : L a = R a := by
    refine Completion.induction_on a (isClosed_eq L.continuous R.continuous) ?_
    intro b
    refine TensorProduct.induction_on b ?_ ?_ ?_
    · simp only [Completion.coe_zero, map_zero]
    · intro f v
      change regularHilbertTensorConjugate S T
          (U ((f ⊗ₜ[ℂ] v : AlgTensor) : CompletedTensor)) t =
        J (U ((f ⊗ₜ[ℂ] v : AlgTensor) : CompletedTensor))
      rw [regularHilbertTensorConjugate_tmul_apply]
      exact h f v
    · intro a b ha hb
      simp only [Completion.coe_add, map_add, ha, hb]
  have hh := hDense ((U).symm w)
  change regularHilbertTensorConjugate S T (U ((U).symm w)) t = J (U ((U).symm w)) at hh
  simpa only [LinearIsometryEquiv.apply_symm_apply] using hh

/-- The amplified diagonal applies the representation operator at each
coordinate and multiplies it by the scalar diagonal coefficient. -/
theorem regularHilbertTensorConjugate_diagonal_apply
    {X : Type*} [SMul Γ X] [TopologicalSpace X] [CompactSpace X]
    (x : X) (f : C(X, ℂ)) (T : H →L[ℂ] H) (v : L2H) (t : Γ) :
    regularHilbertTensorConjugate (regularPointDiagonal x f) T v t =
      f (t • x) • T (v t) := by
  let ev : L2H →L[ℂ] H := lp.evalCLM ℂ (fun _ : Γ => H) 2 t
  let J : L2H →L[ℂ] H := f (t • x) • (T.comp ev)
  change regularHilbertTensorConjugate (regularPointDiagonal x f) T v t = J v
  refine regularHilbertTensorConjugate_apply_eq_of_tmul _ T t J ?_ v
  intro u w
  change (regularPointDiagonal x f u) t • T w =
    f (t • x) • T ((U ((u ⊗ₜ[ℂ] w : AlgTensor) : CompletedTensor)) t)
  rw [regularPointDiagonal_apply, regularHilbertTensorEquiv_tmul_apply, map_smul T (u t) w, mul_smul]

/-- The scalar regular left shift tensored with the identity becomes the
same coordinate reindexing on the Hilbert-valued sum. -/
theorem regularHilbertTensorConjugate_leftShift_apply [Group Γ]
    (g : Γ) (v : L2H) (t : Γ) :
    regularHilbertTensorConjugate (regularPointLeftShift Γ g).toLinearIsometry.toContinuousLinearMap
        (ContinuousLinearMap.id ℂ H) v t = v (g⁻¹ * t) := by
  let S : L2 →L[ℂ] L2 := (regularPointLeftShift Γ g).toLinearIsometry.toContinuousLinearMap
  let J : L2H →L[ℂ] H := lp.evalCLM ℂ (fun _ : Γ => H) 2 (g⁻¹ * t)
  change regularHilbertTensorConjugate S (ContinuousLinearMap.id ℂ H) v t = J v
  refine regularHilbertTensorConjugate_apply_eq_of_tmul S (ContinuousLinearMap.id ℂ H)
    t J ?_ v
  intro u w
  change regularPointLeftShift Γ g u t • w =
    (U ((u ⊗ₜ[ℂ] w : AlgTensor) : CompletedTensor)) (g⁻¹ * t)
  rw [regularPointLeftShift_apply, regularHilbertTensorEquiv_tmul_apply]

end Papers.DixmierSpectra260926319v2.Certificate
