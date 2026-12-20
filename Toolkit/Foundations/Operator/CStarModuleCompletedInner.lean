module

public import Mathlib.Analysis.CStarAlgebra.Module.Defs
public import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# The inner product on a completed Hilbert C*-module

Extend the coefficient-valued inner product to the norm completion. The
extension is continuous, preserves the norm identity, and takes positive
values on the diagonal when the coefficient order is closed.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open Function UniformSpace CStarModule

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

theorem cstarModule_norm_smul_le (a : A) (x : E) :
    ‖a • x‖ ≤ ‖a‖ * ‖x‖ := by
  rw [CStarModule.norm_eq_sqrt_norm_inner_self (A := A) (a • x),
    CStarModule.norm_eq_sqrt_norm_inner_self (A := A) x,
    CStarModule.inner_op_smul_right, CStarModule.inner_op_smul_left]
  calc
    Real.sqrt ‖a * (inner A x x * star a)‖ ≤
        Real.sqrt (‖a‖ ^ 2 * ‖inner A x x‖) := by
      apply Real.sqrt_le_sqrt
      calc
        ‖a * (inner A x x * star a)‖ ≤ ‖a‖ * ‖inner A x x * star a‖ := norm_mul_le _ _
        _ ≤ ‖a‖ * (‖inner A x x‖ * ‖star a‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
        _ = ‖a‖ ^ 2 * ‖inner A x x‖ := by rw [norm_star]; ring
    _ = ‖a‖ * Real.sqrt ‖inner A x x‖ := by
      rw [Real.sqrt_mul (sq_nonneg ‖a‖), Real.sqrt_sq (norm_nonneg a)]

@[simp]
theorem cstarCompletedInner_coe (x y : E) :
    inner A (x : Completion E) (y : Completion E) = inner A x y :=
  (Completion.isDenseInducing_coe.prodMap Completion.isDenseInducing_coe).extend_eq
    (CStarModule.continuous_inner (A := A) (E := E)) (x, y)

theorem continuous_cstarCompletedInner :
    Continuous (uncurry (inner A (E := Completion E))) := by
  let F : E →+ E →+ A :=
    { toFun := fun x => (CStarModule.innerSL (A := A) x).toAddMonoidHom
      map_zero' := by
        ext x
        change inner A (0 : E) x = 0
        exact CStarModule.inner_zero_left
      map_add' := fun x y => by
        ext z
        change inner A (x + y) z = inner A x z + inner A y z
        exact CStarModule.inner_add_left }
  have hF : Continuous (fun p : E × E => F p.1 p.2) :=
    CStarModule.continuous_inner (A := A) (E := E)
  change Continuous
    (((Completion.isDenseInducing_toCompl E).prodMap (Completion.isDenseInducing_toCompl E)).extend
      fun p : E × E => F p.1 p.2)
  exact (Completion.isDenseInducing_toCompl E).extend_Z_bilin
    (Completion.isDenseInducing_toCompl E) hF

theorem norm_eq_sqrt_norm_cstarCompletedInner (x : Completion E) :
    ‖x‖ = Real.sqrt ‖inner A x x‖ := by
  have h : Continuous (fun y : Completion E => inner A y y) :=
    (continuous_cstarCompletedInner (A := A) (E := E)).comp
      (continuous_id.prodMk continuous_id)
  refine Completion.induction_on x
    (isClosed_eq continuous_norm (Real.continuous_sqrt.comp h.norm)) ?_
  intro y
  simpa only [Completion.norm_coe, cstarCompletedInner_coe] using
    CStarModule.norm_eq_sqrt_norm_inner_self (A := A) y

theorem cstarCompletedInner_self_eq_zero (x : Completion E) :
    inner A x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply norm_eq_zero.mp
    rw [norm_eq_sqrt_norm_cstarCompletedInner (A := A), h, norm_zero, Real.sqrt_zero]
  · rintro rfl
    simpa only [Completion.coe_zero, cstarCompletedInner_coe] using
      (cstarCompletedInner_coe (A := A) (0 : E) 0).trans (by simp)

theorem cstarCompletedInner_self_nonneg [OrderClosedTopology A] (x : Completion E) :
    0 ≤ inner A x x := by
  have h : Continuous (fun y : Completion E => inner A y y) :=
    (continuous_cstarCompletedInner (A := A) (E := E)).comp
      (continuous_id.prodMk continuous_id)
  refine Completion.induction_on x (isClosed_le continuous_const h) ?_
  intro y
  rw [cstarCompletedInner_coe]
  exact CStarModule.inner_self_nonneg

@[fun_prop]
theorem continuous_cstarCompletedInner_apply {X : Type*} [TopologicalSpace X]
    {f g : X → Completion E} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => inner A (f x) (g x)) :=
  continuous_cstarCompletedInner.comp (hf.prodMk hg)

/-- Complete a C*-module with the same coefficient algebra and its extended action. -/
def cstarModuleCompletion [UniformContinuousConstSMul A E] [OrderClosedTopology A] :
    CStarModule A (Completion E) where
  inner := inner A
  inner_add_right := by
    intro x y z
    refine Completion.induction_on₃ x y z (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro a b c
    simp only [← Completion.coe_add, cstarCompletedInner_coe, CStarModule.inner_add_right]
  inner_self_nonneg := fun {x} => cstarCompletedInner_self_nonneg x
  inner_self := fun {x} => cstarCompletedInner_self_eq_zero x
  inner_op_smul_right := by
    intro a x y
    have hl : Continuous (fun p : Completion E × Completion E => inner A p.1 (a • p.2)) :=
      continuous_cstarCompletedInner_apply continuous_fst (continuous_snd.const_smul a)
    have hr : Continuous (fun p : Completion E × Completion E => a * inner A p.1 p.2) :=
      continuous_const.mul (continuous_cstarCompletedInner_apply continuous_fst continuous_snd)
    refine Completion.induction_on₂ x y (isClosed_eq hl hr) ?_
    intro b c
    simp only [← Completion.coe_smul, cstarCompletedInner_coe, CStarModule.inner_op_smul_right]
  inner_smul_right_complex := by
    intro c x y
    have hsmul : Continuous (fun p : Completion E × Completion E => c • p.2) :=
      continuous_snd.const_smul c
    have hl : Continuous (fun p : Completion E × Completion E => inner A p.1 (c • p.2)) :=
      continuous_cstarCompletedInner_apply continuous_fst hsmul
    have hinner : Continuous (fun p : Completion E × Completion E => inner A p.1 p.2) :=
      continuous_cstarCompletedInner_apply continuous_fst continuous_snd
    have hr : Continuous (fun p : Completion E × Completion E => c • inner A p.1 p.2) :=
      hinner.const_smul c
    refine Completion.induction_on₂ x y (isClosed_eq hl hr) ?_
    intro a b
    simp only [← Completion.coe_smul, cstarCompletedInner_coe,
      CStarModule.inner_smul_right_complex]
  star_inner := by
    intro x y
    refine Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro a b
    simp only [cstarCompletedInner_coe, CStarModule.star_inner]
  norm_eq_sqrt_norm_inner_self := norm_eq_sqrt_norm_cstarCompletedInner

#print axioms norm_eq_sqrt_norm_cstarCompletedInner
#print axioms cstarModuleCompletion

end Toolkit.Foundations.Operator
