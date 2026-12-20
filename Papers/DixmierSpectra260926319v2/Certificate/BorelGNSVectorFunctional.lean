module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSFirstVector
import Mathlib.Tactic.NormNum

/-!
# The first-vector functional on the representation-code sum

Vector evaluation is continuous in each pointwise-SOT summand.
The distinguished unit vector therefore gives a Borel map into the
normalized quasi-states, and this map recovers a pure state from its
own GNS code. Purity of the output on arbitrary irreducible codes is
a separate assertion.
-/

@[expose] public section

open InnerProductSpace

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed
open CollapseS2FixedDimensionRepresentationSpace

universe u v

variable {A : Type u} [CStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The vector functional on the algebra, bundled in the weak dual. -/
noncomputable def repOnVectorFunctional (π : RepOn A H) (w : H) : WeakDual ℂ A := by
  let P : A →L[ℂ] (H →L[ℂ] H) :=
    { toFun := π
      map_add' := map_add π
      map_smul' := map_smul π
      cont := by
        let _ := NonUnitalStarAlgHom.instContinuousLinearMapClassComplex
          (F := A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
        change Continuous (π.toNonUnitalStarAlgHom : A → H →L[ℂ] H)
        exact map_continuous _ }
  exact StrongDual.toWeakDual ((innerSL ℂ w).comp ((ContinuousLinearMap.apply ℂ H w).comp P))

/-- The weak-dual functional evaluates as the usual vector coefficient. -/
theorem repOnVectorFunctional_apply (π : RepOn A H) (w : H) (a : A) :
    repOnVectorFunctional π w a = inner ℂ w (π a w) := by
  rfl

/-- A unit vector in a unital representation gives a normalized quasi-state. -/
noncomputable def repOnVectorState (π : RepOn A H) (w : H) (hw : ‖w‖ = 1) :
    normalizedQuasiStateSpace A := by
  refine ⟨repOnVectorFunctional π w, ⟨?_, ?_⟩, ?_⟩
  · intro a
    have hSquare :
        repOnVectorFunctional π w (star a * a) = inner ℂ (π a w) (π a w) := by
      rw [repOnVectorFunctional_apply, map_mul, map_star, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rw [hSquare]
    exact ⟨inner_self_nonneg (𝕜 := ℂ), inner_self_im (𝕜 := ℂ) _⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    change ‖repOnVectorFunctional π w a‖ ≤ 1 * ‖a‖
    rw [repOnVectorFunctional_apply]
    calc
      _ ≤ ‖w‖ * ‖π a w‖ := norm_inner_le_norm _ _
      _ ≤ ‖w‖ * (‖π a‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left ((π a).le_opNorm w) (norm_nonneg _)
      _ ≤ ‖w‖ * (‖a‖ * ‖w‖) := by
        have hNorm : ‖π a‖ ≤ ‖a‖ := NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom a
        gcongr
      _ = 1 * ‖a‖ := by simp only [hw, mul_one]
  · rw [repOnVectorFunctional_apply, map_one, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K, hw] <;> simp

/-- The same coefficient identity holds for the bundled normalized quasi-state. -/
theorem repOnVectorState_apply (π : RepOn A H) (w : H) (hw : ‖w‖ = 1) (a : A) :
    (repOnVectorState π w hw).val a = inner ℂ w (π a w) :=
  repOnVectorFunctional_apply π w a

/-- The vector-state map is continuous from pointwise SOT to the weak-star topology. -/
theorem continuous_repOnVectorState (w : H) (hw : ‖w‖ = 1) :
    letI : TopologicalSpace (RepOn A H) := pointwiseSOTTopology A H
    Continuous (fun π : RepOn A H => repOnVectorState π w hw) := by
  letI : TopologicalSpace (RepOn A H) := pointwiseSOTTopology A H
  apply continuous_induced_rng.mpr
  apply WeakDual.continuous_of_continuous_eval
  intro a
  have hEval : Continuous (pointwiseSOTEval A H) := continuous_induced_dom
  have hAt : Continuous (fun π : RepOn A H => π a w) :=
    (continuous_apply w).comp ((continuous_apply a).comp hEval)
  let coefficient : RepOn A H → ℂ :=
    (innerSL ℂ w : H → ℂ) ∘ (fun π : RepOn A H => π a w)
  have hCoefficient : Continuous coefficient := (innerSL ℂ w).continuous.comp hAt
  have hEq : (fun π : RepOn A H => (repOnVectorState π w hw).val a) = coefficient := by
    funext π
    change (repOnVectorState π w hw).val a = innerSL ℂ w (π a w)
    exact (repOnVectorState_apply π w hw a).trans (innerSL_apply_apply ℂ w (π a w)).symm
  change Continuous (fun π : RepOn A H => (repOnVectorState π w hw).val a)
  rw [hEq]
  exact hCoefficient

/-- The fixed first basis vector has norm one. -/
theorem norm_gnsPositiveDimensionFirstVector (i : Option ℕ) :
    ‖gnsPositiveDimensionFirstVector i‖ = 1 := by
  unfold gnsPositiveDimensionFirstVector
  rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one]

/-- The first-coordinate normalized quasi-state of a code. -/
noncomputable def gnsCodeFirstVectorState (π : GNSIrreducibleCodeSum A) :
    normalizedQuasiStateSpace A :=
  repOnVectorState π.2.val (gnsPositiveDimensionFirstVector π.1)
    (norm_gnsPositiveDimensionFirstVector π.1)

/-- Each normalized vector state has the same evaluated coefficient as the original code. -/
theorem gnsCodeFirstVectorState_apply (π : GNSIrreducibleCodeSum A) (a : A) :
    (gnsCodeFirstVectorState π).val a = gnsCodeFirstVectorValue π a :=
  repOnVectorState_apply π.2.val _ _ a

/-- The first-coordinate vector-state map on the irreducible sum is Borel. -/
theorem measurable_gnsCodeFirstVectorState [MeasurableSpace (WeakDual ℂ A)]
    [BorelSpace (WeakDual ℂ A)] :
    Measurable (gnsCodeFirstVectorState (A := A)) := by
  apply measurable_gnsIrreducibleCodeSum_of_fibers
  intro i
  let H := GNSModel (GNSPositiveDimensionIndex i)
  letI : TopologicalSpace (RepOn A H) := pointwiseSOTTopology A H
  letI : MeasurableSpace (RepOn A H) := borel (RepOn A H)
  letI : BorelSpace (RepOn A H) := ⟨rfl⟩
  exact ((continuous_repOnVectorState (A := A) (gnsPositiveDimensionFirstVector i)
    (norm_gnsPositiveDimensionFirstVector i)).measurable).comp measurable_subtype_coe

/-- The first-coordinate state of the assigned GNS code equals the original
functional, when the dense sequence begins with the unit. -/
theorem gnsCodeFirstVectorState_pureStateGNSCodeMap (a : ℕ → A) (ha : DenseRange a)
    (hUnit : a 0 = 1) (f : {f : WeakDual ℂ A // IsPureState f}) :
    (gnsCodeFirstVectorState (pureStateGNSCodeMap a ha f)).val = f.val := by
  apply WeakDual.toStrongDual.injective
  apply ContinuousLinearMap.ext
  intro b
  exact (gnsCodeFirstVectorState_apply _ b).trans
    (pureStateGNSCodeMap_firstVectorValue a ha hUnit f b)

end Papers.DixmierSpectra260926319v2.Certificate
