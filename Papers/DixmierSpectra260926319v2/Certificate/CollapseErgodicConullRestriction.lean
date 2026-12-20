module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Restriction of an ergodic action to a conull subaction

The inclusion of a measurable conull subaction identifies its comap measure
with the ambient measure after pushforward. Transport of the action uses
the fact that this inclusion commutes with scalar multiplication.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter MeasureTheory Set
open scoped MeasureTheory

variable {G X : Type*} [SMul G X] [MeasurableSpace X] {μ : Measure X}

/-- The inclusion of a measurable conull carrier preserves its comap measure. -/
theorem collapse_subMulAction_measurePreserving_val
    (C : SubMulAction G X) (hC : MeasurableSet (C : Set X))
    (hConull : ∀ᵐ x ∂μ, x ∈ (C : Set X)) :
    MeasurePreserving (Subtype.val : C → X) (μ.comap (Subtype.val : C → X)) μ := by
  refine ⟨measurable_subtype_coe, ?_⟩
  exact (map_comap_subtype_coe hC μ).trans (Measure.restrict_eq_self_of_ae_mem hConull)

/-- On the conull subaction, each ambient measure-preserving map remains measure preserving. -/
theorem collapse_subMulAction_measurePreserving_smul
    (C : SubMulAction G X) (hC : MeasurableSet (C : Set X))
    (hConull : ∀ᵐ x ∂μ, x ∈ (C : Set X)) (g : G)
    (hAmbient : MeasurePreserving (fun x : X => g • x) μ μ) :
    MeasurePreserving (fun x : C => g • x)
      (μ.comap (Subtype.val : C → X)) (μ.comap (Subtype.val : C → X)) := by
  let val : C → X := Subtype.val
  let ν : Measure C := μ.comap val
  let f (x : C) : C := g • x
  let F (x : X) : X := g • x
  change MeasurePreserving f ν ν
  have he : MeasurableEmbedding val := MeasurableEmbedding.subtype_coe hC
  have hVal : MeasurePreserving val ν μ :=
    collapse_subMulAction_measurePreserving_val C hC hConull
  have hF : MeasurePreserving F μ μ := hAmbient
  have hf : Measurable f := by
    have h : Measurable (fun x : C => F (val x)) := hF.measurable.comp hVal.measurable
    exact h.subtype_mk (h := fun x => (f x).property)
  refine ⟨hf, he.map_injective ?_⟩
  calc
    (ν.map f).map val = ν.map (val ∘ f) := Measure.map_map hVal.measurable hf
    _ = ν.map (F ∘ val) := rfl
    _ = (ν.map val).map F := (Measure.map_map hF.measurable hVal.measurable).symm
    _ = ν.map val := by rw [hVal.map_eq, hF.map_eq]

/-- The comap measure of a conull carrier in a probability space is a probability measure. -/
theorem collapse_subMulAction_isProbabilityMeasure [IsProbabilityMeasure μ]
    (C : SubMulAction G X) (hC : MeasurableSet (C : Set X))
    (hConull : ∀ᵐ x ∂μ, x ∈ (C : Set X)) :
    IsProbabilityMeasure (μ.comap (Subtype.val : C → X)) := by
  have he : MeasurableEmbedding (Subtype.val : C → X) := MeasurableEmbedding.subtype_coe hC
  apply he.isProbabilityMeasure_comap
  filter_upwards [hConull] with x hx
  exact ⟨⟨x, hx⟩, rfl⟩

/-- Ambient ergodicity descends to a measurable conull subaction. -/
theorem collapse_subMulAction_ergodicSMul [ErgodicSMul G X μ]
    (C : SubMulAction G X) (hC : MeasurableSet (C : Set X))
    (hConull : ∀ᵐ x ∂μ, x ∈ (C : Set X)) :
    ErgodicSMul G C (μ.comap (Subtype.val : C → X)) := by
  let val : C → X := Subtype.val
  let ν : Measure C := μ.comap val
  change ErgodicSMul G C ν
  have he : MeasurableEmbedding val := MeasurableEmbedding.subtype_coe hC
  have hVal : MeasurePreserving val ν μ :=
    collapse_subMulAction_measurePreserving_val C hC hConull
  have hMeasurePreimage (s : Set X) : ν (val ⁻¹' s) = μ s := by
    rw [← he.map_apply ν s, hVal.map_eq]
  refine { toSMulInvariantMeasure := ?_, aeconst_of_forall_preimage_smul_ae_eq := ?_ }
  · refine ⟨?_⟩
    intro g s hs
    let t : Set X := val '' s
    have ht : MeasurableSet t := he.measurableSet_image.2 hs
    have hp : val ⁻¹' t = s := he.injective.preimage_image s
    calc
      ν ((fun x : C => g • x) ⁻¹' s) =
          ν ((fun x : C => g • x) ⁻¹' (val ⁻¹' t)) := by rw [hp]
      _ = ν (val ⁻¹' ((fun x : X => g • x) ⁻¹' t)) := rfl
      _ = μ ((fun x : X => g • x) ⁻¹' t) := hMeasurePreimage _
      _ = μ t := SMulInvariantMeasure.measure_preimage_smul g ht
      _ = ν s := (he.comap_apply μ s).symm
  · intro s hs hInvariant
    let t : Set X := val '' s
    have ht : MeasurableSet t := he.measurableSet_image.2 hs
    have hp : val ⁻¹' t = s := he.injective.preimage_image s
    have hMem (x : C) : (val x ∈ t) = (x ∈ s) := congrFun hp x
    have hLift (g : G) : (fun x : X => g • x) ⁻¹' t =ᵐ[μ] t := by
      rw [← hVal.map_eq]
      apply he.ae_map_iff.mpr
      filter_upwards [hInvariant g] with x hx
      change (g • x ∈ s) = (x ∈ s) at hx
      change (val (g • x) ∈ t) = (val x ∈ t)
      exact (hMem (g • x)).trans (hx.trans (hMem x).symm)
    have hConst : EventuallyConst t (ae μ) :=
      ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := G) ht hLift
    simpa only [hp] using (hVal.aeconst_preimage ht.nullMeasurableSet).mpr hConst

end Papers.DixmierSpectra260926319v2.Certificate
