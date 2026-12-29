module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSIdealistic
public import Papers.DixmierSpectra260926319v2.Certificate.UniversalSimpleSpectrum

/-!
# Strongly idealistic relations below strongly idealistic relations

A Borel equivalence relation that embeds in a strongly idealistic one with Borel lifts in both
directions is strongly idealistic. Hence the equivalence of the pure states of a separable
C*-algebra, with or without unit, is strongly idealistic.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace Toolkit.Tricks.Analysis.Normed

universe u v w

attribute [local instance] weakDualBorel borelSpace_weakDualBorel polishSpace_pureStateWeakStar

/-- Let [φ map equivalent points to equivalent points](hyp:hφQ), and let ψ [map each point
equivalent to φ(x) to a point equivalent to x](hyp:hψQ), where [φ](hyp:hφ) and [ψ](hyp:hψ) are
Borel. If [the second relation is strongly idealistic](hyp:hE), then [so is the first](goal). -/
theorem StronglyIdealistic.of_maps {X : Type u} {Y : Type v} [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] {E : Setoid X} {E' : Setoid Y} {φ : X → Y}
    {ψ : Y → X} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hφQ : ∀ x x', E.r x x' → E'.r (φ x) (φ x'))
    (hψQ : ∀ x y, E'.r (φ x) y → E.r x (ψ y)) (hE : StronglyIdealistic.{v, max u w} E') :
    StronglyIdealistic.{u, w} E := by
  obtain ⟨I, hI⟩ := hE
  refine ⟨{
    small := fun x A ↦ I.small (φ x) (ψ ⁻¹' A)
    empty_small := fun x ↦ I.empty_small (φ x)
    small_mono := fun x {A B} h ↦ I.small_mono (φ x) (preimage_mono h)
    small_iUnion := fun x A h ↦ by
      rw [preimage_iUnion]
      exact I.small_iUnion (φ x) _ h
    class_invariant := fun {x y} h A ↦ I.class_invariant (hφQ x y h) _
    class_proper := fun x h ↦ I.class_proper (φ x) (I.small_mono (φ x) (hψQ x) h)
    class_trace := fun x A ↦ by
      have h1 : ψ ⁻¹' A ∩ {y | E'.r (φ x) y} ⊆ ψ ⁻¹' (A ∩ {y | E.r x y}) :=
        fun y hy ↦ ⟨hy.1, hψQ x y hy.2⟩
      exact ⟨fun h ↦ (I.class_trace (φ x) (ψ ⁻¹' A)).mp (I.small_mono (φ x) h1 h),
        I.small_mono (φ x) (preimage_mono inter_subset_left)⟩ }, fun Z _ _ R hR ↦ ?_⟩
  have h1 : MeasurableSet {q : (Y × (X × Z)) × Y | (q.1.2, ψ q.2) ∈ R} :=
    ((measurable_snd.comp measurable_fst).prodMk (hψ.comp measurable_snd)) hR
  exact ((hφ.comp measurable_fst).prodMk measurable_id) (hI (X × Z) _ h1)

/-- [A relation that embeds with Borel lifts](hyp:F) in [a strongly idealistic one](hyp:hR) [is
strongly idealistic](goal). -/
theorem stronglyIdealistic_of_classwiseEmbedding {X : Type u} {Y : Type v} [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
    (F : ClasswiseBorelEmbedding P R) (hR : StronglyIdealistic.{v, max u w} R.relation) :
    StronglyIdealistic.{u, w} P.relation := by
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨{
      small := fun x ↦ hX.elim x
      empty_small := fun x ↦ hX.elim x
      small_mono := fun x ↦ hX.elim x
      small_iUnion := fun x ↦ hX.elim x
      class_invariant := fun {x} ↦ hX.elim x
      class_proper := fun x ↦ hX.elim x
      class_trace := fun x ↦ hX.elim x }, fun Z _ _ _ _ ↦ ?_⟩
    convert MeasurableSet.empty
    exact eq_empty_of_forall_notMem fun p ↦ hX.elim p.1
  refine StronglyIdealistic.of_maps F.measurable_forwardLift (F.measurable_totalInverseLift hX)
    (fun x x' h ↦ ?_) (fun x y h ↦ ?_) hR
  · refine R.quotientMap_eq_iff.mp ?_
    rw [F.forwardLift_quotient, F.forwardLift_quotient, P.quotientMap_eq_iff.mpr h]
  · have h1 : R.quotientMap y = F.map (P.quotientMap x) :=
      (R.quotientMap_eq_iff.mpr h).symm.trans (F.forwardLift_quotient x)
    refine P.quotientMap_eq_iff.mp ?_
    rw [F.totalInverseLift_eq hX ⟨y, P.quotientMap x, h1.symm⟩, F.inverseLift_quotient]
    refine F.map_embedding.injective ?_
    have h2 (z) : (F.map_embedding.equivRange z).val = F.map z := by
      rw [MeasurableEmbedding.equivRange_apply]
    rw [← h2 (F.map_embedding.equivRange.symm _), MeasurableEquiv.apply_symm_apply]
    exact h1.symm

/-- [The equivalence of the pure states of a separable C*-algebra, with or without unit, is
strongly idealistic](goal). -/
theorem stronglyIdealistic_pureStateGNSSetoid_nonUnital (A : Type u) [NonUnitalCStarAlgebra A]
    [SeparableSpace A] : StronglyIdealistic.{u, w} (pureStateGNSSetoid A) := by
  let _ : PolishSpace (Unitization ℂ A) := polishSpace_complexUnitization
  obtain ⟨F⟩ := spectrumBorelEmbeds_unitization A
  exact stronglyIdealistic_of_classwiseEmbedding F
    (stronglyIdealistic_pureStateGNSSetoid (Unitization ℂ A))

end Papers.DixmierSpectra260926319v2.Certificate
