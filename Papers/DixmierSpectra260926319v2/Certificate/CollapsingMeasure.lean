module

public import Papers.DixmierSpectra260926319v2.Certificate.StrictBorelComparison
public import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Collapsing measures

A probability ν on a standard Borel space with an equivalence relation Q collapses to an
equivalence relation E if the classes of Q are null and every Borel homomorphism from Q to E,
defined on a Borel set of positive measure, sends almost all points of the set to one class of E.
Then the restriction of Q to a Borel set of positive measure is not Borel reducible to E.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory Set

variable {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace W]

/-- [The classes of Q are null, and each Borel homomorphism from Q to E on a set of positive measure
is essentially constant modulo E](goal). -/
structure CollapsingMeasure (ν : Measure Y) (Q : Y → Y → Prop) (E : Z → Z → Prop) : Prop where
  null_class (y : Y) : ν {z | Q z y} = 0
  collapse (S : Set Y) (hS : MeasurableSet S) (hpos : 0 < ν S) (f : S → Z) (hf : Measurable f)
    (hom : ∀ y z : S, Q y z → E (f y) (f z)) :
    ∃ p, ∀ᵐ y : S ∂ν.comap Subtype.val, E (f y) p

namespace CollapsingMeasure

variable {ν : Measure Y} {Q : Y → Y → Prop} {E : Z → Z → Prop}

/-- [Borel homomorphisms on the whole space](hyp:hf,hom) [are essentially constant](goal). -/
theorem ae_equivalent [NeZero ν] (h : CollapsingMeasure ν Q E) (f : Y → Z) (hf : Measurable f)
    (hom : ∀ y z, Q y z → E (f y) (f z)) : ∃ p, ∀ᵐ y ∂ν, E (f y) p := by
  obtain ⟨p, hp⟩ := h.collapse univ MeasurableSet.univ (Measure.measure_univ_pos.mpr (NeZero.ne ν))
    (fun y ↦ f y) (hf.comp measurable_subtype_coe) fun y z ↦ hom y z
  have h1 := (ae_restrict_iff_subtype MeasurableSet.univ (p := fun y ↦ E (f y) p)).2 hp
  rw [Measure.restrict_univ] at h1
  exact ⟨p, h1⟩

/-- [On a Borel set of positive measure](hyp:hS,hpos) [Q is not Borel reducible to E](goal). -/
theorem not_borelReduces_restrict (h : CollapsingMeasure ν Q E) (hE : Equivalence E) {S : Set Y}
    (hS : MeasurableSet S) (hpos : 0 < ν S) : ¬ BorelReduces (fun y z : S ↦ Q y z) E := by
  rintro ⟨f, hf, hfQ⟩
  obtain ⟨p, hp⟩ := h.collapse S hS hpos f hf fun y z ↦ (hfQ y z).mp
  have hemb : MeasurableEmbedding (Subtype.val : S → Y) := MeasurableEmbedding.subtype_coe hS
  have hmass : ν.comap (Subtype.val : S → Y) univ = ν S := by
    rw [hemb.comap_apply, image_univ, Subtype.range_coe]
  have hne : ν.comap (Subtype.val : S → Y) ≠ 0 := fun h0 ↦ by
    rw [h0, Measure.coe_zero, Pi.zero_apply] at hmass
    exact hpos.ne hmass
  have : (ae (ν.comap (Subtype.val : S → Y))).NeBot := ae_neBot.mpr hne
  obtain ⟨y₀, hy₀⟩ := hp.exists
  have h1 : ∀ᵐ y : S ∂ν.comap Subtype.val, Q y y₀ := hp.mono fun y hy ↦
    (hfQ y y₀).mpr (hE.trans hy (hE.symm hy₀))
  have h2 : ∀ᵐ y : S ∂ν.comap Subtype.val, ¬ Q y y₀ := by
    refine measure_mono_null (t := {y : S | Q y y₀}) (fun y hy ↦ not_not.mp hy) ?_
    rw [hemb.comap_apply]
    refine measure_mono_null (t := {z | Q z y₀}) ?_ (h.null_class y₀)
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  obtain ⟨y, hy, hny⟩ := (h1.and h2).exists
  exact hny hy

/-- [Q is not Borel reducible to E](goal). -/
theorem not_borelReduces [NeZero ν] (h : CollapsingMeasure ν Q E) (hE : Equivalence E) :
    ¬ BorelReduces Q E := by
  rintro ⟨f, hf, hfQ⟩
  exact h.not_borelReduces_restrict hE MeasurableSet.univ
    (Measure.measure_univ_pos.mpr (NeZero.ne ν))
    ⟨fun y ↦ f y, hf.comp measurable_subtype_coe, fun y z ↦ hfQ y z⟩

/-- A collapsing measure for E is [collapsing for every relation](goal) that is [Borel reducible to
E](hyp:hFE). -/
theorem of_borelReduces (h : CollapsingMeasure ν Q E) {F : W → W → Prop}
    (hFE : BorelReduces F E) (hE : Equivalence E) : CollapsingMeasure ν Q F where
  null_class := h.null_class
  collapse S hS hpos f hf hom := by
    obtain ⟨g, hg, hgF⟩ := hFE
    obtain ⟨p, hp⟩ := h.collapse S hS hpos (g ∘ f) (hg.comp hf)
      fun y z hyz ↦ (hgF _ _).mp (hom y z hyz)
    by_cases hne : (ae (ν.comap (Subtype.val : S → Y))).NeBot
    · obtain ⟨y₀, hy₀⟩ := hp.exists
      exact ⟨f y₀, hp.mono fun y hy ↦ (hgF _ _).mpr (hE.trans hy (hE.symm hy₀))⟩
    · have h0 : ν.comap (Subtype.val : S → Y) = 0 := by
        rwa [ae_neBot, not_not] at hne
      obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hpos.ne'
      exact ⟨f ⟨y, hy⟩, by rw [h0]; exact ae_zero.symm ▸ Filter.eventually_bot⟩

/-- The image of a collapsing measure under [a measurable embedding](hyp:hi) [that reduces Q to
R](hyp:hQR) is [collapsing](goal). -/
theorem map {R : X → X → Prop} (h : CollapsingMeasure ν Q E) {i : Y → X}
    (hi : MeasurableEmbedding i) (hR : Equivalence R) (hQR : ∀ y z, Q y z ↔ R (i y) (i z)) :
    CollapsingMeasure (ν.map i) R E where
  null_class x := by
    rw [hi.map_apply]
    by_cases hne : (i ⁻¹' {z | R z x}).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hne
      exact measure_mono_null (fun y hy ↦ (hQR y y₀).mpr (hR.trans hy (hR.symm hy₀)))
        (h.null_class y₀)
    · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]
  collapse S hS hpos f hf hom := by
    rw [hi.map_apply] at hpos
    let j (y : i ⁻¹' S) : S := ⟨i y, y.property⟩
    have hj : Measurable j := (hi.measurable.comp measurable_subtype_coe).subtype_mk
    obtain ⟨p, hp⟩ := h.collapse (i ⁻¹' S) (hi.measurable hS) hpos (f ∘ j) (hf.comp hj)
      fun y z hyz ↦ hom _ _ ((hQR y z).mp hyz)
    refine ⟨p, ?_⟩
    let P (x : X) : Prop := ∀ hx : x ∈ S, E (f ⟨x, hx⟩) p
    have h1 : ∀ᵐ y ∂ν.restrict (i ⁻¹' S), P (i y) :=
      (ae_restrict_iff_subtype (hi.measurable hS) (p := fun y ↦ P (i y))).2
        (hp.mono fun y hy _ ↦ hy)
    have h2 : ∀ᵐ y ∂ν, P (i y) := ((ae_restrict_iff' (hi.measurable hS)).1 h1).mono
      fun y hy hyS ↦ hy hyS hyS
    have h3 : ∀ᵐ x ∂ν.map i, P x := (hi.ae_map_iff (p := P)).mpr h2
    exact ((ae_restrict_iff_subtype hS (p := P)).1 (ae_restrict_of_ae h3)).mono
      fun y hy ↦ hy y.property

end CollapsingMeasure

end Papers.DixmierSpectra260926319v2.Certificate
