module

public import Papers.DixmierSpectra260926319v2.Certificate.ZeroOneQuotientRetraction
public import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Smooth-event nullity using Pinciroli's Remark 3

The first theorem is the smooth-to-no-law direction of Remark 3, specialized
to equality on Cantor space. The ambient quotient plays no role in it.
The transport and nullity arguments below apply to the measurable-injection
presentation of a smooth piece used at TeX lines 3835–3839.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory Set

local notation "Cantor" => (ℕ → Bool)

/-- R. Pinciroli, *A “Feldman–Moore” representation theorem for countable
Borel equivalence relations on quotient spaces*, Rend. Sem. Mat. Univ. Pol.
Torino 65(3) (2007), Remark 3, pp. 391–392 (Remark 3.3 of arXiv:math/0512626),
forward implication for the smooth equality relation on Cantor space. For each
coordinate, one of the two values is taken almost surely. The sequence of these
values is an atom of measure one. -/
theorem pinciroli2007_remark3_no_zeroOne_nullSingleton_cantor
    (ν : Measure Cantor) [IsProbabilityMeasure ν] [IsZeroOneMeasure ν]
    (hSingleton : ∀ a : Cantor, ν {a} = 0) : False := by
  have h1 (n : ℕ) : ∃ b : Bool, ∀ᵐ x ∂ν, x n = b := by
    have hm (b : Bool) : MeasurableSet {x : Cantor | x n = b} :=
      (measurable_pi_apply (X := fun _ : ℕ ↦ Bool) n) (measurableSet_singleton b)
    rcases ν.zero_one {x : Cantor | x n = true} with h | h
    · refine ⟨false, ?_⟩
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with x hx
      simpa using hx
    · exact ⟨true, (prob_compl_eq_zero_iff (hm true)).mpr h⟩
  choose b hb using h1
  have h2 : ∀ᵐ x ∂ν, x ∈ ({b} : Set Cantor) := by
    filter_upwards [ae_all_iff.mpr hb] with x hx
    exact funext hx
  have h3 : ν {b} = 1 := (mem_ae_iff_prob_eq_one (measurableSet_singleton b)).mp h2
  rw [hSingleton b] at h3
  exact zero_ne_one h3

namespace QuotientRetraction

/-- A measure-one event with a measurable injective classifier yields a
zero–one probability on Cantor space that vanishes on singletons. -/
theorem exists_cantor_zeroOne_law_of_measure_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsZeroOneMeasure μ]
    (hSingleton : ∀ x : Ω, μ {x} = 0)
    {B : Set Ω} (hB : MeasurableSet B) {Z : Type*}
    [MeasurableSpace Z] [MeasurableSpace.CountablySeparated Z]
    (f : B → Z) (hf : Measurable f) (hInject : Function.Injective f)
    (hOne : μ B = 1) :
    ∃ ν : Measure Cantor, IsProbabilityMeasure ν ∧ IsZeroOneMeasure ν ∧
      ∀ a : Cantor, ν {a} = 0 := by
  classical
  obtain ⟨code, hCode, hCodeInject⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Z
  let c : B → Cantor := code ∘ f
  have hc : Measurable c := hCode.comp hf
  have hcInject : Function.Injective c := hCodeInject.comp hInject
  let includeB : B → Ω := Subtype.val
  have hInclude : MeasurableEmbedding includeB := MeasurableEmbedding.subtype_coe hB
  have hRange : range includeB = B := Subtype.range_coe
  let restricted : Measure B := Measure.comap includeB μ
  let ν : Measure Cantor := restricted.map c
  have hLaw (S : Set Cantor) (hS : MeasurableSet S) :
      ν S = μ (includeB '' (c ⁻¹' S)) := by
    change restricted.map c S = μ (includeB '' (c ⁻¹' S))
    rw [Measure.map_apply hc hS]
    exact hInclude.comap_apply μ (c ⁻¹' S)
  refine ⟨ν, ⟨?_⟩, ⟨?_⟩, ?_⟩
  · rw [hLaw univ MeasurableSet.univ, preimage_univ, image_univ, hRange]
    exact hOne
  · intro S hS
    rw [hLaw S hS]
    exact μ.zero_one _
  · intro a
    rw [hLaw {a} (measurableSet_singleton a)]
    by_cases hFiber : (c ⁻¹' {a}).Nonempty
    · obtain ⟨b, hb⟩ := hFiber
      have hbEq : c b = a := hb
      have hSub : includeB '' (c ⁻¹' {a}) ⊆ ({b.val} : Set Ω) := by
        rintro _ ⟨b', hb', rfl⟩
        have hb'Eq : c b' = a := hb'
        have hbb : b' = b := hcInject (hb'Eq.trans hbEq.symm)
        exact mem_singleton_iff.mpr (congrArg includeB hbb)
      refine le_antisymm ?_ (by positivity)
      calc
        μ (includeB '' (c ⁻¹' {a})) ≤ μ {b.val} := measure_mono hSub
        _ = 0 := hSingleton b.val
    · rw [not_nonempty_iff_eq_empty.mp hFiber, image_empty, measure_empty]

/-- The smooth-event nullity step at TeX lines 3835–3839, using Pinciroli's
Cantor specialization after restricting and transporting the law. -/
theorem measure_eq_zero_of_measurable_injection_ambient_via_pinciroli
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [IsZeroOneMeasure μ]
    (hSingleton : ∀ x : Ω, μ {x} = 0)
    {B : Set Ω} (hB : MeasurableSet B) {Z : Type*}
    [MeasurableSpace Z] [MeasurableSpace.CountablySeparated Z]
    (f : B → Z) (hf : Measurable f) (hInject : Function.Injective f) :
    μ B = 0 := by
  rcases μ.zero_one B with hZero | hOne
  · exact hZero
  · obtain ⟨ν, hProb, hZeroOne, hNull⟩ :=
      exists_cantor_zeroOne_law_of_measure_one (μ := μ) hSingleton hB f hf hInject hOne
    letI : IsProbabilityMeasure ν := hProb
    letI : IsZeroOneMeasure ν := hZeroOne
    exact (pinciroli2007_remark3_no_zeroOne_nullSingleton_cantor ν hNull).elim

end QuotientRetraction

end Papers.DixmierSpectra260926319v2.Certificate
