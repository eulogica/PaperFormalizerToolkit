module

public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne

/-!
# A measurable section from a family of zero-one probabilities

The CH successor restricts the old laws to the conull complement of the
smooth locus and pushes them to the new good closures. Their Dirac points
give a measurable right inverse of the forgetful label map.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set MeasureTheory

/-- The Dirac point of each zero-one probability is measurable in the parameter
when evaluation on every measurable set is measurable. -/
theorem exists_measurable_dirac_parameter
    {T S : Type*} [MeasurableSpace T] [MeasurableSpace S] [StandardBorelSpace S]
    (ν : T → Measure S) (hProb : ∀ t, IsProbabilityMeasure (ν t))
    (hZeroOne : ∀ t, IsZeroOneMeasure (ν t))
    (hEval : ∀ B, MeasurableSet B → Measurable (fun t => ν t B)) :
    ∃ s : T → S, Measurable s ∧ ∀ t, ν t = Measure.dirac (s t) := by
  classical
  have hDirac (t : T) : ∃ x, ν t = Measure.dirac x := by
    letI := hProb t
    letI := hZeroOne t
    exact IsZeroOneMeasure.exists_eq_dirac
  choose s hs using hDirac
  refine ⟨s, ?_, hs⟩
  intro B hB
  have hPreimage : s ⁻¹' B = {t | ν t B = 1} := by
    ext t
    change s t ∈ B ↔ ν t B = 1
    rw [hs t]
    by_cases h : s t ∈ B <;> simp [Measure.dirac_apply, h]
  rw [hPreimage]
  exact measurableSet_eq_fun (hEval B hB) measurable_const

/-- If the laws give full mass to their label fibers, their Dirac points
respect those labels. -/
theorem exists_measurable_rightInverse_of_zeroOne_family
    {T S : Type*} [MeasurableSpace T] [MeasurableSpace S] [StandardBorelSpace S]
    (r : S → T) (ν : T → Measure S) (hProb : ∀ t, IsProbabilityMeasure (ν t))
    (hZeroOne : ∀ t, IsZeroOneMeasure (ν t))
    (hEval : ∀ B, MeasurableSet B → Measurable (fun t => ν t B))
    (hFiber : ∀ t, ν t (r ⁻¹' {t}) = 1) :
    ∃ s : T → S, Measurable s ∧ Function.RightInverse s r := by
  classical
  obtain ⟨s, hs, hDirac⟩ := exists_measurable_dirac_parameter ν hProb hZeroOne hEval
  refine ⟨s, hs, fun t => ?_⟩
  change r (s t) = t
  by_contra h
  have hMass := hFiber t
  have hNotMem : s t ∉ r ⁻¹' {t} := fun hMem => h (mem_singleton_iff.mp hMem)
  rw [hDirac t, Measure.dirac_apply, indicator_of_notMem hNotMem] at hMass
  exact zero_ne_one hMass

/-- The conull part of each old law pushes to a Dirac law on the new
closures. Its point is a Borel section of the new-to-old label map. -/
theorem exists_measurable_rightInverse_of_conull_zeroOne_pushforward
    {Q T S : Type*} [MeasurableSpace Q] [MeasurableSpace T]
    [MeasurableSingletonClass T] [MeasurableSpace S] [StandardBorelSpace S]
    {U : Set Q} (hU : MeasurableSet U)
    {c : Q → T} (hc : Measurable c) {C : U → S} (hC : Measurable C)
    {r : S → T} (hr : Measurable r) (hFactor : ∀ x : U, r (C x) = c x)
    (ν : T → Measure Q) (hZeroOne : ∀ t, IsZeroOneMeasure (ν t))
    (hEval : ∀ B, MeasurableSet B → Measurable (fun t => ν t B))
    (hConull : ∀ t, ν t U = 1) (hFiber : ∀ t, ν t (c ⁻¹' {t}) = 1) :
    ∃ s : T → S, Measurable s ∧ Function.RightInverse s r := by
  let ι : U → Q := Subtype.val
  have hι : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe hU
  let ν' : T → Measure S := fun t => Measure.map C (Measure.comap ι (ν t))
  have hApply (t : T) (B : Set S) (hB : MeasurableSet B) :
      ν' t B = ν t (ι '' (C ⁻¹' B)) := by
    change Measure.map C (Measure.comap ι (ν t)) B = _
    rw [Measure.map_apply hC hB]
    exact Measure.comap_apply ι hι.injective
      (fun _ hA => hι.measurableSet_image.mpr hA) (ν t) (hC hB)
  have hProb' (t : T) : IsProbabilityMeasure (ν' t) := by
    refine ⟨?_⟩
    rw [hApply t Set.univ MeasurableSet.univ, preimage_univ, image_univ]
    change ν t (range ((↑) : U → Q)) = 1
    rw [Subtype.range_coe]
    exact hConull t
  have hZeroOne' (t : T) : IsZeroOneMeasure (ν' t) := by
    letI := hZeroOne t
    refine ⟨fun B hB => ?_⟩
    rw [hApply t B hB]
    exact (ν t).zero_one _
  have hEval' (B : Set S) (hB : MeasurableSet B) :
      Measurable (fun t => ν' t B) := by
    have hFunctions : (fun t => ν' t B) = fun t => ν t (ι '' (C ⁻¹' B)) :=
      funext (fun t => hApply t B hB)
    rw [hFunctions]
    exact hEval _ (hι.measurableSet_image.mpr (hC hB))
  refine exists_measurable_rightInverse_of_zeroOne_family r ν' hProb' hZeroOne' hEval' ?_
  intro t
  have hSingleton : MeasurableSet ({t} : Set T) := measurableSet_singleton t
  have hImage : ι '' (C ⁻¹' (r ⁻¹' {t})) = U ∩ c ⁻¹' {t} := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.property, ?_⟩
      change r (C x) ∈ ({t} : Set T) at hx
      change c (x : Q) ∈ ({t} : Set T)
      simpa only [hFactor x] using hx
    · rintro ⟨hqU, hq⟩
      let x : U := ⟨q, hqU⟩
      refine ⟨x, ?_, rfl⟩
      change r (C x) ∈ ({t} : Set T)
      rw [hFactor x]
      exact hq
  rw [hApply t _ (hr hSingleton), hImage]
  letI := hZeroOne t
  exact IsZeroOneMeasure.measure_inter_eq_one hU (hc hSingleton) (hConull t) (hFiber t)

end Papers.DixmierSpectra260926319v2.Certificate
