module

public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne

/-!
# Extending events by a family of zero–one probabilities

An event on a measurable piece keeps its existing membership there. At
each outside point, the extension includes the point exactly when the
corresponding probability of the event is one.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory Set

namespace QuotientRetraction

variable {Q D : Type*} [MeasurableSpace Q] {H : Set Q}

/-- Extend an event on `H` using the measure-one criterion outside `H`. -/
def extend (laws : D → Measure H) (label : (Hᶜ : Set Q) → D) (B : Set H) : Set Q :=
  (Subtype.val '' B) ∪ (Subtype.val '' {q : (Hᶜ : Set Q) | laws (label q) B = 1})

theorem mem_extend_inside (laws : D → Measure H) (label : (Hᶜ : Set Q) → D)
    (B : Set H) (q : H) : q.val ∈ extend laws label B ↔ q ∈ B := by
  constructor
  · rintro (⟨x, hx, h⟩ | ⟨x, _, h⟩)
    · exact Subtype.ext h ▸ hx
    · exact (x.property (h.symm ▸ q.property)).elim
  · intro h
    exact Or.inl ⟨q, h, rfl⟩

theorem mem_extend_outside (laws : D → Measure H) (label : (Hᶜ : Set Q) → D)
    (B : Set H) (q : (Hᶜ : Set Q)) : q.val ∈ extend laws label B ↔ laws (label q) B = 1 := by
  constructor
  · rintro (⟨x, _, h⟩ | ⟨x, hx, h⟩)
    · exact (q.property (h ▸ x.property)).elim
    · exact Subtype.ext h ▸ hx
  · intro h
    exact Or.inr ⟨q, h, rfl⟩

theorem preimage_extend (laws : D → Measure H) (label : (Hᶜ : Set Q) → D)
    (B : Set H) : (Subtype.val : H → Q) ⁻¹' extend laws label B = B :=
  Set.ext (mem_extend_inside laws label B)

theorem measurableSet_extend [MeasurableSpace D]
    {laws : D → Measure H} {label : (Hᶜ : Set Q) → D}
    (hH : MeasurableSet H) (hLabel : Measurable label)
    (hLaws : ∀ B : Set H, MeasurableSet B → Measurable (fun d ↦ laws d B))
    {B : Set H} (hB : MeasurableSet B) : MeasurableSet (extend laws label B) := by
  have hOutside : MeasurableSet {q : (Hᶜ : Set Q) | laws (label q) B = 1} :=
    measurableSet_eq_fun ((hLaws B hB).comp hLabel) measurable_const
  exact ((MeasurableEmbedding.subtype_coe hH).measurableSet_image.2 hB).union
    ((MeasurableEmbedding.subtype_coe hH.compl).measurableSet_image.2 hOutside)

variable (laws : D → Measure H) (label : (Hᶜ : Set Q) → D)

theorem extend_empty : extend laws label ∅ = ∅ := by
  ext q
  by_cases hq : q ∈ H
  · let x : H := ⟨q, hq⟩
    change x.val ∈ extend laws label ∅ ↔ x.val ∈ (∅ : Set Q)
    simp [mem_extend_inside]
  · let x : (Hᶜ : Set Q) := ⟨q, hq⟩
    change x.val ∈ extend laws label ∅ ↔ x.val ∈ (∅ : Set Q)
    simp [mem_extend_outside]

theorem extend_univ (hProb : ∀ d, IsProbabilityMeasure (laws d)) :
    extend laws label univ = univ := by
  ext q
  by_cases hq : q ∈ H
  · let x : H := ⟨q, hq⟩
    change x.val ∈ extend laws label univ ↔ x.val ∈ (univ : Set Q)
    simp [mem_extend_inside]
  · let x : (Hᶜ : Set Q) := ⟨q, hq⟩
    letI := hProb (label x)
    change x.val ∈ extend laws label univ ↔ x.val ∈ (univ : Set Q)
    simp [mem_extend_outside, measure_univ]

theorem extend_compl (hProb : ∀ d, IsProbabilityMeasure (laws d))
    (hZeroOne : ∀ d, IsZeroOneMeasure (laws d)) {B : Set H} (hB : MeasurableSet B) :
    extend laws label Bᶜ = (extend laws label B)ᶜ := by
  ext q
  by_cases hq : q ∈ H
  · let x : H := ⟨q, hq⟩
    change x.val ∈ extend laws label Bᶜ ↔ x.val ∈ (extend laws label B)ᶜ
    simp only [mem_compl_iff, mem_extend_inside]
  · let x : (Hᶜ : Set Q) := ⟨q, hq⟩
    letI := hProb (label x)
    letI := hZeroOne (label x)
    change x.val ∈ extend laws label Bᶜ ↔ x.val ∈ (extend laws label B)ᶜ
    simp only [mem_compl_iff, mem_extend_outside, prob_compl_eq_one_iff hB]
    rcases (laws (label x)).zero_one B with h | h <;> simp [h]

theorem extend_iUnion (hZeroOne : ∀ d, IsZeroOneMeasure (laws d)) (B : ℕ → Set H) :
    extend laws label (⋃ n, B n) = ⋃ n, extend laws label (B n) := by
  ext q
  by_cases hq : q ∈ H
  · let x : H := ⟨q, hq⟩
    change x.val ∈ extend laws label (⋃ n, B n) ↔ x.val ∈ ⋃ n, extend laws label (B n)
    simp only [mem_extend_inside, mem_iUnion]
  · let x : (Hᶜ : Set Q) := ⟨q, hq⟩
    let μ := laws (label x)
    letI : IsZeroOneMeasure μ := hZeroOne (label x)
    change x.val ∈ extend laws label (⋃ n, B n) ↔ x.val ∈ ⋃ n, extend laws label (B n)
    simp only [mem_extend_outside, mem_iUnion]
    change μ (⋃ n, B n) = 1 ↔ ∃ n, μ (B n) = 1
    constructor
    · intro h
      by_contra! hn
      have hNull : μ (⋃ n, B n) = 0 :=
        measure_iUnion_null fun n ↦ (μ.zero_one (B n)).resolve_right (hn n)
      exact zero_ne_one (hNull.symm.trans h)
    · rintro ⟨n, hn⟩
      have hLe : μ (B n) ≤ μ (⋃ k, B k) := measure_mono (subset_iUnion B n)
      exact le_antisymm prob_le_one (hn ▸ hLe)

/-- A zero–one probability with null singletons vanishes on any measurable
event admitting countably many measurable tests that separate its points. -/
theorem measure_eq_zero_of_separating_tests_ambient {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    [IsProbabilityMeasure μ] [IsZeroOneMeasure μ]
    (hSingleton : ∀ x : Ω, μ {x} = 0) {B : Set Ω} (hB : MeasurableSet B)
    (S : ℕ → Set Ω) (hS : ∀ n, MeasurableSet (S n))
    (hSeparates : ∀ x ∈ B, ∀ y ∈ B, (∀ n, x ∈ S n ↔ y ∈ S n) → x = y) :
    μ B = 0 := by
  classical
  rcases μ.zero_one B with h | h
  · exact h
  · let T (n : ℕ) : Set Ω := if μ (S n) = 1 then S n else (S n)ᶜ
    have hTMeas (n : ℕ) : MeasurableSet (T n) := by
      by_cases hn : μ (S n) = 1
      · simpa only [T, if_pos hn] using hS n
      · simpa only [T, if_neg hn] using (hS n).compl
    have hTNull (n : ℕ) : μ (T n)ᶜ = 0 := by
      by_cases hn : μ (S n) = 1
      · simpa only [T, if_pos hn] using (prob_compl_eq_zero_iff (hS n)).2 hn
      · simpa only [T, if_neg hn, compl_compl] using (μ.zero_one (S n)).resolve_right hn
    have hInter : μ (⋂ n, T n) = 1 := by
      apply (prob_compl_eq_zero_iff (MeasurableSet.iInter hTMeas)).1
      rw [compl_iInter]
      exact measure_iUnion_null hTNull
    let W := B ∩ ⋂ n, T n
    have hW : μ W = 1 :=
      IsZeroOneMeasure.measure_inter_eq_one hB (MeasurableSet.iInter hTMeas) h hInter
    obtain ⟨x, hx⟩ : W.Nonempty := by
      by_contra hEmpty
      rw [not_nonempty_iff_eq_empty.1 hEmpty, measure_empty] at hW
      exact zero_ne_one hW
    have hSubset : W ⊆ {x} := by
      intro y hy
      apply mem_singleton_iff.2
      refine hSeparates y hy.1 x hx.1 (fun n ↦ ?_)
      have hyT := mem_iInter.1 hy.2 n
      have hxT := mem_iInter.1 hx.2 n
      by_cases hn : μ (S n) = 1
      · exact iff_of_true (by simpa only [T, if_pos hn] using hyT)
          (by simpa only [T, if_pos hn] using hxT)
      · exact iff_of_false (by simpa only [T, if_neg hn, mem_compl_iff] using hyT)
          (by simpa only [T, if_neg hn, mem_compl_iff] using hxT)
    have hLe : μ W ≤ μ {x} := measure_mono hSubset
    rw [hW, hSingleton x] at hLe
    exact (not_le_of_gt zero_lt_one hLe).elim

/-- A smooth event has measure zero when the quotient probability has null
singletons. A measurable injection of that event into a countably separated
space supplies the separating tests. -/
theorem measure_eq_zero_of_measurable_injection_ambient {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    [IsProbabilityMeasure μ] [IsZeroOneMeasure μ]
    (hSingleton : ∀ x : Ω, μ {x} = 0)
    {B : Set Ω} (hB : MeasurableSet B) {Z : Type*}
    [MeasurableSpace Z] [MeasurableSpace.CountablySeparated Z]
    (f : B → Z) (hf : Measurable f) (hInject : Function.Injective f) :
    μ B = 0 := by
  obtain ⟨code, hCode, hCodeInj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Z
  let e := code ∘ f
  have he : Measurable e := hCode.comp hf
  let S (n : ℕ) : Set B := {b | e b n = true}
  let T (n : ℕ) : Set Ω := Subtype.val '' S n
  have hS (n : ℕ) : MeasurableSet (S n) :=
    ((measurable_pi_apply n).comp he) (measurableSet_singleton true)
  have hT (n : ℕ) : MeasurableSet (T n) :=
    (MeasurableEmbedding.subtype_coe hB).measurableSet_image.2 (hS n)
  have hMem (n : ℕ) (b : B) : b.val ∈ T n ↔ e b n = true := by
    constructor
    · rintro ⟨a, ha, h⟩
      exact Subtype.ext h ▸ ha
    · intro h
      exact ⟨b, h, rfl⟩
  apply measure_eq_zero_of_separating_tests_ambient (μ := μ) hSingleton hB T hT
  intro x hx y hy hSep
  let a : B := ⟨x, hx⟩
  let b : B := ⟨y, hy⟩
  have hCodeEq : e a = e b := by
    funext n
    exact Bool.eq_iff_iff.2 ((hMem n a).symm.trans ((hSep n).trans (hMem n b)))
  exact congrArg Subtype.val (hInject (hCodeInj hCodeEq))

/-- The separating-test criterion for a measure on the core subtype. -/
theorem measure_eq_zero_of_separating_tests {μ : Measure H}
    [IsProbabilityMeasure μ] [IsZeroOneMeasure μ]
    (hSingleton : ∀ x : H, μ {x} = 0) {B : Set H} (hB : MeasurableSet B)
    (S : ℕ → Set H) (hS : ∀ n, MeasurableSet (S n))
    (hSeparates : ∀ x ∈ B, ∀ y ∈ B, (∀ n, x ∈ S n ↔ y ∈ S n) → x = y) :
    μ B = 0 :=
  measure_eq_zero_of_separating_tests_ambient (μ := μ) hSingleton hB S hS hSeparates

/-- The measurable-injection criterion for a measure on the core subtype. -/
theorem measure_eq_zero_of_measurable_injection {μ : Measure H}
    [IsProbabilityMeasure μ] [IsZeroOneMeasure μ]
    (hSingleton : ∀ x : H, μ {x} = 0)
    {B : Set H} (hB : MeasurableSet B) {Z : Type*}
    [MeasurableSpace Z] [MeasurableSpace.CountablySeparated Z]
    (f : B → Z) (hf : Measurable f) (hInject : Function.Injective f) :
    μ B = 0 :=
  measure_eq_zero_of_measurable_injection_ambient (μ := μ) hSingleton hB f hf hInject

/-- Local nullity of the laws makes the extension literally equal to the event
viewed as a set of ambient quotient points. -/
theorem extend_eq_image_of_null {B : Set H} (hNull : ∀ d, laws d B = 0) :
    extend laws label B = Subtype.val '' B := by
  apply union_eq_left.2
  rintro _ ⟨q, hq, rfl⟩
  exact (zero_ne_one ((hNull (label q)).symm.trans hq)).elim

/-- The outside-point criterion for an ambient event to be fixed by extension
after restriction. -/
theorem extend_preimage_eq_of_law {A : Set Q}
    (hLaw : ∀ q : (Hᶜ : Set Q),
      laws (label q) ((Subtype.val : H → Q) ⁻¹' A) = 1 ↔ q.val ∈ A) :
    extend laws label ((Subtype.val : H → Q) ⁻¹' A) = A := by
  ext q
  by_cases hq : q ∈ H
  · exact mem_extend_inside laws label _ ⟨q, hq⟩
  · exact (mem_extend_outside laws label _ ⟨q, hq⟩).trans (hLaw ⟨q, hq⟩)

/-- Fixing the individual tests suffices to fix their generated sigma-algebra. -/
theorem extend_preimage_eq_of_generateFrom
    (hProb : ∀ d, IsProbabilityMeasure (laws d)) (hZeroOne : ∀ d, IsZeroOneMeasure (laws d))
    (A : Set (Set Q)) (hMeas : ∀ B ∈ A, MeasurableSet B)
    (hFixed : ∀ B ∈ A, extend laws label ((Subtype.val : H → Q) ⁻¹' B) = B)
    {B : Set Q} (hB : @MeasurableSet Q (MeasurableSpace.generateFrom A) B) :
    extend laws label ((Subtype.val : H → Q) ⁻¹' B) = B := by
  refine MeasurableSpace.generateFrom_induction A
    (fun C _ ↦ extend laws label ((Subtype.val : H → Q) ⁻¹' C) = C)
    (fun C hC _ ↦ hFixed C hC) ?_ ?_ ?_ B hB
  · simpa only [preimage_empty] using extend_empty laws label
  · intro C hC hFix
    have hCMeas : MeasurableSet C := MeasurableSpace.generateFrom_le hMeas C hC
    rw [preimage_compl, extend_compl laws label hProb hZeroOne
      (measurable_subtype_coe hCMeas), hFix]
  · intro C _ hFix
    rw [preimage_iUnion, extend_iUnion laws label hZeroOne]
    simp only [hFix]

end QuotientRetraction

end Papers.DixmierSpectra260926319v2.Certificate

end
