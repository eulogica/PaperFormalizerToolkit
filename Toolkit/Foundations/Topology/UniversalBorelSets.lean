module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Card
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-!
# Families of Borel sets with a Borel parametrization

A family of subsets of Y is parametrized by the Cantor space C if there is a Borel set V in C × Y
such that each member of the family is a section of V. The Borel sets of a standard Borel space are
not parametrized in this way, but they are a union of ℵ₁ parametrized families, one for each level
of the Borel hierarchy (`exists_parametrization_of_measurableSet`; see A. S. Kechris, *Classical
Descriptive Set Theory*, Springer 1995, Theorem 22.3). -/

@[expose] public section

open Set MeasureTheory MeasurableSpace Ordinal Cardinal

namespace Toolkit.Foundations.Topology

universe u v

variable {Y : Type u} [MeasurableSpace Y]

theorem not_countable_cantorSpace : ¬ Countable (ℕ → Bool) := fun h ↦ by
  have h1 := Cardinal.mk_le_aleph0_iff.2 h
  rw [← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat] at h1
  exact (Cardinal.cantor ℵ₀).not_ge h1

/-- [Each member of the family is a section of one Borel subset of C × Y](goal). -/
def Parametrized (𝓕 : Set (Set Y)) : Prop :=
  ∃ V : Set ((ℕ → Bool) × Y), MeasurableSet V ∧ ∀ t ∈ 𝓕, ∃ c, {y | (c, y) ∈ V} = t

theorem Parametrized.mono {𝓕 𝓖 : Set (Set Y)} (h : Parametrized 𝓖) (h' : 𝓕 ⊆ 𝓖) :
    Parametrized 𝓕 := by
  obtain ⟨V, hV, h⟩ := h
  exact ⟨V, hV, fun t ht ↦ h t (h' ht)⟩

/-- [The space of parameters can be any standard Borel space](goal). -/
theorem parametrized_of_standardBorel {P : Type} [MeasurableSpace P] [StandardBorelSpace P]
    {V : Set (P × Y)} (hV : MeasurableSet V) {𝓕 : Set (Set Y)}
    (h : ∀ t ∈ 𝓕, ∃ c, {y | (c, y) ∈ V} = t) : Parametrized 𝓕 := by
  obtain ⟨f, hf⟩ := exists_measurableEmbedding_real P
  let e : ℝ ≃ᵐ (ℕ → Bool) := PolishSpace.measurableEquivOfNotCountable
    (not_countable_iff.2 inferInstance) not_countable_cantorSpace
  have hg : MeasurableEmbedding (e ∘ f) := e.measurableEmbedding.comp hf
  refine ⟨Prod.map (e ∘ f) id '' V, (hg.prodMap .id).measurableSet_image.2 hV, fun t ht ↦ ?_⟩
  obtain ⟨c, rfl⟩ := h t ht
  refine ⟨e (f c), Set.ext fun y ↦ ⟨?_, fun hy ↦ ⟨(c, y), hy, rfl⟩⟩⟩
  rintro ⟨⟨c', y'⟩, hcy, h'⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj h'
  have h3 : c' = c := hg.injective h1
  subst h3
  have h4 : y' = y := h2
  subst h4
  exact hcy

/-- [Countable unions of parametrized families](hyp:h) [are parametrized](goal). -/
theorem Parametrized.iUnion {𝓕 : ℕ → Set (Set Y)} (h : ∀ n, Parametrized (𝓕 n)) :
    Parametrized (⋃ n, 𝓕 n) := by
  choose V hV h using h
  refine parametrized_of_standardBorel (P := ℕ × (ℕ → Bool)) (V := {p | (p.1.2, p.2) ∈ V p.1.1})
    ?_ fun t ht ↦ ?_
  · have : {p : (ℕ × (ℕ → Bool)) × Y | (p.1.2, p.2) ∈ V p.1.1} =
        ⋃ n, {p | p.1.1 = n} ∩ {p | (p.1.2, p.2) ∈ V n} := by
      ext p
      simp
    rw [this]
    exact .iUnion fun n ↦ ((measurable_fst.comp measurable_fst) (measurableSet_singleton n)).inter
      (((measurable_snd.comp measurable_fst).prodMk measurable_snd) (hV n))
  · obtain ⟨n, hn⟩ := mem_iUnion.1 ht
    obtain ⟨c, rfl⟩ := h n t hn
    exact ⟨(n, c), rfl⟩

theorem Parametrized.union {𝓕 𝓖 : Set (Set Y)} (h : Parametrized 𝓕) (h' : Parametrized 𝓖) :
    Parametrized (𝓕 ∪ 𝓖) :=
  (Parametrized.iUnion (𝓕 := fun n ↦ if n = 0 then 𝓕 else 𝓖) fun n ↦ by
    by_cases hn : n = 0 <;> simp only [hn, if_true, if_false] <;> assumption).mono <| by
      rintro t (ht | ht)
      · exact mem_iUnion.2 ⟨0, by simpa using ht⟩
      · exact mem_iUnion.2 ⟨1, by simpa using ht⟩

theorem parametrized_singleton {t : Set Y} (ht : MeasurableSet t) : Parametrized {t} :=
  ⟨{p | p.2 ∈ t}, measurable_snd ht, by rintro _ rfl; exact ⟨fun _ ↦ false, rfl⟩⟩

theorem parametrized_empty : Parametrized (∅ : Set (Set Y)) :=
  ⟨∅, .empty, fun _ h ↦ absurd h (notMem_empty _)⟩

/-- [Countable families](hyp:h) [of measurable sets](hyp:h') [are parametrized](goal). -/
theorem parametrized_of_countable {𝓕 : Set (Set Y)} (h : 𝓕.Countable)
    (h' : ∀ t ∈ 𝓕, MeasurableSet t) : Parametrized 𝓕 := by
  rcases 𝓕.eq_empty_or_nonempty with rfl | hne
  · exact parametrized_empty
  obtain ⟨f, rfl⟩ := h.exists_eq_range hne
  exact (Parametrized.iUnion fun n ↦ parametrized_singleton (h' _ (mem_range_self n))).mono
    (by rintro _ ⟨n, rfl⟩; exact mem_iUnion.2 ⟨n, rfl⟩)

/-- [The complements of the members of a parametrized family](hyp:h) [are parametrized](goal). -/
theorem Parametrized.compl {𝓕 : Set (Set Y)} (h : Parametrized 𝓕) :
    Parametrized (compl '' 𝓕) := by
  obtain ⟨V, hV, h⟩ := h
  refine ⟨Vᶜ, hV.compl, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨c, rfl⟩ := h t ht
  exact ⟨c, rfl⟩

/-- [The countable unions of members of a parametrized family](hyp:h) [are parametrized](goal). -/
theorem Parametrized.iUnion_range {𝓕 : Set (Set Y)} (h : Parametrized 𝓕) :
    Parametrized (range fun f : ℕ → 𝓕 ↦ ⋃ n, (f n).1) := by
  obtain ⟨V, hV, h⟩ := h
  refine parametrized_of_standardBorel (P := ℕ → ℕ → Bool) (V := {p | ∃ n, (p.1 n, p.2) ∈ V}) ?_ ?_
  · have : {p : (ℕ → ℕ → Bool) × Y | ∃ n, (p.1 n, p.2) ∈ V} = ⋃ n, {p | (p.1 n, p.2) ∈ V} := by
      ext p
      simp
    rw [this]
    exact .iUnion fun n ↦ (((measurable_pi_apply n).comp measurable_fst).prodMk measurable_snd) hV
  · rintro _ ⟨f, rfl⟩
    choose c hc using fun n ↦ h (f n).1 (f n).2
    refine ⟨c, Set.ext fun y ↦ ?_⟩
    simp only [mem_ofPred_eq, mem_iUnion]
    refine exists_congr fun n ↦ ?_
    rw [← hc n]
    rfl

/-- [The levels below ω₁ of the σ-algebra generated by a countable family of measurable
sets](hyp:hi) [are parametrized](goal). -/
theorem parametrized_generateMeasurableRec {s : Set (Set Y)} (hs : s.Countable)
    (hs' : ∀ t ∈ s, MeasurableSet t) (i : Ordinal.{v}) (hi : i < ω₁) :
    Parametrized (generateMeasurableRec s i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hS : Parametrized (⋃ j < i, generateMeasurableRec s j) := by
      have hc : (Iio i).Countable := by
        rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal,
          Cardinal.lift_le_aleph0, ← Order.lt_succ_iff, Cardinal.succ_aleph0]
        exact Cardinal.lt_omega_iff_card_lt.1 hi
      rcases (Iio i).eq_empty_or_nonempty with h | h
      · refine parametrized_empty.mono fun t ht ↦ ?_
        obtain ⟨j, hj, -⟩ := mem_iUnion₂.1 ht
        exact absurd (show j ∈ Iio i from hj) (h ▸ notMem_empty j)
      · obtain ⟨f, hf⟩ := hc.exists_eq_range h
        have hf' (n : ℕ) : f n < i := show f n ∈ Iio i from hf ▸ mem_range_self n
        refine (Parametrized.iUnion fun n ↦ ih (f n) (hf' n) ((hf' n).trans hi)).mono fun t ht ↦ ?_
        · obtain ⟨j, hj, ht⟩ := mem_iUnion₂.1 ht
          obtain ⟨n, rfl⟩ : j ∈ range f := hf ▸ hj
          exact mem_iUnion.2 ⟨n, ht⟩
    unfold generateMeasurableRec
    exact (((parametrized_of_countable hs hs').union
      (parametrized_singleton .empty)).union hS.compl).union hS.iUnion_range

/-- [The measurable subsets of a countably generated measurable space](hyp:_hY) [are the sections of
ℵ₁ measurable sets in C × Y](goal). -/
theorem exists_parametrization_of_measurableSet (Y : Type u) [MeasurableSpace Y]
    [_hY : CountablyGenerated Y] :
    ∃ V : (ω₁ : Ordinal.{0}).ToType → Set ((ℕ → Bool) × Y), (∀ i, MeasurableSet (V i)) ∧
      ∀ t : Set Y, MeasurableSet t → ∃ i c, {y | (c, y) ∈ V i} = t := by
  obtain ⟨s, hs, hsY⟩ := _hY.isCountablyGenerated
  have hs' : ∀ t ∈ s, MeasurableSet t := fun t ht ↦ by
    rw [hsY]
    exact measurableSet_generateFrom ht
  choose V hV h using fun i : (ω₁ : Ordinal.{0}).ToType ↦
    parametrized_generateMeasurableRec hs hs' (Ordinal.ToType.toOrd i).1 (Ordinal.ToType.toOrd i).2
  refine ⟨V, hV, fun t ht ↦ ?_⟩
  have h1 : GenerateMeasurable s t := by
    rw [hsY] at ht
    exact ht
  have h2 : t ∈ {t | GenerateMeasurable s t} := h1
  rw [generateMeasurable_eq_rec.{u, 0}, generateMeasurableRec_omega_one] at h2
  obtain ⟨i, hi, hit⟩ := mem_iUnion₂.1 h2
  refine ⟨Ordinal.ToType.mk ⟨i, hi⟩, h _ t ?_⟩
  rw [Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
  exact hit

end Toolkit.Foundations.Topology
