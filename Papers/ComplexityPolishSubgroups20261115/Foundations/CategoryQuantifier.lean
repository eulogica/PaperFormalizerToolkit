module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtBasis
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CategoryQuantifier

open Set TopologicalSpace

variable {X H : Type*} [TopologicalSpace H]

/-- Parameters whose section is nonmeagre on the indicated open set. -/
def nonmeagreOn (U : Set H) (A : Set (X × H)) : Set X :=
  {x | ¬ IsMeagre (U ∩ {h | (x, h) ∈ A})}

private theorem nonmeagreOn_iUnion [Countable ι] (U : Set H) (A : ι → Set (X × H)) :
    nonmeagreOn U (⋃ i, A i) = ⋃ i, nonmeagreOn U (A i) := by
  classical
  ext x
  change (¬ IsMeagre (U ∩ {h | (x, h) ∈ ⋃ i, A i})) ↔ _
  have hEq : U ∩ {h | (x, h) ∈ ⋃ i, A i} = ⋃ i, (U ∩ {h | (x, h) ∈ A i}) := by
    ext h
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨hU, i, hi⟩ ↦ ⟨i, hU, hi⟩, fun ⟨i, hU, hi⟩ ↦ ⟨hU, i, hi⟩⟩
  rw [hEq, mem_iUnion]
  exact ⟨fun h ↦ not_forall.mp fun h' ↦ h (isMeagre_iUnion h'),
    fun ⟨i, hi⟩ h ↦ hi (h.mono (subset_iUnion (fun j ↦ U ∩ {g : H | (x, g) ∈ A j}) i))⟩

private theorem nonmeagreOn_compl [BaireSpace H] [SecondCountableTopology H]
    (U : Set H) (hU : IsOpen U) (A : Set (X × H))
    (hA : ∀ x, BaireMeasurableSet {h : H | (x, h) ∈ Aᶜ}) :
    nonmeagreOn U Aᶜ =
      ⋃ V : {V : countableBasis H // (V : Set H) ⊆ U}, (nonmeagreOn (V.val : Set H) A)ᶜ := by
  classical
  ext x
  rw [mem_iUnion]
  constructor
  · intro hx
    let W := U ∩ {h : H | (x, h) ∈ Aᶜ}
    obtain ⟨B, hB, hBne, hBW⟩ := VaughtTransforms.exists_open_of_baireMeasurable_nonmeagre (T := W)
      (hU.baireMeasurableSet.inter (hA x)) hx
    have hne : (B ∩ U).Nonempty := by
      by_contra h
      apply not_isMeagre_of_isOpen hB hBne
      exact hBW.mono fun b hb ↦ (show b ∈ B \ W from ⟨hb, fun hW ↦ h ⟨b, hb, hW.1⟩⟩)
    obtain ⟨b, hb⟩ := hne
    obtain ⟨V, hV, _, hSub⟩ := (isBasis_countableBasis H).exists_subset_of_mem_open hb (hB.inter hU)
    refine ⟨⟨⟨V, hV⟩, hSub.trans inter_subset_right⟩, ?_⟩
    change ¬ ¬ IsMeagre (V ∩ {h : H | (x, h) ∈ A})
    exact not_not_intro (hBW.mono fun g hg ↦
      (show g ∈ B \ W from ⟨(hSub hg.1).1, fun hW ↦ hW.2 hg.2⟩))
  · rintro ⟨V, hV⟩ hMeagre
    have hGood : IsMeagre ((V.val : Set H) ∩ {h : H | (x, h) ∈ A}) := not_not.mp hV
    have hOpen := (isBasis_countableBasis H).isOpen V.val.property
    have hne : (V.val : Set H).Nonempty := by
      by_contra h
      exact empty_notMem_countableBasis H (Set.not_nonempty_iff_eq_empty.mp h ▸ V.val.property)
    apply not_isMeagre_of_isOpen hOpen hne
    refine (hGood.union hMeagre).mono fun g hg ↦ ?_
    by_cases h : (x, g) ∈ A
    · exact Or.inl ⟨hg, h⟩
    · exact Or.inr ⟨V.property hg, h⟩

variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace H] [BorelSpace H] [BaireSpace H] [SecondCountableTopology H]

/-- The category quantifier with an arbitrary Borel parameter in the product. -/
theorem measurableSet_nonmeagreOn {A : Set (X × H)} (hA : MeasurableSet A) :
    ∀ (U : Set H), IsOpen U → MeasurableSet (nonmeagreOn U A) := by
  induction A, hA using MeasurableSet.induction_on_open with
  | isOpen A hA =>
    intro U hU
    have hEq : nonmeagreOn U A = Prod.fst '' (A ∩ Prod.snd ⁻¹' U) := by
      ext x
      change (¬ IsMeagre (U ∩ {h : H | (x, h) ∈ A})) ↔ _
      have hOpen : IsOpen (U ∩ {h : H | (x, h) ∈ A}) :=
        hU.inter (hA.preimage (continuous_const.prodMk continuous_id))
      constructor
      · intro hx
        have hne : (U ∩ {h : H | (x, h) ∈ A}).Nonempty := by
          by_contra h
          exact hx (Set.not_nonempty_iff_eq_empty.mp h ▸ IsMeagre.empty)
        obtain ⟨h, hh⟩ := hne
        exact ⟨(x, h), ⟨hh.2, hh.1⟩, rfl⟩
      · rintro ⟨⟨_, h⟩, ⟨hA, hU⟩, rfl⟩
        exact not_isMeagre_of_isOpen hOpen ⟨h, hU, hA⟩
    rw [hEq]
    exact (isOpenMap_fst _ (hA.inter (hU.preimage continuous_snd))).measurableSet
  | compl A hA ih =>
    intro U hU
    have hSection (x : X) : BaireMeasurableSet {h : H | (x, h) ∈ Aᶜ} :=
      (hA.compl.preimage (measurable_const.prodMk measurable_id)).baireMeasurableSet
    rw [nonmeagreOn_compl U hU A hSection]
    exact MeasurableSet.iUnion fun V ↦ (ih V.val ((isBasis_countableBasis H).isOpen V.val.property)).compl
  | iUnion A _ _ ih =>
    intro U hU
    rw [nonmeagreOn_iUnion]
    exact MeasurableSet.iUnion fun i ↦ ih i U hU

theorem measurableSet_meagre_section {A : Set (X × H)} (hA : MeasurableSet A) :
    MeasurableSet {x : X | IsMeagre {h : H | (x, h) ∈ A}} := by
  convert (measurableSet_nonmeagreOn hA univ isOpen_univ).compl using 1
  ext x
  simp [nonmeagreOn]

end Papers.ComplexityPolishSubgroups20261115.CategoryQuantifier
