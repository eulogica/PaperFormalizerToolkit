module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.Topology.Baire.BaireMeasurable

/-!
# Category quantifiers and the zero–one law

* For a measurable set in the product of a measurable space and a second countable Baire space, the
  set of parameters with a meagre section is measurable. The same holds for comeagre sections. This
  is the Montgomery–Novikov theorem (A. S. Kechris, *Classical Descriptive Set Theory* (1995),
  Theorem 16.1).
* If a group acts on a Baire space by homeomorphisms and topologically transitively, an invariant
  set with the Baire property is meagre or comeagre (loc. cit., Theorem 8.46).
-/

@[expose] public section

open Set Topology TopologicalSpace Filter

namespace Toolkit.Foundations.Topology

section Quantifier

variable {P H : Type*} [TopologicalSpace H]

/-- The parameters for which [a set A](hyp:A) is [not meagre in the open set U](goal). -/
def nonmeagreOn (U : Set H) (A : Set (P × H)) : Set P :=
  {p | ¬ IsMeagre (U ∩ {h | (p, h) ∈ A})}

/-- A nonempty open set of [a Baire space](hyp:H) [is not meagre](goal). -/
lemma not_isMeagre_of_isOpen_of_nonempty [BaireSpace H] {U : Set H} (hU : IsOpen U)
    (hne : U.Nonempty) : ¬ IsMeagre U := by
  intro h
  obtain ⟨x, hx, hxU⟩ := (dense_of_mem_residual (s := Uᶜ) h).inter_open_nonempty U hU hne
  exact hxU hx

/-- [A set with the Baire property](hyp:hS) that [is not comeagre in an open set](hyp:h) [has a
meagre part on some nonempty basic open subset](goal). -/
lemma exists_basic_isMeagre_inter [SecondCountableTopology H] {U S : Set H} (hU : IsOpen U)
    (hS : BaireMeasurableSet S) (h : ¬ IsMeagre (U ∩ Sᶜ)) :
    ∃ V ∈ countableBasis H, V ⊆ U ∧ V.Nonempty ∧ IsMeagre (V ∩ S) := by
  obtain ⟨W, hW, hSW⟩ := hS.compl.residualEq_isOpen
  have h1 : ∀ᶠ x in residual H, x ∈ Sᶜ ↔ x ∈ W := hSW.mem_iff
  have hne : (U ∩ W).Nonempty := by
    by_contra h2
    rw [not_nonempty_iff_eq_empty] at h2
    refine h ?_
    rw [IsMeagre]
    filter_upwards [h1] with x hx hxU
    exact (h2 ▸ (⟨hxU.1, hx.mp hxU.2⟩ : x ∈ U ∩ W) : x ∈ (∅ : Set H))
  obtain ⟨x, hx⟩ := hne
  obtain ⟨V, hV, hxV, hVU⟩ :=
    (isBasis_countableBasis H).exists_subset_of_mem_open hx (hU.inter hW)
  refine ⟨V, hV, hVU.trans inter_subset_left, ⟨x, hxV⟩, ?_⟩
  rw [IsMeagre]
  filter_upwards [h1] with y hy hyV
  exact hy.mpr (hVU hyV.1).2 hyV.2

/-- For sets with [measurable sections](hyp:hA), [the complement is not meagre in U exactly when the
set is meagre in some nonempty basic open subset of U](goal). -/
lemma nonmeagreOn_compl [SecondCountableTopology H] [BaireSpace H] {U : Set H} (hU : IsOpen U)
    {A : Set (P × H)} (hA : ∀ p, BaireMeasurableSet {h | (p, h) ∈ A}) :
    nonmeagreOn U Aᶜ =
      ⋃ V ∈ {V ∈ countableBasis H | V ⊆ U ∧ V.Nonempty}, (nonmeagreOn V A)ᶜ := by
  ext p
  simp only [nonmeagreOn, mem_iUnion, mem_compl_iff, not_not, exists_prop, mem_ofPred_eq]
  constructor
  · intro h
    obtain ⟨V, hV, hVU, hne, hm⟩ := exists_basic_isMeagre_inter hU (hA p) h
    exact ⟨V, ⟨hV, hVU, hne⟩, hm⟩
  · rintro ⟨V, ⟨hV, hVU, hne⟩, hm⟩ h
    refine not_isMeagre_of_isOpen_of_nonempty ((isBasis_countableBasis H).isOpen hV) hne
      ((hm.union h).mono fun x hx ↦ ?_)
    by_cases hxA : (p, x) ∈ A
    · exact Or.inl ⟨hx, hxA⟩
    · exact Or.inr ⟨hVU hx, hxA⟩

variable [MeasurableSpace P] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [BaireSpace H]

/-- For [a measurable set in a product](hyp:hA) and [an open set U](hyp:hU), [the parameters whose
section is not meagre in U form a measurable set](goal). -/
theorem measurableSet_nonmeagreOn {A : Set (P × H)} (hA : MeasurableSet A) :
    ∀ U : Set H, IsOpen U → MeasurableSet (nonmeagreOn U A) := by
  have hsec (B : Set (P × H)) (hB : MeasurableSet B) (p : P) :
      BaireMeasurableSet {h | (p, h) ∈ B} :=
    (measurable_prodMk_left hB).baireMeasurableSet
  have hpi : IsPiSystem {S : Set H | IsOpen S} := isPiSystem_isOpen
  induction A, hA using MeasurableSpace.induction_on_inter
    (s := image2 (· ×ˢ ·) {S : Set P | MeasurableSet S} {S : Set H | IsOpen S}) with
  | h_eq =>
    refine (generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet
      (BorelSpace.measurable_eq (α := H)).symm ⟨fun _ ↦ univ, fun _ ↦ MeasurableSet.univ,
        iUnion_const _⟩ ⟨fun _ ↦ univ, fun _ ↦ isOpen_univ, iUnion_const _⟩).symm
  | h_inter => exact MeasurableSpace.isPiSystem_measurableSet.prod hpi
  | empty =>
    intro U _
    simp [nonmeagreOn]
  | basic A hA =>
    obtain ⟨S, hS, V, hV, rfl⟩ := hA
    intro U hU
    by_cases h : (U ∩ V).Nonempty
    · convert (show MeasurableSet S from hS) using 1
      ext p
      by_cases hp : p ∈ S
      · simp only [nonmeagreOn, mem_ofPred_eq, mem_prod, hp, true_and, iff_true]
        exact not_isMeagre_of_isOpen_of_nonempty (hU.inter hV) h
      · simpa [nonmeagreOn, hp] using (IsMeagre.empty : IsMeagre (∅ : Set H))
    · convert MeasurableSet.empty using 1
      rw [not_nonempty_iff_eq_empty] at h
      refine eq_empty_of_forall_notMem fun p hp ↦ hp ?_
      refine IsMeagre.empty.mono ?_
      rw [← h]
      exact fun x hx ↦ ⟨hx.1, hx.2.2⟩
  | compl A hA ih =>
    intro U hU
    rw [nonmeagreOn_compl hU (hsec A hA)]
    refine MeasurableSet.biUnion ((countable_countableBasis H).mono fun V hV ↦ hV.1) fun V hV ↦ ?_
    exact (ih V ((isBasis_countableBasis H).isOpen hV.1)).compl
  | iUnion f _ hf ih =>
    intro U hU
    have h1 : nonmeagreOn U (⋃ i, f i) = ⋃ i, nonmeagreOn U (f i) := by
      ext p
      simp only [nonmeagreOn, mem_iUnion, mem_ofPred_eq]
      rw [← not_forall, not_iff_not]
      constructor
      · intro h i
        refine h.mono ?_
        exact fun x hx ↦ ⟨hx.1, i, hx.2⟩
      · intro h
        refine (isMeagre_iUnion h).mono fun x hx ↦ ?_
        obtain ⟨i, hi⟩ := hx.2
        exact mem_iUnion.mpr ⟨i, hx.1, hi⟩
    rw [h1]
    exact MeasurableSet.iUnion fun i ↦ ih i U hU

/-- **Montgomery–Novikov theorem**: for [a measurable set in a product](hyp:hA), [the parameters
with a meagre section form a measurable set](goal). -/
theorem measurableSet_isMeagre_section {A : Set (P × H)} (hA : MeasurableSet A) :
    MeasurableSet {p | IsMeagre {h | (p, h) ∈ A}} := by
  have h1 : {p | IsMeagre {h | (p, h) ∈ A}} = (nonmeagreOn univ A)ᶜ := by
    ext p
    simp [nonmeagreOn]
  rw [h1]
  exact (measurableSet_nonmeagreOn hA univ isOpen_univ).compl

/-- For [a measurable set in a product](hyp:hA), [the parameters with a comeagre section form a
measurable set](goal). -/
theorem measurableSet_section_mem_residual {A : Set (P × H)} (hA : MeasurableSet A) :
    MeasurableSet {p | {h | (p, h) ∈ A} ∈ residual H} := by
  have h1 : {p | {h | (p, h) ∈ A} ∈ residual H} = {p | IsMeagre {h | (p, h) ∈ Aᶜ}} := by
    ext p
    have h2 : {h | (p, h) ∈ Aᶜ}ᶜ = {h | (p, h) ∈ A} := by ext; simp
    rw [mem_ofPred_eq, mem_ofPred_eq, IsMeagre, h2]
  rw [h1]
  exact measurableSet_isMeagre_section hA.compl

end Quantifier

/-- **Topological zero–one law**: if [a group acts by homeomorphisms and any two nonempty open sets
are joined by a group element](hyp:htrans), then [an invariant set](hyp:hinv) with [the Baire
property](hyp:hA) is [meagre or comeagre](goal). -/
theorem isMeagre_or_mem_residual_of_invariant {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [BaireSpace X] [ContinuousConstSMul G X]
    (htrans : ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
      ∃ g : G, (((fun z : X ↦ g • z) '' U) ∩ V).Nonempty)
    {A : Set X} (hA : BaireMeasurableSet A) (hinv : ∀ (g : G) (z : X), g • z ∈ A ↔ z ∈ A) :
    IsMeagre A ∨ A ∈ residual X := by
  obtain ⟨U, hU, hAU⟩ := hA.residualEq_isOpen
  obtain ⟨V, hV, hAV⟩ := hA.compl.residualEq_isOpen
  have h1 : ∀ᶠ x in residual X, x ∈ A ↔ x ∈ U := hAU.mem_iff
  have h2 : ∀ᶠ x in residual X, x ∈ Aᶜ ↔ x ∈ V := hAV.mem_iff
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · left
    rw [IsMeagre]
    filter_upwards [h1] with x hx hxA
    exact hx.mp hxA
  rcases V.eq_empty_or_nonempty with rfl | hVne
  · right
    filter_upwards [h2] with x hx
    by_contra hxA
    exact hx.mp hxA
  exfalso
  obtain ⟨g, hg⟩ := htrans U V hU hV hUne hVne
  have h3 : ∀ᶠ x in residual X, g⁻¹ • x ∈ A ↔ g⁻¹ • x ∈ U :=
    (tendsto_residual_of_isOpenMap (continuous_const_smul g⁻¹) (isOpenMap_smul g⁻¹)).eventually h1
  refine not_isMeagre_of_isOpen_of_nonempty ((isOpenMap_smul g U hU).inter hV) hg ?_
  rw [IsMeagre]
  filter_upwards [h2, h3] with x hx hx' hxUV
  obtain ⟨⟨y, hy, rfl⟩, hxV⟩ := hxUV
  have h4 : g⁻¹ • g • y ∈ A := hx'.mpr (by simpa using hy)
  exact hx.mpr hxV ((hinv g⁻¹ _).mp h4)

end Toolkit.Foundations.Topology
