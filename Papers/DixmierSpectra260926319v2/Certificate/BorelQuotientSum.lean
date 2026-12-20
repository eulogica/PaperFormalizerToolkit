module

public import Papers.DixmierSpectra260926319v2.Certificate.ParametrizedE0Coding
public import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-!
# Disjoint sums of Borel quotient presentations

The smooth summand and the Cantor-fiber summand carry disjoint tags.
The tags are repeated in the eventual-equality code.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Topology TopologicalSpace

/-- A finite disjoint union of two standard Borel spaces is standard Borel. -/
theorem standardBorelSpace_sum (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] : StandardBorelSpace (X ⊕ Y) := by
  letI := upgradeStandardBorel X
  letI := upgradeStandardBorel Y
  have hPolish : PolishSpace (X ⊕ Y) := inferInstance
  have hLeft : @MeasurableEmbedding X (X ⊕ Y) inferInstance (borel (X ⊕ Y)) Sum.inl := by
    letI : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
    letI : BorelSpace (X ⊕ Y) := ⟨rfl⟩
    exact IsOpenEmbedding.inl.measurableEmbedding
  have hRight : @MeasurableEmbedding Y (X ⊕ Y) inferInstance (borel (X ⊕ Y)) Sum.inr := by
    letI : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
    letI : BorelSpace (X ⊕ Y) := ⟨rfl⟩
    exact IsOpenEmbedding.inr.measurableEmbedding
  have hBorel : BorelSpace (X ⊕ Y) := by
    constructor
    apply le_antisymm
    · intro A hA
      obtain ⟨hA₁, hA₂⟩ := measurableSet_sum_iff.1 hA
      have hSplit : A = Sum.inl '' (Sum.inl ⁻¹' A) ∪ Sum.inr '' (Sum.inr ⁻¹' A) :=
        (image_preimage_inl_union_image_preimage_inr A).symm
      rw [hSplit]
      letI : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
      exact (hLeft.measurableSet_image.2 hA₁).union (hRight.measurableSet_image.2 hA₂)
    · intro A hA
      apply measurableSet_sum_iff.2
      letI : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
      exact ⟨hLeft.measurable hA, hRight.measurable hA⟩
  exact ⟨⟨inferInstance, hBorel, hPolish⟩⟩

attribute [local instance] standardBorelSpace_sum

section Sum

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]

def sumRelation (P : Setoid X) (R : Setoid Y) (a b : X ⊕ Y) : Prop :=
  match a, b with
  | .inl x, .inl y => P.r x y
  | .inr x, .inr y => R.r x y
  | .inl _, .inr _ => False
  | .inr _, .inl _ => False

def sumSetoid (P : Setoid X) (R : Setoid Y) : Setoid (X ⊕ Y) where
  r := sumRelation P R
  iseqv := by
    constructor
    · rintro (x | x)
      · exact P.iseqv.refl x
      · exact R.iseqv.refl x
    · rintro (x | x) (y | y) h
      · exact P.iseqv.symm h
      · exact h
      · exact h
      · exact R.iseqv.symm h
    · rintro (x | x) (y | y) (z | z) hxy hyz <;>
        first | exact P.iseqv.trans hxy hyz | exact R.iseqv.trans hxy hyz |
          exact hxy.elim | exact hyz.elim

/-- The sum relation agrees with the given relations on their summands. -/
def sumQuotientPresentation (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y) :
    letI := standardBorelSpace_sum X Y
    BorelQuotientPresentation (X ⊕ Y) := by
  letI := standardBorelSpace_sum X Y
  let left : X → X ⊕ Y := Sum.inl
  let right : Y → X ⊕ Y := Sum.inr
  have hLeft : MeasurableEmbedding left :=
    ⟨Sum.inl_injective, measurable_inl, fun _ h ↦ h.inl_image⟩
  have hRight : MeasurableEmbedding right :=
    ⟨Sum.inr_injective, measurable_inr, fun _ h ↦ h.inr_image⟩
  refine ⟨sumSetoid P.relation R.relation, ?_⟩
  have hEq :
      {p : (X ⊕ Y) × (X ⊕ Y) | (sumSetoid P.relation R.relation).r p.1 p.2} =
        (Prod.map left left '' {p : X × X | P.relation.r p.1 p.2}) ∪
        (Prod.map right right '' {p : Y × Y | R.relation.r p.1 p.2}) := by
    ext p
    constructor
    · rintro h
      rcases p with ⟨(x | x), (y | y)⟩
      · exact Or.inl ⟨(x, y), h, rfl⟩
      · exact h.elim
      · exact h.elim
      · exact Or.inr ⟨(x, y), h, rfl⟩
    · rintro (⟨⟨x, y⟩, h, rfl⟩ | ⟨⟨x, y⟩, h, rfl⟩) <;> exact h
  rw [hEq]
  exact ((hLeft.prodMap hLeft).measurableSet_image.2 P.relation_measurable).union
    ((hRight.prodMap hRight).measurableSet_image.2 R.relation_measurable)

theorem sumQuotientPresentation_inl_inl (P : BorelQuotientPresentation X)
    (R : BorelQuotientPresentation Y) (x y : X) :
    (sumQuotientPresentation P R).relation.r (.inl x) (.inl y) ↔ P.relation.r x y := Iff.rfl

theorem sumQuotientPresentation_inr_inr (P : BorelQuotientPresentation X)
    (R : BorelQuotientPresentation Y) (x y : Y) :
    (sumQuotientPresentation P R).relation.r (.inr x) (.inr y) ↔ R.relation.r x y := Iff.rfl

theorem sumQuotientPresentation_not_inl_inr (P : BorelQuotientPresentation X)
    (R : BorelQuotientPresentation Y) (x : X) (y : Y) :
    ¬ (sumQuotientPresentation P R).relation.r (.inl x) (.inr y) := id

theorem sumQuotientPresentation_not_inr_inl (P : BorelQuotientPresentation X)
    (R : BorelQuotientPresentation Y) (x : X) (y : Y) :
    ¬ (sumQuotientPresentation P R).relation.r (.inr y) (.inl x) := id

theorem countable_sumQuotient_class (P : BorelQuotientPresentation X)
    (R : BorelQuotientPresentation Y)
    (hP : ∀ x, Set.Countable {y | P.relation.r x y})
    (hR : ∀ x, Set.Countable {y | R.relation.r x y}) (a : X ⊕ Y) :
    Set.Countable {b | (sumQuotientPresentation P R).relation.r a b} := by
  cases a with
  | inl x =>
    apply ((hP x).image Sum.inl).mono
    rintro (y | y) h
    · exact ⟨y, h, rfl⟩
    · exact (sumQuotientPresentation_not_inl_inr P R x y h).elim
  | inr x =>
    apply ((hR x).image Sum.inr).mono
    rintro (y | y) h
    · exact (sumQuotientPresentation_not_inr_inl P R y x h).elim
    · exact ⟨y, h, rfl⟩

end Sum

/-- A Borel presentation of equality on a standard Borel space. -/
def equalityQuotientPresentation (T : Type*) [MeasurableSpace T] [StandardBorelSpace T] :
    BorelQuotientPresentation T where
  relation := Setoid.ker id
  relation_measurable := measurableSet_eq_fun measurable_fst measurable_snd

section SmoothAndCantor

variable (T D : Type*) [MeasurableSpace T] [MeasurableSpace D]
  [StandardBorelSpace T] [StandardBorelSpace D]

/-- The equality summand and the parameterized eventual-equality summand
together are classwise Borel isomorphic to eventual equality. -/
theorem smoothSumParametrizedE0_classwise_equiv (d : D) :
    letI := standardBorelSpace_sum T (D × (ℕ → Bool))
    Nonempty (MeasurableCantorBernstein.ClasswiseBorelEquivalence
      (sumQuotientPresentation (equalityQuotientPresentation T)
        (parametrizedEventualEqualityPresentation D)) eventualEqualityPresentation) := by
  letI := standardBorelSpace_sum T D
  letI := standardBorelSpace_sum T (D × (ℕ → Bool))
  let P := equalityQuotientPresentation T
  let R := parametrizedEventualEqualityPresentation D
  let S := sumQuotientPresentation P R
  let p : T ⊕ (D × (ℕ → Bool)) → (T ⊕ D) × (ℕ → Bool) :=
    Sum.elim (fun t ↦ (Sum.inl t, fun _ ↦ false)) (fun v ↦ (Sum.inr v.1, v.2))
  have hp : Measurable p :=
    (measurable_inl.prodMk measurable_const).sumElim
      ((measurable_inr.comp measurable_fst).prodMk measurable_snd)
  have hP (x : T) : Set.Countable {y | P.relation.r x y} := by
    have hEq : {y | P.relation.r x y} = {x} := by
      ext y
      exact eq_comm
    rw [hEq]
    exact Set.countable_singleton x
  have hTag (a b : T ⊕ (D × (ℕ → Bool))) :
      S.relation.r a b ↔ (p a).1 = (p b).1 ∧ beckerKechrisE0 (p a).2 (p b).2 := by
    rcases a with (x | x) <;> rcases b with (y | y)
    · change x = y ↔ (Sum.inl x : T ⊕ D) = Sum.inl y ∧
        beckerKechrisE0 (fun _ ↦ false) (fun _ ↦ false)
      simp [show beckerKechrisE0 (fun _ ↦ false) (fun _ ↦ false) from ⟨0, fun _ _ ↦ rfl⟩]
    · change False ↔ (Sum.inl x : T ⊕ D) = Sum.inr y.1 ∧ _
      simp
    · change False ↔ (Sum.inr x.1 : T ⊕ D) = Sum.inl y ∧ _
      simp
    · change (x.1 = y.1 ∧ beckerKechrisE0 x.2 y.2) ↔
        (Sum.inr x.1 : T ⊕ D) = Sum.inr y.1 ∧ beckerKechrisE0 x.2 y.2
      simp
  obtain ⟨code, hCode, hInj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (T ⊕ D)
  let f := encodeParametrizedE0 code ∘ p
  have hf : Measurable f := (measurable_encodeParametrizedE0 hCode).comp hp
  have hReduce (a b : T ⊕ (D × (ℕ → Bool))) :
      S.relation.r a b ↔ eventualEqualityPresentation.relation.r (f a) (f b) :=
    (hTag a b).trans (encodeParametrizedE0_reduces hInj _ _)
  obtain ⟨F⟩ := classwiseBorelEmbedding_of_countable_reduction S eventualEqualityPresentation
    f hf hReduce (countable_sumQuotient_class P R hP (countable_parametrizedEventualEquality_class D))
  let r (a : ℕ → Bool) : T ⊕ (D × (ℕ → Bool)) := Sum.inr (d, a)
  have hr : Measurable r := measurable_inr.comp (measurable_const.prodMk measurable_id)
  have hBack (a b : ℕ → Bool) :
      eventualEqualityPresentation.relation.r a b ↔ S.relation.r (r a) (r b) := by
    change beckerKechrisE0 a b ↔ d = d ∧ beckerKechrisE0 a b
    exact ⟨fun h ↦ ⟨rfl, h⟩, fun h ↦ h.2⟩
  obtain ⟨F'⟩ := classwiseBorelEmbedding_of_countable_reduction eventualEqualityPresentation
    S r hr hBack countable_beckerKechrisE0_class
  exact mottoRos2012_proposition_2_3 S eventualEqualityPresentation F F'

end SmoothAndCantor

end Papers.DixmierSpectra260926319v2.Certificate

end
