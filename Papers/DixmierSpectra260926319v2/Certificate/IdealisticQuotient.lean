module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelQuotientRestriction
public import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-!
# Class ideals and uniformization of saturated images

Class ideals are represented on the ambient space with an explicit trace
condition. This makes restricting the relation to a saturated measurable
carrier compatible with the Borel section tests.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

/-- Sigma ideals on the classes of `E`, represented on the ambient set. -/
structure ClassIdealFamily {X : Type*} (E : Setoid X) where
  small : X → Set X → Prop
  empty_small : ∀ x, small x ∅
  small_mono : ∀ x {A B}, A ⊆ B → small x B → small x A
  small_iUnion : ∀ x (A : ℕ → Set X), (∀ n, small x (A n)) → small x (⋃ n, A n)
  class_invariant : ∀ {x y}, E.r x y → ∀ A, (small x A ↔ small y A)
  class_proper : ∀ x, ¬ small x {y | E.r x y}
  class_trace : ∀ x A, (small x (A ∩ {y | E.r x y}) ↔ small x A)

/-- Idealisticity with the diagonal Borel section test of Kechris–Macdonald,
Definition 3.5. -/
def Idealistic {X : Type*} [MeasurableSpace X] (E : Setoid X) : Prop :=
  ∃ I : ClassIdealFamily E, ∀ R : Set (X × X), MeasurableSet R →
    MeasurableSet {x | I.small x {y | (x, y) ∈ R}}

universe u v

/-- Strong idealisticity retains an arbitrary standard Borel parameter in
the section test. -/
def StronglyIdealistic {X : Type u} [MeasurableSpace X] (E : Setoid X) : Prop :=
  ∃ I : ClassIdealFamily E,
    ∀ (Z : Type v) [MeasurableSpace Z] [StandardBorelSpace Z]
      (R : Set ((X × Z) × X)), MeasurableSet R →
        MeasurableSet {p : X × Z | I.small p.1 {y | (p, y) ∈ R}}

/-- The strong section test with a singleton parameter gives the ordinary
diagonal section test. -/
theorem StronglyIdealistic.toIdealistic {X : Type u} [MeasurableSpace X] {E : Setoid X}
    (hE : StronglyIdealistic.{u, v} E) : Idealistic E := by
  obtain ⟨I, hI⟩ := hE
  refine ⟨I, fun R hR ↦ ?_⟩
  let Z := PUnit.{v + 1}
  let T : Set ((X × Z) × X) := (fun p ↦ (p.1.1, p.2)) ⁻¹' R
  have hT : MeasurableSet T :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd) hR
  have hPair : Measurable (fun x : X ↦ (x, (PUnit.unit : Z))) :=
    measurable_id.prodMk measurable_const
  exact hPair (hI Z T hT)

section Restriction

variable {X : Type*} {E : Setoid X} {L : Set X}

/-- Restriction of the ideals to a saturated carrier. -/
def ClassIdealFamily.restrict (I : ClassIdealFamily E)
    (hInv : ∀ ⦃x y⦄, E.r x y → x ∈ L → y ∈ L) :
    ClassIdealFamily (Setoid.comap (Subtype.val : L → X) E) where
  small x A := I.small x.val (Subtype.val '' A)
  empty_small x := by simpa only [image_empty] using I.empty_small x.val
  small_mono := fun x {_ _} h hSmall => I.small_mono x.val (image_mono h) hSmall
  small_iUnion x A h := by
    rw [image_iUnion]
    exact I.small_iUnion x.val _ h
  class_invariant h A := I.class_invariant h (Subtype.val '' A)
  class_proper x := by
    have hImage : (Subtype.val : L → X) '' {y : L | E.r x.val y.val} =
        {y | E.r x.val y} := by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hy
        exact ⟨⟨y, hInv hy x.property⟩, hy, rfl⟩
    change ¬ I.small x.val (Subtype.val '' {y : L | E.r x.val y.val})
    rw [hImage]
    exact I.class_proper x.val
  class_trace x A := by
    have hImage : Subtype.val '' (A ∩ {y : L | E.r x.val y.val}) =
        Subtype.val '' A ∩ {y | E.r x.val y} := by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, ha.1, rfl⟩, ha.2⟩
      · rintro ⟨⟨a, ha, rfl⟩, hy⟩
        exact ⟨a, ⟨ha, hy⟩, rfl⟩
    change I.small x.val (Subtype.val '' (A ∩ {y : L | E.r x.val y.val})) ↔
      I.small x.val (Subtype.val '' A)
    rw [hImage]
    exact I.class_trace x.val _

theorem Idealistic.restrict [MeasurableSpace X] (hE : Idealistic E) (hL : MeasurableSet L)
    (hInv : ∀ ⦃x y⦄, E.r x y → x ∈ L → y ∈ L) :
    Idealistic (Setoid.comap (Subtype.val : L → X) E) := by
  obtain ⟨I, hI⟩ := hE
  refine ⟨I.restrict hInv, fun R hR ↦ ?_⟩
  let R' := Prod.map (Subtype.val : L → X) (Subtype.val : L → X) '' R
  have hEmb : MeasurableEmbedding (Subtype.val : L → X) :=
    MeasurableEmbedding.subtype_coe hL
  have hR' : MeasurableSet R' := (hEmb.prodMap hEmb).measurableSet_image.2 hR
  have hSection (x : L) : (Subtype.val : L → X) '' {y : L | (x, y) ∈ R} =
      {y : X | (x.val, y) ∈ R'} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(x, z), hz, rfl⟩
    · rintro ⟨⟨a, b⟩, hab, hEq⟩
      have ha : a = x := Subtype.ext (congrArg Prod.fst hEq)
      subst a
      exact ⟨b, hab, congrArg Prod.snd hEq⟩
  have hResult :
      {x : L | (I.restrict hInv).small x {y : L | (x, y) ∈ R}} =
        (Subtype.val : L → X) ⁻¹' {x : X | I.small x {y : X | (x, y) ∈ R'}} := by
    ext x
    change I.small x.val (Subtype.val '' {y : L | (x, y) ∈ R}) ↔
      I.small x.val {y : X | (x.val, y) ∈ R'}
    rw [hSection x]
  rw [hResult]
  exact measurable_subtype_coe (hI R' hR')

end Restriction

/-- The saturation of the image of a carrier under a reduction. -/
def saturatedReductionImage {X Y : Type*} (F : Setoid Y) (f : X → Y) (A : Set X) :
    Set Y :=
  {y | ∃ x ∈ A, F.r (f x) y}

/--
Kechris–Macdonald, Lemma 3.8. For an idealistic Borel source on a nonempty
standard Borel space, the saturated image of an invariant Borel carrier
under a Borel reduction is Borel and the inverse quotient map has a Borel
representative lift. The displayed relation equation expresses the inverse
on the target quotient. The inverse on the source follows by reduction.

Source: A. S. Kechris and H. L. Macdonald, *Borel equivalence relations and
cardinal algebras*, Fund. Math. 235 (2016), 183–198, Lemma 3.8, p. 191,
DOI 10.4064/fm242-4-2016.
-/
axiom kechrisMacdonald2016_lemma_3_8
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty X]
    (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y)
    (hI : Idealistic P.relation) (f : X → Y) (hf : Measurable f)
    (hReduce : ∀ x y, P.relation.r x y ↔ R.relation.r (f x) (f y))
    (A : Set X) (hA : MeasurableSet A)
    (hInv : ∀ ⦃x y⦄, P.relation.r x y → x ∈ A → y ∈ A) :
    MeasurableSet (saturatedReductionImage R.relation f A) ∧
    ∃ g : saturatedReductionImage R.relation f A → A, Measurable g ∧
      ∀ y, R.relation.r (f (g y).val) y.val

/-- The two pointwise inverse identities for the image and inverse lift. -/
theorem idealistic_images_and_inverse_lifts
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y)
    (hI : Idealistic P.relation) (f : X → Y) (hf : Measurable f)
    (hReduce : ∀ x y, P.relation.r x y ↔ R.relation.r (f x) (f y))
    (A : Set X) (hA : MeasurableSet A)
    (hInv : ∀ ⦃x y⦄, P.relation.r x y → x ∈ A → y ∈ A) :
    MeasurableSet (saturatedReductionImage R.relation f A) ∧
    ∃ g : saturatedReductionImage R.relation f A → A, Measurable g ∧
      (∀ y, R.relation.r (f (g y).val) y.val) ∧
      (∀ x : A, P.relation.r
        (g ⟨f x.val, ⟨x.val, x.property, R.relation.iseqv.refl _⟩⟩).val x.val) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · letI := hEmpty
    have hImage : saturatedReductionImage R.relation f A = ∅ := by
      ext y
      exact ⟨fun ⟨x, _⟩ ↦ isEmptyElim x, False.elim⟩
    letI : IsEmpty (saturatedReductionImage R.relation f A) :=
      ⟨fun y ↦ by obtain ⟨x, _⟩ := y.property; exact isEmptyElim x⟩
    refine ⟨hImage.symm ▸ MeasurableSet.empty, isEmptyElim, measurable_of_empty _, ?_, ?_⟩
    · intro y
      exact isEmptyElim y
    · intro x
      exact False.elim (hEmpty.false x.val)
  · letI := hNonempty
    obtain ⟨hImage, g, hg, hRight⟩ :=
      kechrisMacdonald2016_lemma_3_8 P R hI f hf hReduce A hA hInv
    exact ⟨hImage, g, hg, hRight, fun x ↦
      (hReduce _ _).2 (hRight ⟨f x.val, ⟨x.val, x.property, R.relation.iseqv.refl _⟩⟩)⟩

end Papers.DixmierSpectra260926319v2.Certificate

end
