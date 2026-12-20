module

public import Papers.DixmierSpectra260926319v2.Certificate.BaireCodedRelationTests
public import Papers.DixmierSpectra260926319v2.Certificate.BaireCoordinateValidity
public import Papers.DixmierSpectra260926319v2.Certificate.CodedBaireQuotientEmbedding

/-!
# The joint test for three raw quotient-embedding reals

The two carriers and the two relations have fixed real codes. The test
for the image, forward, and inverse reals uses branches, truth assignments,
and coordinate readings. In the inverse test the input point is quantified
over the target carrier and its membership in the image is tested by a bit.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set BorelRealCode

local notation "Baire" => (ℕ → ℕ)

namespace BorelRealCode

/-- The specified bit is witnessed by a real truth assignment. -/
def HasCodeBit {A : Type*} (g : ℕ → Set A) (r : Baire) (x : A) (bit : ℕ) : Prop :=
  ∃ w : Baire, TruthValueAt g r x w bit

theorem hasCodeBit_one_iff {A : Type*} {g : ℕ → Set A} {r : Baire}
    {S : Set A} (h : Represents g r S) (x : A) : HasCodeBit g r x 1 ↔ x ∈ S :=
  (h.mem_iff_exists_truthAssignment x).symm

theorem hasCodeBit_zero_iff {A : Type*} {g : ℕ → Set A} {r : Baire}
    {S : Set A} (h : Represents g r S) (x : A) : HasCodeBit g r x 0 ↔ x ∉ S :=
  (h.not_mem_iff_exists_truthAssignment x).symm

/-- A single table witnesses the reading of every output coordinate. -/
def ReadsCodedOutput {A : Type*} (g : ℕ → Set A) (r : Baire) (x : A) (y : Baire) : Prop :=
  ∃ t : Baire, CoordinateTruthTable g r x t ∧ ReadsCoordinates t y

theorem readsCodedOutput_iff {A : Type*} {g : ℕ → Set A}
    (c : CoordinateCode g) (x : A) (y : Baire) :
    ReadsCodedOutput g c.real x y ↔ c.decode x = y :=
  (c.decode_eq_iff_exists_truthTable x y).symm

private theorem readsRestrictedOutput_iff {A : Type*} {g : ℕ → Set A} {S : Set A}
    (c : CoordinateCode (fun n => (Subtype.val : S → A) ⁻¹' g n))
    (x : S) (y : Baire) : ReadsCodedOutput g c.real x.val y ↔ c.decode x = y :=
  readsCodedOutput_iff c x y

end BorelRealCode

variable {X Y : Set Baire}

/-- The raw tests for a coded quotient embedding relative to the fixed
carrier and relation codes. Each failed condition has a branch or a tuple
of points and truth reals as evidence. -/
structure RawQuotientWitnessTests
    (g : ℕ → Set Baire) (gX : ℕ → Set X) (gY : ℕ → Set Y)
    (gE : ℕ → Set (X × X)) (gR : ℕ → Set (Y × Y))
    (rX rY rE rR image forward backward : Baire) : Prop where
  imageValid : ∀ b : Baire, ¬ InfiniteBranchFrom (labelsOfReal image) [] b
  forwardValid : CoordinateTreesValid forward
  backwardValid : CoordinateTreesValid backward
  forwardRows : ¬ ∃ (x : X) (t : Baire) (n : ℕ),
    CoordinateTruthTable gX forward x t ∧ CoordinateRowFailure t n
  backwardRows : ¬ ∃ (y : Y) (t : Baire) (n : ℕ),
    HasCodeBit gY image y 1 ∧ CoordinateTruthTable gY backward y t ∧ CoordinateRowFailure t n
  forwardRange : ¬ ∃ (x : X) (u : Baire), ReadsCodedOutput gX forward x u ∧ HasCodeBit g rY u 0
  backwardRange : ¬ ∃ (y : Y) (u : Baire), HasCodeBit gY image y 1 ∧
    ReadsCodedOutput gY backward y u ∧ HasCodeBit g rX u 0
  intoImage : ¬ ∃ (x : X) (y : Y), ReadsCodedOutput gX forward x y.val ∧ HasCodeBit gY image y 0
  saturated : ¬ ∃ y z : Y, HasCodeBit gR rR (y, z) 1 ∧
    HasCodeBit gY image y 1 ∧ HasCodeBit gY image z 0
  reduces : ¬ ∃ (x x' : X) (y y' : Y),
    ReadsCodedOutput gX forward x y.val ∧ ReadsCodedOutput gX forward x' y'.val ∧
    ((HasCodeBit gE rE (x, x') 1 ∧ HasCodeBit gR rR (y, y') 0) ∨
      (HasCodeBit gE rE (x, x') 0 ∧ HasCodeBit gR rR (y, y') 1))
  inverseAfterForward : ¬ ∃ (x : X) (y : Y) (z : X), HasCodeBit gY image y 1 ∧
    ReadsCodedOutput gX forward x y.val ∧ ReadsCodedOutput gY backward y z.val ∧
    HasCodeBit gE rE (z, x) 0
  forwardAfterInverse : ¬ ∃ (y : Y) (x : X) (z : Y), HasCodeBit gY image y 1 ∧
    ReadsCodedOutput gY backward y x.val ∧ ReadsCodedOutput gX forward x z.val ∧
    HasCodeBit gR rR (z, y) 0

/-- The joint raw tests are equivalent to an actual coded quotient witness
whose three real codes are the proposed reals. -/
theorem rawQuotientWitnessTests_iff_exists
    [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y)
    {g : ℕ → Set Baire} {gX : ℕ → Set X} {gY : ℕ → Set Y}
    {gE : ℕ → Set (X × X)} {gR : ℕ → Set (Y × Y)}
    {rX rY rE rR image forward backward : Baire}
    (hX : Represents g rX X) (hY : Represents g rY Y)
    (hE : Represents gE rE {p | P.relation.r p.1 p.2})
    (hR : Represents gR rR {p | R.relation.r p.1 p.2}) :
    RawQuotientWitnessTests g gX gY gE gR rX rY rE rR image forward backward ↔
      ∃ w : CodedQuotientEmbeddingWitness P R gX gY,
        w.imageCode = image ∧ w.forward.real = forward ∧ w.backward.real = backward := by
  classical
  constructor
  · intro h
    obtain ⟨S, hS⟩ := (exists_represents_iff_forall_not_infiniteBranch gY image).mpr h.imageValid
    obtain ⟨f, hf⟩ := (exists_coordinateCode_iff_valid_no_truthFailure gX forward).mpr
      ⟨h.forwardValid, h.forwardRows⟩
    let gS : ℕ → Set S := fun n => (Subtype.val : S → Y) ⁻¹' gY n
    obtain ⟨b, hb⟩ := (exists_coordinateCode_iff_valid_no_truthFailure gS backward).mpr
      ⟨h.backwardValid, by
        rintro ⟨y, t, n, ht, hn⟩
        exact h.backwardRows ⟨y.val, t, n, (hasCodeBit_one_iff hS _).mpr y.property, ht, hn⟩⟩
    subst forward
    subst backward
    have hfY : ∀ x, f.decode x ∈ Y := by
      intro x
      by_contra hx
      exact h.forwardRange ⟨x, f.decode x, (readsCodedOutput_iff f x _).mpr rfl,
        (hasCodeBit_zero_iff hY _).mpr hx⟩
    have hbX : ∀ y, b.decode y ∈ X := by
      intro y
      by_contra hy
      exact h.backwardRange ⟨y.val, b.decode y, (hasCodeBit_one_iff hS _).mpr y.property,
        (readsRestrictedOutput_iff b y _).mpr rfl, (hasCodeBit_zero_iff hX _).mpr hy⟩
    let F := f.decodeInto hfY
    let B := b.decodeInto hbX
    have hfS : ∀ x, F x ∈ S := by
      intro x
      by_contra hx
      exact h.intoImage ⟨x, F x, (readsCodedOutput_iff f x _).mpr rfl,
        (hasCodeBit_zero_iff hS _).mpr hx⟩
    refine ⟨{
      image := S
      imageCode := image
      imageDenotes := hS
      forward := f
      forward_inTarget := hfY
      forward_inImage := hfS
      backward := b
      backward_inSource := hbX
      saturated := ?_
      reduces := ?_
      inverse_after_forward := ?_
      forward_after_inverse := ?_ }, rfl, rfl, rfl⟩
    · intro y z hyz hy
      by_contra hz
      exact h.saturated ⟨y, z, (hasCodeBit_one_iff hR _).mpr hyz,
        (hasCodeBit_one_iff hS _).mpr hy, (hasCodeBit_zero_iff hS _).mpr hz⟩
    · intro x x'
      have hx := (readsCodedOutput_iff f x (F x).val).mpr rfl
      have hx' := (readsCodedOutput_iff f x' (F x').val).mpr rfl
      constructor
      · intro he
        by_contra hr
        exact h.reduces ⟨x, x', F x, F x', hx, hx',
          Or.inl ⟨(hasCodeBit_one_iff hE _).mpr he, (hasCodeBit_zero_iff hR _).mpr hr⟩⟩
      · intro hr
        by_contra he
        exact h.reduces ⟨x, x', F x, F x', hx, hx',
          Or.inr ⟨(hasCodeBit_zero_iff hE _).mpr he, (hasCodeBit_one_iff hR _).mpr hr⟩⟩
    · intro x
      let y : S := ⟨F x, hfS x⟩
      by_contra hx
      exact h.inverseAfterForward ⟨x, y.val, B y, (hasCodeBit_one_iff hS _).mpr y.property,
        (readsCodedOutput_iff f x _).mpr rfl, (readsRestrictedOutput_iff b y _).mpr rfl,
        (hasCodeBit_zero_iff hE _).mpr hx⟩
    · intro y
      by_contra hy
      exact h.forwardAfterInverse ⟨y.val, B y, F (B y), (hasCodeBit_one_iff hS _).mpr y.property,
        (readsRestrictedOutput_iff b y _).mpr rfl, (readsCodedOutput_iff f (B y) _).mpr rfl,
        (hasCodeBit_zero_iff hR _).mpr hy⟩
  · rintro ⟨w, rfl, rfl, rfl⟩
    have hS := w.imageDenotes
    let gS : ℕ → Set w.image := fun n => (Subtype.val : w.image → Y) ⁻¹' gY n
    have hf := (exists_coordinateCode_iff_valid_no_truthFailure gX w.forward.real).mp ⟨w.forward, rfl⟩
    have hb := (exists_coordinateCode_iff_valid_no_truthFailure gS w.backward.real).mp ⟨w.backward, rfl⟩
    let F := w.forward.decodeInto w.forward_inTarget
    let B := w.backward.decodeInto w.backward_inSource
    have hReadF (x : X) (y : Y) : ReadsCodedOutput gX w.forward.real x y.val → F x = y :=
      fun h => Subtype.ext ((readsCodedOutput_iff w.forward x y.val).mp h)
    have hReadB (y : w.image) (x : X) :
        ReadsCodedOutput gY w.backward.real y.val x.val → B y = x :=
      fun h => Subtype.ext ((readsRestrictedOutput_iff w.backward y x.val).mp h)
    refine {
      imageValid := (exists_represents_iff_forall_not_infiniteBranch gY _).mp ⟨w.image, hS⟩
      forwardValid := hf.1
      backwardValid := hb.1
      forwardRows := hf.2
      backwardRows := ?_
      forwardRange := ?_
      backwardRange := ?_
      intoImage := ?_
      saturated := ?_
      reduces := ?_
      inverseAfterForward := ?_
      forwardAfterInverse := ?_ }
    · rintro ⟨y, t, n, hy, ht, hn⟩
      let yS : w.image := ⟨y, (hasCodeBit_one_iff hS y).mp hy⟩
      exact hb.2 ⟨yS, t, n, ht, hn⟩
    · rintro ⟨x, u, hu, hout⟩
      exact (hasCodeBit_zero_iff hY u).mp hout
        (((readsCodedOutput_iff w.forward x u).mp hu) ▸ w.forward_inTarget x)
    · rintro ⟨y, u, hy, hu, hout⟩
      let yS : w.image := ⟨y, (hasCodeBit_one_iff hS y).mp hy⟩
      exact (hasCodeBit_zero_iff hX u).mp hout
        (((readsRestrictedOutput_iff w.backward yS u).mp hu) ▸ w.backward_inSource yS)
    · rintro ⟨x, y, hy, hout⟩
      exact (hasCodeBit_zero_iff hS y).mp hout (hReadF x y hy ▸ w.forward_inImage x)
    · rintro ⟨y, z, hyz, hy, hz⟩
      exact (hasCodeBit_zero_iff hS z).mp hz
        (w.saturated ((hasCodeBit_one_iff hR _).mp hyz) ((hasCodeBit_one_iff hS y).mp hy))
    · rintro ⟨x, x', y, y', hy, hy', hMismatch⟩
      have hyEq := hReadF x y hy
      have hy'Eq := hReadF x' y' hy'
      subst y
      subst y'
      rcases hMismatch with ⟨he, hr⟩ | ⟨he, hr⟩
      · exact (hasCodeBit_zero_iff hR _).mp hr ((w.reduces x x').mp ((hasCodeBit_one_iff hE _).mp he))
      · exact (hasCodeBit_zero_iff hE _).mp he ((w.reduces x x').mpr ((hasCodeBit_one_iff hR _).mp hr))
    · rintro ⟨x, y, z, hy, hxy, hyz, hz⟩
      have hyEq := hReadF x y hxy
      subst y
      let yS : w.image := ⟨F x, w.forward_inImage x⟩
      have hzEq := hReadB yS z hyz
      subst z
      exact (hasCodeBit_zero_iff hE _).mp hz (w.inverse_after_forward x)
    · rintro ⟨y, x, z, hy, hyx, hxz, hz⟩
      let yS : w.image := ⟨y, (hasCodeBit_one_iff hS y).mp hy⟩
      have hxEq := hReadB yS x hyx
      subst x
      have hzEq := hReadF (B yS) z hxz
      subst z
      exact (hasCodeBit_zero_iff hR _).mp hz (w.forward_after_inverse yS)

end Papers.DixmierSpectra260926319v2.Certificate
