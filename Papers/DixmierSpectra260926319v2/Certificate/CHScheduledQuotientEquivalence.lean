module

public import Papers.DixmierSpectra260926319v2.Certificate.CHQuotientStage
public import Mathlib.Data.Set.UnionLift

/-!
# The measurable equivalence of scheduled quotient histories

Fixing a singleton forces its point into the corresponding core. The
resulting pointwise union of the local equivalences is bijective. An
event scheduled on either side has an exact corresponding event on
the other side by matching on all later cores.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

/-- A core whose section construction fixes the singleton of a point
already contains that point. -/
theorem CHQuotientSide.mem_core_of_fixed_singleton
    {X T : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace T] [StandardBorelSpace T] {P : BorelQuotientPresentation X}
    (d : CHQuotientSide (T := T) P) (q : Quotient P.relation)
    (hFixed : d.sectionEvent ((Subtype.val : d.core → _) ⁻¹' {q}) = {q}) :
    q ∈ d.core := by
  by_contra hOutside
  have hRestrict : (Subtype.val : d.core → Quotient P.relation) ⁻¹' {q} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hOutside ((mem_singleton_iff.mp hx) ▸ x.property)
  have hEmpty : d.sectionEvent (∅ : Set d.core) = ∅ :=
    QuotientRetraction.extend_empty d.law d.label
  rw [hRestrict, hEmpty] at hFixed
  exact notMem_empty q (hFixed.symm ▸ mem_singleton q)

section Global

variable {ι X Y : Type*} [LinearOrder ι] [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {T : ι → Type*} [∀ i, MeasurableSpace (T i)] [∀ i, StandardBorelSpace (T i)]
  (stages : ∀ i, CHQuotientStage (T := T i) P R)

local notation "H" => (fun i => CHQuotientSide.core (CHQuotientStage.left (stages i)))
local notation "K" => (fun i => CHQuotientSide.core (CHQuotientStage.right (stages i)))

/-- TeX 4302–4317. A history that fixes all quotient events on both sides
gives a full ordinary measurable equivalence, agreeing on every core. -/
theorem exists_measurableQuotientEquiv_of_scheduledStages
    (earlier : ∀ i j, i ≤ j → CHStageExtension (stages i) (stages j))
    (hLeft : ∀ A : Set (Quotient P.relation), MeasurableSet A → ∃ i,
      (stages i).left.sectionEvent ((Subtype.val : H i → _) ⁻¹' A) = A)
    (hRight : ∀ A : Set (Quotient R.relation), MeasurableSet A → ∃ i,
      (stages i).right.sectionEvent ((Subtype.val : K i → _) ⁻¹' A) = A) :
    ∃ e : Quotient P.relation ≃ᵐ Quotient R.relation,
      ∀ i (x : H i), e x.val = ((stages i).coreEquiv.quotientEquiv x).val := by
  letI := measurableSingletonClass_quotient P
  letI := measurableSingletonClass_quotient R
  have hCoverH : (⋃ i, H i) = Set.univ := by
    apply eq_univ_of_forall
    intro q
    obtain ⟨i, hi⟩ := hLeft {q} (measurableSet_singleton q)
    exact mem_iUnion_of_mem i ((stages i).left.mem_core_of_fixed_singleton q hi)
  have hCoverK : (⋃ i, K i) = Set.univ := by
    apply eq_univ_of_forall
    intro q
    obtain ⟨i, hi⟩ := hRight {q} (measurableSet_singleton q)
    exact mem_iUnion_of_mem i ((stages i).right.mem_core_of_fixed_singleton q hi)
  let g (i : ι) (x : H i) : Quotient R.relation := ((stages i).coreEquiv.quotientEquiv x).val
  have hAgree (i j : ι) (x : Quotient P.relation) (hi : x ∈ H i) (hj : x ∈ H j) :
      g i ⟨x, hi⟩ = g j ⟨x, hj⟩ := by
    have h₀ := congrArg Subtype.val ((earlier i (max i j) (le_max_left i j)).coreExtends ⟨x, hi⟩)
    have h₁ := congrArg Subtype.val ((earlier j (max i j) (le_max_right i j)).coreExtends ⟨x, hj⟩)
    exact h₀.symm.trans h₁
  let F := liftCover H g hAgree hCoverH
  have hF (i : ι) (x : H i) : F x.val = g i x :=
    liftCover_coe (S := H) (f := g) (hf := hAgree) (hS := hCoverH) (i := i) x
  have hInj : Function.Injective F := by
    intro x y hxy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCoverH.symm ▸ mem_univ x)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hCoverH.symm ▸ mem_univ y)
    let k := max i j
    let u : H k := ⟨x, (earlier i k (le_max_left i j)).left_le hi⟩
    let v : H k := ⟨y, (earlier j k (le_max_right i j)).left_le hj⟩
    have hSame : (stages k).coreEquiv.quotientEquiv u = (stages k).coreEquiv.quotientEquiv v :=
      Subtype.ext ((hF k u).symm.trans (hxy.trans (hF k v)))
    exact congrArg Subtype.val ((stages k).coreEquiv.quotientEquiv.injective hSame)
  have hSurj : Function.Surjective F := by
    intro y
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCoverK.symm ▸ mem_univ y)
    let v : K i := ⟨y, hi⟩
    let u := (stages i).coreEquiv.quotientEquiv.symm v
    exact ⟨u.val, (hF i u).trans (congrArg Subtype.val ((stages i).coreEquiv.quotientEquiv.apply_symm_apply v))⟩
  have hEvent (i : ι) (B : Set (H i)) (hB : MeasurableSet B) :
      F ⁻¹' (stages i).right.sectionEvent ((stages i).coreEquiv.quotientEquiv '' B) =
        (stages i).left.sectionEvent B := by
    let D₀ := (stages i).left.sectionEvent B
    let D₁ := (stages i).right.sectionEvent ((stages i).coreEquiv.quotientEquiv '' B)
    ext x
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hCoverH.symm ▸ mem_univ x)
    let k := max i j
    let z : H k := ⟨x, (earlier j k (le_max_right i j)).left_le hj⟩
    change F z.val ∈ D₁ ↔ z.val ∈ D₀
    rw [hF k z]
    have hMatch := (earlier i k (le_max_left i j)).core_matching B hB
    change (stages k).coreEquiv.quotientEquiv '' ((Subtype.val : H k → _) ⁻¹' D₀) =
      (Subtype.val : K k → _) ⁻¹' D₁ at hMatch
    constructor
    · intro hz
      have hImage : (stages k).coreEquiv.quotientEquiv z ∈
          (stages k).coreEquiv.quotientEquiv '' ((Subtype.val : H k → _) ⁻¹' D₀) :=
        hMatch.symm ▸ hz
      obtain ⟨u, hu, heu⟩ := hImage
      exact (stages k).coreEquiv.quotientEquiv.injective heu ▸ hu
    · intro hz
      have hImage : (stages k).coreEquiv.quotientEquiv z ∈
          (stages k).coreEquiv.quotientEquiv '' ((Subtype.val : H k → _) ⁻¹' D₀) := ⟨z, hz, rfl⟩
      change (stages k).coreEquiv.quotientEquiv z ∈ ((Subtype.val : K k → _) ⁻¹' D₁)
      rw [← hMatch]
      exact hImage
  have hMeas : Measurable F := by
    intro A hA
    obtain ⟨i, hi⟩ := hRight A hA
    let B' : Set (K i) := (Subtype.val : K i → Quotient R.relation) ⁻¹' A
    let B : Set (H i) := (stages i).coreEquiv.quotientEquiv ⁻¹' B'
    have hB : MeasurableSet B :=
      (stages i).coreEquiv.quotientEquiv.measurable (measurable_subtype_coe hA)
    have hImage : (stages i).coreEquiv.quotientEquiv '' B = B' :=
      (stages i).coreEquiv.quotientEquiv.surjective.image_preimage B'
    have hAeq : (stages i).right.sectionEvent ((stages i).coreEquiv.quotientEquiv '' B) = A :=
      (congrArg (stages i).right.sectionEvent hImage).trans hi
    rw [← hAeq, hEvent i B hB]
    exact (stages i).left.measurableSet_sectionEvent hB
  let E := Equiv.ofBijective F ⟨hInj, hSurj⟩
  have hInvMeas : Measurable E.symm := by
    intro A hA
    obtain ⟨i, hi⟩ := hLeft A hA
    let B : Set (H i) := (Subtype.val : H i → Quotient P.relation) ⁻¹' A
    have hB : MeasurableSet B := measurable_subtype_coe hA
    let B' := (stages i).coreEquiv.quotientEquiv '' B
    have hB' : MeasurableSet B' :=
      (stages i).coreEquiv.quotientEquiv.measurableEmbedding.measurableSet_image.mpr hB
    let D := (stages i).right.sectionEvent B'
    have hPreimage : E ⁻¹' D = A := (hEvent i B hB).trans hi
    have hInversePreimage : E.symm ⁻¹' A = D := by
      ext y
      change E.symm y ∈ A ↔ y ∈ D
      rw [← hPreimage]
      change E (E.symm y) ∈ D ↔ y ∈ D
      rw [E.apply_symm_apply]
    rw [hInversePreimage]
    exact (stages i).right.measurableSet_sectionEvent hB'
  exact ⟨⟨E, hMeas, hInvMeas⟩, hF⟩

end Global

end Papers.DixmierSpectra260926319v2.Certificate
