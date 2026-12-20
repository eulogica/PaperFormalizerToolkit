module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelBaireRealization
public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeQuotientProjective

/-!
# Constructing codes for a classwise Borel embedding

The four presentation reals code the two representative spaces and
their relations. The witness uses three more reals, coding the saturated
image and the forward and inverse coordinate partitions.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set MeasurableSpace BorelRealCode BorelRealCode.Arithmetic

local notation "Baire" => (ℕ → ℕ)

section Presentations

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]

/-- Read the original Borel relation through a measurable realization of
its representative space. -/
def transportPresentation (P : BorelQuotientPresentation X) (e : X ≃ᵐ Y) :
    BorelQuotientPresentation Y where
  relation := Setoid.comap e.symm P.relation
  relation_measurable :=
    ((e.symm.measurable.comp measurable_fst).prodMk
      (e.symm.measurable.comp measurable_snd)) P.relation_measurable

end Presentations

section Coding

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
  {A B : Set Baire} [StandardBorelSpace A] [StandardBorelSpace B]

/-- A classwise Borel embedding, transported to the specified Baire
realizations, has a witness in the coordinate-code format. -/
theorem classwiseEmbedding_has_codedWitness
    (C : ClasswiseBorelEmbedding P R) (eX : X ≃ᵐ A) (eY : Y ≃ᵐ B) :
    Nonempty (CodedQuotientEmbeddingWitness (transportPresentation P eX)
      (transportPresentation R eY) (baireCarrierGenerator A) (baireCarrierGenerator B)) := by
  let T : Set B := {b | R.quotientMap (eY.symm b) ∈ range C.map}
  have hT : MeasurableSet T :=
    (R.measurable_quotientMap.comp eY.symm.measurable) C.map_embedding.measurableSet_range
  let f : A → B := fun a => eY (C.forwardLift (eX.symm a))
  have hf : Measurable f :=
    eY.measurable.comp (C.measurable_forwardLift.comp eX.symm.measurable)
  have hForward (a : A) :
      R.quotientMap (eY.symm (f a)) = C.map (P.quotientMap (eX.symm a)) := by
    simpa only [f, eY.symm_apply_apply] using C.forwardLift_quotient (eX.symm a)
  have hLand (a : A) : f a ∈ T := ⟨P.quotientMap (eX.symm a), (hForward a).symm⟩
  let intoDomain (t : T) : {y : Y // R.quotientMap y ∈ range C.map} :=
    ⟨eY.symm t.val, t.property⟩
  have hDomain : Measurable intoDomain :=
    (eY.symm.measurable.comp measurable_subtype_coe).subtype_mk
  let g : T → A := fun t => eX (C.inverseLift (intoDomain t))
  have hg : Measurable g :=
    eX.measurable.comp (C.measurable_inverseLift.comp hDomain)
  have hInverse (t : T) :
      C.map (P.quotientMap (eX.symm (g t))) = R.quotientMap (eY.symm t.val) := by
    simpa only [g, eX.symm_apply_apply] using C.map_quotientMap_inverseLift (intoDomain t)
  have hSat ⦃b b' : B⦄ (h : (transportPresentation R eY).relation.r b b') (hb : b ∈ T) :
      b' ∈ T := by
    change R.relation.r (eY.symm b) (eY.symm b') at h
    change R.quotientMap (eY.symm b') ∈ range C.map
    rw [← R.quotientMap_eq_iff.2 h]
    exact hb
  obtain ⟨rT, hrT⟩ := exists_realCode_of_measurableSet (baireCarrierGenerator B)
    (baireCarrier_eq_generateFrom_coordinates B).symm hT
  obtain ⟨cF, hcF⟩ := CoordinateCode.exists_of_measurable
    (baireCarrier_eq_generateFrom_coordinates A).symm (measurable_subtype_coe.comp hf)
  let gT : ℕ → Set T := fun n => (Subtype.val : T → B) ⁻¹' baireCarrierGenerator B n
  have hGenT : generateFrom (range gT) = (inferInstance : MeasurableSpace T) := by
    change generateFrom (range ((fun s : Set B => (Subtype.val : T → B) ⁻¹' s) ∘
      baireCarrierGenerator B)) = (inferInstance : MeasurableSpace T)
    rw [range_comp, ← comap_generateFrom, ← baireCarrier_eq_generateFrom_coordinates B] <;> rfl
  obtain ⟨cG, hcG⟩ := CoordinateCode.exists_of_measurable hGenT
    (measurable_subtype_coe.comp hg)
  have hfRange (a : A) : cF.decode a ∈ B := by
    rw [congrFun hcF a]
    exact (f a).property
  have hgRange (t : T) : cG.decode t ∈ A := by
    rw [congrFun hcG t]
    exact (g t).property
  have hfEq (a : A) : cF.decodeInto hfRange a = f a := Subtype.ext (congrFun hcF a)
  have hgEq (t : T) : cG.decodeInto hgRange t = g t := Subtype.ext (congrFun hcG t)
  have hfImage (a : A) : cF.decodeInto hfRange a ∈ T := by
    rw [hfEq a]
    exact hLand a
  have hfEqImage (a : A) :
      (⟨cF.decodeInto hfRange a, hfImage a⟩ : T) = ⟨f a, hLand a⟩ :=
    Subtype.ext (hfEq a)
  refine ⟨
    { image := T
      imageCode := rT
      imageDenotes := hrT
      forward := cF
      forward_inTarget := hfRange
      forward_inImage := hfImage
      backward := cG
      backward_inSource := hgRange
      saturated := hSat
      reduces := ?_
      inverse_after_forward := ?_
      forward_after_inverse := ?_ }⟩
  · intro a a'
    rw [hfEq a, hfEq a']
    change P.relation.r (eX.symm a) (eX.symm a') ↔
      R.relation.r (eY.symm (f a)) (eY.symm (f a'))
    rw [← P.quotientMap_eq_iff, ← R.quotientMap_eq_iff, hForward a, hForward a']
    exact C.map_embedding.injective.eq_iff.symm
  · intro a
    rw [hgEq, hfEqImage]
    apply P.quotientMap_eq_iff.1
    exact C.map_embedding.injective ((hInverse ⟨f a, hLand a⟩).trans (hForward a))
  · intro t
    rw [hfEq, hgEq]
    apply R.quotientMap_eq_iff.1
    exact (hForward (g t)).trans (hInverse t)

/-- The four reals for the given Baire presentations lie in the actual
projective witness set. -/
theorem classwiseEmbedding_has_presentationReals
    (C : ClasswiseBorelEmbedding P R) (eX : X ≃ᵐ A) (eY : Y ≃ᵐ B)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∃ codes : PresentationReals,
      Represents baireGenerator (codes 0) A ∧ Represents baireGenerator (codes 1) B ∧
      Represents (baireCarrierPairGenerator A A) (codes 2)
        {p | (transportPresentation P eX).relation.r p.1 p.2} ∧
      Represents (baireCarrierPairGenerator B B) (codes 3)
        {p | (transportPresentation R eY).relation.r p.1 p.2} ∧
      codes ∈ quotientWitnessPresentationSet := by
  obtain ⟨rA, hrA⟩ := exists_realCode_of_measurableSet baireGenerator
    baire_eq_generateFrom_coordinates.symm hA
  obtain ⟨rB, hrB⟩ := exists_realCode_of_measurableSet baireGenerator
    baire_eq_generateFrom_coordinates.symm hB
  obtain ⟨rP, hrP⟩ := exists_realCode_of_measurableSet (baireCarrierPairGenerator A A)
    (baireCarrierPair_eq_generateFrom_coordinates A A).symm
    (transportPresentation P eX).relation_measurable
  obtain ⟨rR, hrR⟩ := exists_realCode_of_measurableSet (baireCarrierPairGenerator B B)
    (baireCarrierPair_eq_generateFrom_coordinates B B).symm
    (transportPresentation R eY).relation_measurable
  let codes : PresentationReals := ![rA, rB, rP, rR]
  exact ⟨codes, hrA, hrB, hrP, hrR,
    (mem_quotientWitnessPresentationSet_iff (transportPresentation P eX)
      (transportPresentation R eY) codes hrA hrB hrP hrR).2
      (classwiseEmbedding_has_codedWitness C eX eY)⟩

end Coding

end Papers.DixmierSpectra260926319v2.Certificate
