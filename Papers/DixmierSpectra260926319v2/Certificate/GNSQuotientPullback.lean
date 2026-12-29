module

public import Papers.DixmierSpectra260926319v2.Certificate.SurjectiveRepresentationPullback
public import Papers.DixmierSpectra260926319v2.Certificate.BorelQuotientEmbeddingFromRepresentatives
public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSNonunitalClasswise

/-!
# Quotient pullback along a surjective unital star homomorphism

Pullback preserves dimension and intertwiners. Its image consists exactly
of the irreducible codes that annihilate the kernel, a condition invariant
under unitary equivalence. The resulting quotient embedding has both
representative lifts. For a nonunital algebra one first uses its existing
classwise identification with the nonzero restriction part of the unitization.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set
open scoped CStarAlgebra
open TopologicalSpace Toolkit.Tricks.Analysis.Normed
open CollapseS2FixedDimensionRepresentationSpace
open SurjectiveRepresentationPullback

section Codes

variable {A D : Type*} [CStarAlgebra A] [CStarAlgebra D]

/-- Pull back a code without changing its Hilbert-space index. -/
noncomputable def gnsCodePullback (q : A →⋆ₐ[ℂ] D) (hq : Function.Surjective q)
    (π : GNSIrreducibleCodeSum D) : GNSIrreducibleCodeSum A :=
  ⟨π.1, ⟨pullback q π.2.val, (isIrreducibleRep_pullback_iff q hq _).2 π.2.property⟩⟩

theorem gnsCodePullback_injective (q : A →⋆ₐ[ℂ] D) (hq : Function.Surjective q) :
    Function.Injective (gnsCodePullback q hq) := by
  rintro ⟨i, π⟩ ⟨j, ρ⟩ h
  have hij : i = j := congrArg Sigma.fst h
  subst j
  have hFiber := sigma_mk_injective h
  have hRep : pullback q π.val = pullback q ρ.val := congrArg Subtype.val hFiber
  exact congrArg (Sigma.mk i) (Subtype.ext (pullback_injective q hq hRep))

theorem gnsCodePullback_measurable (q : A →⋆ₐ[ℂ] D) (hq : Function.Surjective q) :
    Measurable (gnsCodePullback q hq) := by
  apply measurable_gnsIrreducibleCodeSum_of_fibers
  intro i
  let H := GNSModel (GNSPositiveDimensionIndex i)
  letI : TopologicalSpace (RepOn D H) := pointwiseSOTTopology D H
  letI : TopologicalSpace (RepOn A H) := pointwiseSOTTopology A H
  letI : MeasurableSpace (RepOn D H) := borel _
  letI : MeasurableSpace (RepOn A H) := borel _
  have hm : Measurable (pullback (H := H) q) :=
    (measurableEmbedding_pullback q hq).measurable
  have hVal : Measurable (Subtype.val : GNSIrreducibleCode D i → RepOn D H) :=
    measurable_subtype_coe
  have hFiber : Measurable (fun π : GNSIrreducibleCode D i =>
      (⟨pullback q π.val, (isIrreducibleRep_pullback_iff q hq _).2 π.property⟩ :
        GNSIrreducibleCode A i)) :=
    (hm.comp hVal).subtype_mk
  exact (measurable_gnsIrreducibleCode_inclusion (A := A) i).comp hFiber

/-- Surjectivity reflects the same intertwining identity on every algebra element. -/
theorem gnsCodeUnitaryEquivalent_pullback_iff (q : A →⋆ₐ[ℂ] D)
    (hq : Function.Surjective q) (π ρ : GNSIrreducibleCodeSum D) :
    GNSCodeUnitaryEquivalent (gnsCodePullback q hq π) (gnsCodePullback q hq ρ) ↔
      GNSCodeUnitaryEquivalent π ρ := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨T, ?_⟩
    intro d x
    obtain ⟨a, rfl⟩ := hq d
    exact hT a x
  · rintro ⟨T, hT⟩
    exact ⟨T, fun a x => hT (q a) x⟩

theorem range_gnsCodePullback (q : A →⋆ₐ[ℂ] D) (hq : Function.Surjective q) :
    range (gnsCodePullback q hq) =
      {ρ : GNSIrreducibleCodeSum A | AnnihilatesKernel q ρ.2.val} := by
  ext ρ
  constructor
  · rintro ⟨π, rfl⟩ a ha
    change π.2.val (q a) = 0
    rw [ha, map_zero]
  · intro hρ
    have hKernel : AnnihilatesKernel q ρ.2.val := hρ
    have hp := pullback_factor q hq ρ.2.val hKernel
    have hIrred : CollapseS2IrreducibleRepresentationGDelta.IsIrreducibleRep
        (factor q hq ρ.2.val hKernel) :=
      (isIrreducibleRep_pullback_iff q hq _).1 (hp.symm ▸ ρ.2.property)
    refine ⟨⟨ρ.1, ⟨factor q hq ρ.2.val hKernel, hIrred⟩⟩, ?_⟩
    exact congrArg (Sigma.mk ρ.1) (Subtype.ext hp)

/-- A unitary intertwiner preserves annihilation of every kernel element. -/
theorem range_gnsCodePullback_saturated (q : A →⋆ₐ[ℂ] D) (hq : Function.Surjective q)
    {π ρ : GNSIrreducibleCodeSum A} (h : GNSCodeUnitaryEquivalent π ρ)
    (hπ : π ∈ range (gnsCodePullback q hq)) : ρ ∈ range (gnsCodePullback q hq) := by
  rw [range_gnsCodePullback q hq] at hπ ⊢
  obtain ⟨T, hT⟩ := h
  intro a ha
  have hz : π.2.val a = 0 := hπ a ha
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := T.surjective x
  simpa only [hz, ContinuousLinearMap.zero_apply, map_zero] using (hT a y).symm

variable [SeparableSpace A] [SeparableSpace D]
variable [MeasurableSpace (WeakDual ℂ A)] [BorelSpace (WeakDual ℂ A)]
  [MeasurableSpace (WeakDual ℂ D)] [BorelSpace (WeakDual ℂ D)]

/-- The countable-dimensional presentation of the dual embeds with Borel lifts. -/
noncomputable def gnsCodeClasswiseEmbedding_of_surjective
    (q : A →⋆ₐ[ℂ] D) (hq : Function.Surjective q)
    (a : ℕ → A) (ha : DenseRange a) (haOne : a 0 = 1)
    (d : ℕ → D) (hd : DenseRange d) (hdOne : d 0 = 1) :
    ClasswiseBorelEmbedding (gnsCodeUnitaryBorelPresentation d hd hdOne)
      (gnsCodeUnitaryBorelPresentation a ha haOne) := by
  have hEmb := CollapseS2BorelGraphSelector.kechris1995_corollary_15_2_lusin_souslin
    (gnsCodePullback q hq) (gnsCodePullback_measurable q hq) (gnsCodePullback_injective q hq)
  exact ClasswiseBorelEmbedding.ofSaturatedMeasurableEmbedding hEmb
    (fun π ρ => (gnsCodeUnitaryEquivalent_pullback_iff q hq π ρ).symm)
    (fun _ _ h hπ => range_gnsCodePullback_saturated q hq h hπ)

/-- The same comparison on the paper's pure-state quotient presentations. -/
noncomputable def pureStateClasswiseEmbedding_of_surjective
    (q : A →⋆ₐ[ℂ] D) (hq : Function.Surjective q)
    (a : ℕ → A) (ha : DenseRange a) (haOne : a 0 = 1)
    (d : ℕ → D) (hd : DenseRange d) (hdOne : d 0 = 1) :
    letI : PolishSpace {f : WeakDual ℂ A // IsPureState f} := polishSpace_pureStateWeakStar A
    letI : PolishSpace {f : WeakDual ℂ D // IsPureState f} := polishSpace_pureStateWeakStar D
    ClasswiseBorelEmbedding (pureStateGNSBorelPresentation D) (pureStateGNSBorelPresentation A) := by
  letI : PolishSpace {f : WeakDual ℂ A // IsPureState f} := polishSpace_pureStateWeakStar A
  letI : PolishSpace {f : WeakDual ℂ D // IsPureState f} := polishSpace_pureStateWeakStar D
  exact (pureStateGNSClasswiseBorelEquivalence a ha haOne).symm.toEmbedding.comp
    ((gnsCodeClasswiseEmbedding_of_surjective q hq a ha haOne d hd hdOne).comp
      (pureStateGNSClasswiseBorelEquivalence d hd hdOne).toEmbedding)

end Codes

section Unitization

variable {A D : Type*} [CStarAlgebra A] [NonUnitalCStarAlgebra D]
  [SeparableSpace A] [SeparableSpace D]
  [MeasurableSpace (WeakDual ℂ A)] [BorelSpace (WeakDual ℂ A)]
  [MeasurableSpace (WeakDual ℂ D)] [BorelSpace (WeakDual ℂ D)]
  [MeasurableSpace (WeakDual ℂ (Unitization ℂ D))] [BorelSpace (WeakDual ℂ (Unitization ℂ D))]

/-- For a nonunital algebra, an available quotient map onto its unitization
gives the same classwise embedding from the original algebra's dual. -/
noncomputable def pureStateClasswiseEmbedding_of_unitizationSurjective
    (q : A →⋆ₐ[ℂ] Unitization ℂ D) (hq : Function.Surjective q)
    (a : ℕ → A) (ha : DenseRange a) (haOne : a 0 = 1)
    (d : ℕ → Unitization ℂ D) (hd : DenseRange d) (hdOne : d 0 = 1) :
    letI : PolishSpace {f : WeakDual ℂ A // IsPureState f} := polishSpace_pureStateWeakStar A
    letI : PolishSpace {f : WeakDual ℂ D // IsPureState f} := polishSpace_pureStateWeakStar D
    ClasswiseBorelEmbedding (pureStateGNSBorelPresentation D) (pureStateGNSBorelPresentation A) := by
  letI : PolishSpace {f : WeakDual ℂ A // IsPureState f} := polishSpace_pureStateWeakStar A
  letI : PolishSpace {f : WeakDual ℂ D // IsPureState f} := polishSpace_pureStateWeakStar D
  letI : PolishSpace (Unitization ℂ D) := polishSpace_complexUnitization
  letI : StandardBorelSpace (unitizationNonzeroRestrictionCodes D) :=
    standardBorelSpace_nonunitalGNSCodes
  let S := gnsCodeUnitaryBorelPresentation d hd hdOne
  let I := S.restrictEmbedding (measurableSet_unitizationNonzeroRestrictionCodes (A := D))
    (fun _ _ h hπ => unitizationNonzeroRestrictionCodes_saturated h hπ)
  let E := nonunitalGNSClasswiseBorelEquivalence d hd hdOne
  exact (pureStateGNSClasswiseBorelEquivalence a ha haOne).symm.toEmbedding.comp
    ((gnsCodeClasswiseEmbedding_of_surjective q hq a ha haOne d hd hdOne).comp
      (I.comp E.toEmbedding))

end Unitization

end Papers.DixmierSpectra260926319v2.Certificate
