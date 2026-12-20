module

public import Papers.LiminaryCharacterization20261113.Helpers.IdealRepresentationExtension
public import Papers.LiminaryCharacterization20261113.Helpers.StrictPositiveWeights
public import Toolkit.Foundations.Operator.CompactOperators

/-! # Represented support bounds for hereditary sections -/

public section

universe u v

namespace Papers.LiminaryCharacterization20261113

open Set Helpers
open scoped Topology

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- [The element weight of b at t is zero if and only if b belongs to the primitive
kernel at t](goal). -/
-- @node: elementWeight_eq_zero_iff_mem_algebraKernel
lemma elementWeight_eq_zero_iff_mem_algebraKernel (b : A) (t : Spectrum A) :
    elementWeight b t = 0 ↔ b ∈ algebraKernel t := by
  refine Quotient.inductionOn t ?_
  intro π
  change π.closedRangeDimension b = 0 ↔ π.ρ b = 0
  exact not_iff_not.mp
    (pos_iff_ne_zero.symm.trans (π.closedRangeDimension_pos_iff_nonzero b))

/-- If [t lies outside U](hyp:ht), then [every element of the ideal associated
with U belongs to the primitive kernel at t](goal). -/
-- @node: idealOfSet_le_algebraKernel_of_not_mem
lemma idealOfSet_le_algebraKernel_of_not_mem (U : Set (Spectrum A))
    {t : Spectrum A} (ht : t ∉ U) :
    (idealOfSet U : Set A) ⊆ algebraKernel t := by
  intro b hb
  have hle : idealOfSet U ≤ spectrumKernelIdeal t :=
    iInf_le (fun s : (Uᶜ : Set (Spectrum A)) ↦ spectrumKernelIdeal s.1) ⟨t, ht⟩
  have hmem : b ∈ (spectrumKernelIdeal t : Set A) := hle hb
  rw [show (spectrumKernelIdeal t : Set A) = algebraKernel t from
    Classical.choose_spec (algebraKernel_isTwoSidedIdeal t)] at hmem
  exact hmem

/-- If [t lies outside U](hyp:ht), then [every element b of the hereditary section
algebra associated with U and a has ambient element weight zero at t](goal). -/
-- @node: sectionHereditaryAlgebra_elementWeight_eq_zero_outside
lemma sectionHereditaryAlgebra_elementWeight_eq_zero_outside
    (U : Set (Spectrum A)) (a : A) (b : sectionHereditaryAlgebra U a)
    {t : Spectrum A} (ht : t ∉ U) : elementWeight (b : A) t = 0 := by
  apply (elementWeight_eq_zero_iff_mem_algebraKernel (b : A) t).mpr
  exact idealOfSet_le_algebraKernel_of_not_mem U ht b.property.1

/-- If [the Hilbert subspace P is contained in Q](hyp:hPQ), then [the dimension of
P is at most that of Q, with infinite dimensions recorded as infinity](goal). -/
-- @node: hilbertDimension_mono_of_le
lemma hilbertDimension_mono_of_le {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {P Q : Submodule ℂ H} (hPQ : P ≤ Q) :
    hilbertDimension P ≤ hilbertDimension Q := by
  classical
  by_cases hQ : FiniteDimensional ℂ Q
  · have : FiniteDimensional ℂ Q := hQ
    have hP : FiniteDimensional ℂ P := FiniteDimensional.of_injective
      (Submodule.inclusion hPQ) (Submodule.inclusion_injective hPQ)
    simp only [hilbertDimension, if_pos hP, if_pos hQ]
    exact_mod_cast LinearMap.finrank_le_finrank_of_injective
      (Submodule.inclusion_injective hPQ)
  · simp only [hilbertDimension, if_neg hQ, le_top]

/-- If [a is positive](hyp:ha) and [b belongs to the hereditary algebra generated
by a](hyp:hb), then [the closed range of the operator representing b is contained
in the closed range of the operator representing a](goal). -/
-- @node: hereditaryAlgebra_represented_closedRange_le
lemma hereditaryAlgebra_represented_closedRange_le
    (π : HilbertRepresentation.{u, v} A) {a b : A} (ha : Positive a)
    (hb : b ∈ hereditaryAlgebra a) :
    (LinearMap.range (π.ρ b).toLinearMap).topologicalClosure ≤
      (LinearMap.range (π.ρ a).toLinearMap).topologicalClosure := by
  have hself : IsSelfAdjoint a := by
    let := CStarAlgebra.spectralOrder A
    have := CStarAlgebra.spectralOrderedRing A
    exact IsSelfAdjoint.of_nonneg ha
  apply Submodule.topologicalClosure_minimal
  · rintro _ ⟨x, rfl⟩
    exact hereditaryAlgebra_represented_range_le π hself hb x
  · exact Submodule.isClosed_topologicalClosure _

/-- If [a is positive](hyp:ha) and [b belongs to the hereditary algebra generated
by a](hyp:hb), then [the element weight of b at any spectrum point t is at most
the element weight of a there](goal). -/
-- @node: elementWeight_le_of_mem_hereditaryAlgebra
lemma elementWeight_le_of_mem_hereditaryAlgebra {a b : A} (ha : Positive a)
    (hb : b ∈ hereditaryAlgebra a) (t : Spectrum A) :
    elementWeight b t ≤ elementWeight a t := by
  refine Quotient.inductionOn t ?_
  intro π
  exact hilbertDimension_mono_of_le
    (hereditaryAlgebra_represented_closedRange_le π ha hb)

/-- If [a defines a local section on U around t](hyp:hs), then [every element b of
its hereditary section algebra has finite ambient element weight at every spectrum
point s](goal). -/
-- @node: sectionHereditaryAlgebra_elementWeight_lt_top
lemma sectionHereditaryAlgebra_elementWeight_lt_top
    {t : Spectrum A} {U : Set (Spectrum A)} {a : A} (hs : LocalSection A t U a)
    (b : sectionHereditaryAlgebra U a) (s : Spectrum A) :
    elementWeight (b : A) s < ⊤ := by
  by_cases hsU : s ∈ U
  · exact lt_of_le_of_lt
      (elementWeight_le_of_mem_hereditaryAlgebra hs.positive b.property.2 s)
      (hs.finiteSupport s hsU).2
  · rw [sectionHereditaryAlgebra_elementWeight_eq_zero_outside U a b hsU]
    exact ENat.top_pos


/-- If [I is closed](hyp:hI) and [the irreducible representation π does not annihilate
I](hyp:hnonzero), then [as e follows an approximate unit of I, the operator
representing a e a applied to x converges to the operator representing a squared
applied to x](goal). -/
-- @node: ideal_sandwich_approximateUnit_strong
lemma ideal_sandwich_approximateUnit_strong
    (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A))
    (π : HilbertRepresentation.{u, v} A) (hnonzero : ∃ c ∈ I, π.ρ c ≠ 0)
    [PartialOrder (idealSubalgebra I hI)] [StarOrderedRing (idealSubalgebra I hI)]
    (a : A) (x : π.H) :
    Filter.Tendsto (fun e : idealSubalgebra I hI ↦ π.ρ (a * (e : A) * a) x)
      (CStarAlgebra.approximateUnit (idealSubalgebra I hI)) (𝓝 (π.ρ (a * a) x)) := by
  let σ := idealRestrictionRepresentation I hI π hnonzero
  have hext : idealExtensionStarAlgHom I hI σ = π.ρ :=
    idealExtensionStarAlgHom_unique I hI σ π.ρ (fun _ ↦ rfl)
  have hval : idealExtensionOperator I hI σ a = π.ρ a :=
    congrArg (fun f : A →⋆ₙₐ[ℂ] (π.H →L[ℂ] π.H) ↦ f a) hext
  have ht := idealExtensionOperator_strong I hI σ a (π.ρ a x)
  rw [hval] at ht
  change Filter.Tendsto
    (fun e : idealSubalgebra I hI ↦ π.ρ (a * (e : A)) (π.ρ a x)) _ _ at ht
  simp only [map_mul, mul_apply_eq_comp] at ht ⊢
  exact ht

/-- If [I is closed](hyp:hI), [π does not annihilate I](hyp:hnonzero), and
[a is positive](hyp:ha), then [the closed linear span of the ranges of all represented
elements in the intersection of I with the hereditary algebra generated by a equals
the closed range of the operator representing a](goal). -/
-- @node: idealHereditary_represented_essentialSpace
lemma idealHereditary_represented_essentialSpace
    (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A))
    (π : HilbertRepresentation.{u, v} A) (hnonzero : ∃ c ∈ I, π.ρ c ≠ 0)
    {a : A} (ha : Positive a) :
    (⨆ b : ↥(idealSubalgebra I hI ⊓ hereditaryAlgebra a),
      LinearMap.range (π.ρ (b : A)).toLinearMap).topologicalClosure =
        (LinearMap.range (π.ρ a).toLinearMap).topologicalClosure := by
  let S := idealSubalgebra I hI ⊓ hereditaryAlgebra a
  let E := (⨆ b : S, LinearMap.range (π.ρ (b : A)).toLinearMap).topologicalClosure
  have hself : IsSelfAdjoint a := by
    let := CStarAlgebra.spectralOrder A
    have := CStarAlgebra.spectralOrderedRing A
    exact IsSelfAdjoint.of_nonneg ha
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal
    · apply iSup_le
      intro b
      exact (Submodule.le_topologicalClosure _).trans
        (hereditaryAlgebra_represented_closedRange_le π ha b.property.2)
    · exact Submodule.isClosed_topologicalClosure _
  · have hrep : IsSelfAdjoint (π.ρ a) := hself.map π.ρ
    rw [← Toolkit.Foundations.Operator.IsSelfAdjoint.closure_range_mul_self (π.ρ a) hrep]
    apply Submodule.topologicalClosure_minimal
    · rintro _ ⟨x, rfl⟩
      let := CStarAlgebra.spectralOrder (idealSubalgebra I hI)
      have := CStarAlgebra.spectralOrderedRing (idealSubalgebra I hI)
      have ht := ideal_sandwich_approximateUnit_strong I hI π hnonzero a x
      have hmem (e : idealSubalgebra I hI) : π.ρ (a * (e : A) * a) x ∈ E := by
        have he : a * (e : A) * a ∈ S := by
          refine ⟨I.mul_mem_right _ _ (I.mul_mem_left _ _ e.property), ?_⟩
          exact NonUnitalStarSubalgebra.le_topologicalClosure _
            (NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨(e : A), rfl⟩)
        exact Submodule.le_topologicalClosure _
          ((le_iSup (fun b : S ↦ LinearMap.range (π.ρ (b : A)).toLinearMap)
            ⟨a * (e : A) * a, he⟩) ⟨x, rfl⟩)
      have hx := (Submodule.isClosed_topologicalClosure _).mem_of_tendsto ht
        (Filter.Eventually.of_forall hmem)
      change π.ρ a (π.ρ a x) ∈ E
      simp only [map_mul, mul_apply_eq_comp] at hx
      exact hx
    · exact Submodule.isClosed_topologicalClosure _

/-- If [b is strictly positive in the hereditary section algebra associated with U
and a](hyp:hb), then [the closed range of its ambient represented operator equals
the closed linear span of the ranges of all represented elements of that section
algebra](goal). -/
-- @node: sectionStrictlyPositive_represented_essentialSpace
lemma sectionStrictlyPositive_represented_essentialSpace
    (U : Set (Spectrum A)) (a : A) (b : sectionHereditaryAlgebra U a)
    (hb : HereditarySectionStrictPositive U a b) (π : HilbertRepresentation.{u, v} A) :
    (LinearMap.range (π.ρ (b : A)).toLinearMap).topologicalClosure =
      (⨆ c : sectionHereditaryAlgebra U a,
        LinearMap.range (π.ρ (c : A)).toLinearMap).topologicalClosure := by
  let B := sectionHereditaryAlgebra U a
  let ρ : B →⋆ₙₐ[ℂ] (π.H →L[ℂ] π.H) :=
    π.ρ.comp (NonUnitalStarSubalgebraClass.subtype B)
  have hself : IsSelfAdjoint b := by
    let := CStarAlgebra.spectralOrder B
    have := CStarAlgebra.spectralOrderedRing B
    exact IsSelfAdjoint.of_nonneg hb.1
  apply le_antisymm
  · exact Submodule.topologicalClosure_mono
      (le_iSup (fun c : B ↦ LinearMap.range (π.ρ (c : A)).toLinearMap) b)
  · apply Submodule.topologicalClosure_minimal
    · apply iSup_le
      intro c y hy
      obtain ⟨x, rfl⟩ := hy
      have hc : c ∈ hereditaryAlgebra b := by
        rw [hb.2]
        trivial
      exact hereditaryAlgebra_starAlgHom_range_le ρ hself hc x
    · exact Submodule.isClosed_topologicalClosure _

/-- If [a is positive](hyp:ha), [b is strictly positive in its hereditary section
algebra over U](hyp:hb), and [s is a spectrum point where the ideal associated with
U acts nontrivially](hyp:hs), then [the ambient element weights of b and a at s
are equal](goal). -/
-- @node: sectionHereditary_elementWeight_eq_of_strictlyPositive
lemma sectionHereditary_elementWeight_eq_of_strictlyPositive
    (U : Set (Spectrum A)) {a : A} (ha : Positive a)
    (b : sectionHereditaryAlgebra U a) (hb : HereditarySectionStrictPositive U a b)
    (s : Spectrum A) (hs : s ∈ idealOpenSet (idealOfSet U)) :
    elementWeight (b : A) s = elementWeight a s := by
  revert hs
  refine Quotient.inductionOn s ?_
  intro π hs
  have hn : ∃ c ∈ idealOfSet U, π.ρ c ≠ 0 :=
    (ideal_not_annihilated_iff (idealOfSet U) π).mp hs
  change Helpers.hilbertDimension
    ((LinearMap.range (π.ρ (b : A)).toLinearMap).topologicalClosure) =
      Helpers.hilbertDimension ((LinearMap.range (π.ρ a).toLinearMap).topologicalClosure)
  rw [sectionStrictlyPositive_represented_essentialSpace U a b hb π]
  exact congrArg (fun W : Submodule ℂ π.H ↦ Helpers.hilbertDimension W)
    (idealHereditary_represented_essentialSpace (idealOfSet U) (idealOfSet_isClosed U) π hn ha)

end Papers.LiminaryCharacterization20261113


