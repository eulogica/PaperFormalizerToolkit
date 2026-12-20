module

public import Papers.LiminaryCharacterization20261113.T4
public import Papers.LiminaryCharacterization20261113.T5
public import Papers.LiminaryCharacterization20261113.Helpers.CompactWeightedLastDerivative
public import Papers.LiminaryCharacterization20261113.Helpers.LiminaryTypeI

/-! # Compact spectra and the maximal Fell-rank ideals -/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

open Set Helpers

-- @env: S2
variable {A : Type} [NonUnitalCStarAlgebra A]

-- @node: primitiveQuotientNorm_unit_ge_one
/-- If [multiplication on the left by an element leaves every algebra element unchanged](hyp:he),
[the norm of its image in any primitive quotient is at least one](goal). -/
lemma primitiveQuotientNorm_unit_ge_one (e : A) (he : ∀ a : A, e * a = a)
    (p : Toolkit.Tricks.Analysis.Normed.PrimitiveSpectrum A) :
    1 ≤ Toolkit.Tricks.Analysis.Normed.primitiveQuotientNorm p e := by
  obtain ⟨π, hπ⟩ := p.property
  obtain ⟨a, ha⟩ := π.property.1
  have hmul : π.val.hom e * π.val.hom a = π.val.hom a := by
    rw [← map_mul, he]
  have hnorm := norm_mul_le (π.val.hom e) (π.val.hom a)
  rw [hmul] at hnorm
  have hpos : 0 < ‖π.val.hom a‖ := norm_pos_iff.mpr ha
  have hone : 1 ≤ ‖π.val.hom e‖ := by nlinarith
  apply hone.trans
  change ‖π.val.hom e‖ ≤ Metric.infDist e (p.val : Set A)
  rw [← hπ]
  exact π.val.norm_hom_le_infDist_kernel e

-- @node: compactPrimitiveSpectrum_of_hasUnit
/-- If [the algebra has a multiplicative identity](hyp:hunit), then
[its primitive spectrum is compact](goal). -/
lemma compactPrimitiveSpectrum_of_hasUnit (hunit : HasUnit A) :
    CompactSpace (PrimitiveSpectrum A) := by
  obtain ⟨e, he⟩ := hunit
  have hlevel : {p : Toolkit.Tricks.Analysis.Normed.PrimitiveSpectrum A |
      (1 : ℝ) ≤ Toolkit.Tricks.Analysis.Normed.primitiveQuotientNorm p e} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    exact primitiveQuotientNorm_unit_ge_one e (fun a ↦ (he a).1) p
  have hcompact : IsCompact
      (Set.univ : Set (Toolkit.Tricks.Analysis.Normed.PrimitiveSpectrum A)) := by
    rw [← hlevel]
    exact Toolkit.Tricks.Analysis.Normed.isCompact_primitiveQuotientNorm_ge e 1 zero_lt_one
  have hdual : IsCompact (Set.univ : Set (Spectrum A)) := by
    apply spectrumToolkitKernel_isInducing.isCompact_iff.mpr
    rw [Set.image_univ, spectrumToolkitKernel_surjective.range_eq]
    exact hcompact
  constructor
  have himage := hdual.image (primitiveKernelMap_continuous (A := A))
  rw [Set.image_univ, primitiveKernelMap_surjective.range_eq] at himage
  exact himage

-- @node: compactSpectrum_of_compactPrimitiveSpectrum
/-- If [the primitive spectrum is compact](hyp:hc), then
[the spectrum of irreducible representations is compact](goal). -/
lemma compactSpectrum_of_compactPrimitiveSpectrum
    (hc : CompactSpace (PrimitiveSpectrum A)) : CompactSpace (Spectrum A) := by
  constructor
  apply primitiveKernelMap_isInducing.isCompact_iff.mpr
  rw [Set.image_univ, primitiveKernelMap_surjective.range_eq]
  exact hc.isCompact_univ

-- @node: compact_spectrum_preliminary
/-- Suppose the algebra is [separable](hyp:hSep), [nonzero with compact primitive
spectrum](hyp:hc), and [preliminary](hyp:hA), and assume [the Archbold–Somerset trace
estimate](hyp:htrace). Then [there are a countable ordinal α and an integer d at least one
such that the Pedersen length is α + 1, the Pedersen rank is ω · α + d, and the dimension
weight derivative at α is compact with greatest dimension d](goal). -/
lemma compact_spectrum_preliminary (hSep : Separability A) (hc : CompactSpectrumNonzero A)
    (hA : IsPreliminary A) (htrace : ArchboldSomersetTraceEstimate.{0, 1}) :
    ∃ α < omegaOne, ∃ d : ℕ, 1 ≤ d ∧ pedersenLength A = α + 1 ∧
      pedersenRank A = omegaMul α + d ∧
      IsCompact (weightDerivative (dimensionWeight A) α) ∧
      IsGreatest (dimensionWeight A '' weightDerivative (dimensionWeight A) α) (d : ℕ∞) := by
  have : CompactSpace (Spectrum A) := compactSpectrum_of_compactPrimitiveSpectrum hc.2
  have : Nonempty (Spectrum A) := nonempty_spectrum_of_nontrivial hc.1
  have hw := dimensionWeight_isWeight_of_separable hSep htrace
  exact compact_weighted_last_derivative (dimensionWeight A) dimensionWeight_pos hA.2
    (derivative_exhausts _ (dimensionWeight_preliminarySpace hA hw)).1

-- @node: compact_fellRank_attained
/-- For [a type I algebra](hyp:hA) with nonempty compact spectrum, if
[every point has Fell rank below infinity](hyp:hfinite), then
[some point has Fell rank equal to the global Fell rank](goal). -/
lemma compact_fellRank_attained (hA : IsTypeI A) [CompactSpace (Spectrum A)]
    [Nonempty (Spectrum A)] (hfinite : ∀ t : Spectrum A, pointFellRank hA t ≠ ⊤) :
    ∃ t : Spectrum A, fellRank hA = pointFellRank hA t := by
  classical
  choose η hη using fun t ↦ WithTop.ne_top_iff_exists.mp (hfinite t)
  have hcover : (Set.univ : Set (Spectrum A)) ⊆
      ⋃ t, {s : Spectrum A | pointFellRank hA s ≤ ((η t) : WithTop Ordinal)} := by
    intro t _
    exact Set.mem_iUnion.mpr ⟨t, (hη t).ge⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun t ↦ {s : Spectrum A | pointFellRank hA s ≤ ((η t) : WithTop Ordinal)})
    (fun t ↦ pointFellRank_sublevel_isOpen hA (η t)) hcover
  have hne : F.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty (Spectrum A)›
    obtain ⟨t, ht, _⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
    exact ⟨t, ht⟩
  obtain ⟨t, _, hmax⟩ := F.exists_max_image (pointFellRank hA) hne
  refine ⟨t, le_antisymm (iSup_le fun s ↦ ?_) (le_iSup (pointFellRank hA) t)⟩
  obtain ⟨r, hr, hs⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ s))
  exact (hs.trans (hη r).le).trans (hmax r hr)

-- @node: compact_spectrum_fell_of_typeI
/-- Suppose the algebra is [separable](hyp:hSep), [has nontrivial nondegenerate irreducible
representations](hyp:hRep), is [nonzero with compact primitive spectrum](hyp:hc), is
[type I](hyp:hA), and is [liminary](hyp:hlim). Assuming [the Archbold–Somerset trace
estimate](hyp:htrace) and [local triviality of homogeneous Fell algebras](hyp:hhom),
[its global Fell rank is attained at a point and equals ω · β + 1 for some countable
ordinal β](goal). -/
lemma compact_spectrum_fell_of_typeI (hSep : Separability A)
    (hRep : RepresentationsNondegenerate A) (hc : CompactSpectrumNonzero A)
    (hA : IsTypeI A) (hlim : IsLiminary A)
    (htrace : ArchboldSomersetTraceEstimate.{0, 1})
    (hhom : FellHomogeneousLocalTriviality.{0}) :
    ∃ t : Spectrum A, ∃ β < omegaOne,
      fellRank hA = pointFellRank hA t ∧
      fellRank hA = ((omegaMul β + 1 : Ordinal) : WithTop Ordinal) := by
  have : CompactSpace (Spectrum A) := compactSpectrum_of_compactPrimitiveSpectrum hc.2
  have : Nonempty (Spectrum A) := nonempty_spectrum_of_nontrivial hc.1
  have hcount := (localSections_iff_fellRank_countable hSep hRep hA htrace).mp
    (fun t ↦ localSections_of_limininary hA hlim t)
  have hfinite (t : Spectrum A) : pointFellRank hA t ≠ ⊤ :=
    ne_top_of_lt ((le_iSup (pointFellRank hA) t).trans_lt hcount)
  obtain ⟨t, ht⟩ := compact_fellRank_attained hA hfinite
  obtain ⟨η, hη⟩ := WithTop.ne_top_iff_exists.mp (hfinite t)
  obtain ⟨β, hβ, hform⟩ := (fell_point_form hSep hRep hA htrace hhom).1 t η hη.symm
  exact ⟨t, β, hβ, ht, ht.trans (hη.symm.trans (congrArg
    (fun ξ : Ordinal.{1} ↦ (ξ : WithTop Ordinal)) hform))⟩

/-- Suppose the algebra is [separable](hyp:hSep), [has nontrivial nondegenerate irreducible
representations](hyp:hRep), is [nonzero](hyp:hne), and [has an identity](hyp:hunit), and assume
[the Archbold–Somerset trace estimate](hyp:h_trace_of_gate) and
[local triviality of homogeneous Fell algebras](hyp:h_homogeneous_of_gate). Then
[if it is preliminary, its Pedersen length is α + 1 and its Pedersen rank is ω · α + d
for a countable α and an integer d at least one, with compact dimension derivative at α
having greatest dimension d; if it is liminary, it is type I and its Fell rank is attained
at a point and equals ω · β + 1 for a countable β](goal). -/
lemma compact_spectrum_unital (hSep : Separability A) (hRep : RepresentationsNondegenerate A)
    (hne : Nontrivial A) (hunit : HasUnit A)
    (h_trace_of_gate : ArchboldSomersetTraceEstimate.{0, 1})
    (h_homogeneous_of_gate : FellHomogeneousLocalTriviality.{0}) :
    (CompactSpectrumPreliminary A →
      ∃ α < omegaOne, ∃ d : ℕ, 1 ≤ d ∧ pedersenLength A = α + 1 ∧
        pedersenRank A = omegaMul α + d ∧
        IsCompact (weightDerivative (dimensionWeight A) α) ∧
        IsGreatest (dimensionWeight A '' weightDerivative (dimensionWeight A) α) (d : ℕ∞)) ∧
    (CompactSpectrumLiminary A → ∃ hA : IsTypeI A, ∃ t : Spectrum A, ∃ β < omegaOne,
      fellRank hA = pointFellRank hA t ∧
      fellRank hA = ((omegaMul β + 1 : Ordinal) : WithTop Ordinal)) := by
  have hc : CompactSpectrumNonzero A :=
    ⟨hne, compactPrimitiveSpectrum_of_hasUnit hunit⟩
  refine ⟨?_, ?_⟩
  · intro hA
    exact compact_spectrum_preliminary hSep hc hA h_trace_of_gate
  · intro hlim
    suffices hA : IsTypeI A by
      exact ⟨hA, compact_spectrum_fell_of_typeI hSep hRep hc hA hlim
        h_trace_of_gate h_homogeneous_of_gate⟩
    exact isTypeI_of_isLiminary hlim

-- @node: prop:compact-spectrum
/-- For [a separable algebra](hyp:hSep) [whose irreducible representations are nontrivial
and nondegenerate](hyp:hRep), assume [the Archbold–Somerset trace estimate](hyp:h_trace_of_gate)
and [local triviality of homogeneous Fell algebras](hyp:h_homogeneous_of_gate). Then
[both for a nonzero algebra with compact primitive spectrum and for a nonzero algebra
with an identity, the following hold: in the preliminary case the Pedersen length is α + 1
and rank is ω · α + d for a countable α and an integer d at least one, with compact dimension
derivative at α having greatest dimension d; in the liminary case the algebra is type I
and its Fell rank is attained at a point and equals ω · β + 1 for a countable β](goal). -/
lemma compact_spectrum (hSep : Separability A) (hRep : RepresentationsNondegenerate A)
    (h_trace_of_gate : ArchboldSomersetTraceEstimate.{0, 1})
    (h_homogeneous_of_gate : FellHomogeneousLocalTriviality.{0}) :
    (CompactSpectrumNonzero A →
      (CompactSpectrumPreliminary A →
      ∃ α < omegaOne, ∃ d : ℕ, 1 ≤ d ∧ pedersenLength A = α + 1 ∧
        pedersenRank A = omegaMul α + d ∧
        IsCompact (weightDerivative (dimensionWeight A) α) ∧
        IsGreatest (dimensionWeight A '' weightDerivative (dimensionWeight A) α) (d : ℕ∞)) ∧
      (CompactSpectrumLiminary A → ∃ hA : IsTypeI A, ∃ t : Spectrum A, ∃ β < omegaOne,
        fellRank hA = pointFellRank hA t ∧
        fellRank hA = ((omegaMul β + 1 : Ordinal) : WithTop Ordinal))) ∧
    (∀ (_hne : Nontrivial A) (_hunit : HasUnit A),
      (CompactSpectrumPreliminary A →
        ∃ α < omegaOne, ∃ d : ℕ, 1 ≤ d ∧ pedersenLength A = α + 1 ∧
          pedersenRank A = omegaMul α + d ∧
          IsCompact (weightDerivative (dimensionWeight A) α) ∧
          IsGreatest (dimensionWeight A '' weightDerivative (dimensionWeight A) α) (d : ℕ∞)) ∧
      (CompactSpectrumLiminary A → ∃ hA : IsTypeI A, ∃ t : Spectrum A, ∃ β < omegaOne,
        fellRank hA = pointFellRank hA t ∧
        fellRank hA = ((omegaMul β + 1 : Ordinal) : WithTop Ordinal))) := by
  refine ⟨?_, ?_⟩
  · intro hc
    refine ⟨?_, ?_⟩
    · intro hA
      exact compact_spectrum_preliminary hSep hc hA h_trace_of_gate
    · intro hlim
      suffices hA : IsTypeI A by
        exact ⟨hA, compact_spectrum_fell_of_typeI hSep hRep hc hA hlim
          h_trace_of_gate h_homogeneous_of_gate⟩
      exact isTypeI_of_isLiminary hlim
  · intro _hne _hunit
    exact compact_spectrum_unital hSep hRep _hne _hunit
      h_trace_of_gate h_homogeneous_of_gate

/-- In [the ambient algebra](hyp:A), the [closed ideal generated](goal) by
[a set of elements](hyp:S) is the intersection of all closed two-sided ideals containing
those elements. -/
noncomputable def generatedClosedIdeal (S : Set A) : TwoSidedIdeal A :=
  sInf {I | IsClosed (I : Set A) ∧ S ⊆ I}

/-- [The ideal generated by any set of algebra elements is closed in the norm topology](goal). -/
lemma generatedClosedIdeal_isClosed (S : Set A) :
    IsClosed (generatedClosedIdeal S : Set A) := by
  classical
  have hset : (generatedClosedIdeal S : Set A) =
      ⋂ I : {I : TwoSidedIdeal A // IsClosed (I : Set A) ∧ S ⊆ I}, (I.1 : Set A) := by
    ext x
    simp [generatedClosedIdeal, TwoSidedIdeal.mem_sInf]
  rw [hset]
  exact isClosed_iInter (fun I => I.2.1)

-- @node: idealOpenSet_subset_fellLevelSet_of_rank_le
/-- Suppose [the ambient algebra is type I](hyp:hA), [the closed ideal is type I](hyp:hK),
[γ is countable](hyp:hγ), and [the ideal's Fell rank is at most γ](hyp:hr). Then
[every point of the open spectrum associated with the ideal has ambient point Fell rank
at most γ](goal). -/
lemma idealOpenSet_subset_fellLevelSet_of_rank_le (hA : IsTypeI A)
    (K : ClosedIdeal A) (hK : IsTypeI (closedIdealAlgebra K)) (γ : Ordinal.{1}) (hγ : γ < omegaOne)
    (hr : fellRank hK ≤ (γ : WithTop Ordinal)) :
    idealOpenSet K.1 ⊆ fellLevelSet hA γ hγ := by
  intro t ht
  let q := (idealDualHomeomorph K.1 K.2).symm ⟨t, ht⟩
  have hq : (idealDualHomeomorph K.1 K.2 q).1 = t := by
    simp [q]
  change pointFellRank hA t ≤ (γ : WithTop Ordinal)
  rw [← hq]
  exact (pointFellRank_ambient_le_ideal K.1 K.2 hA hK q).trans
    ((le_iSup (fun s ↦ pointFellRank hK s) q).trans hr)

-- @node: fellLevelIdeal_rank_le
/-- If the algebra is [separable](hyp:hSep) and [type I](hyp:hA), and
[γ is countable](hyp:hγ), then [the closed ideal associated with the point Fell rank
sublevel at γ is type I and has global Fell rank at most γ](goal). -/
lemma fellLevelIdeal_rank_le (hSep : Separability A) (hA : IsTypeI A)
    (γ : Ordinal.{1}) (hγ : γ < omegaOne) :
    ∃ hJ : IsTypeI (closedIdealAlgebra
        ⟨fellLevelIdeal hA γ hγ, idealOfSet_isClosed (fellLevelSet hA γ hγ)⟩),
      fellRank hJ ≤ (γ : WithTop Ordinal) := by
  let I := fellLevelIdeal hA γ hγ
  let hI := idealOfSet_isClosed (fellLevelSet hA γ hγ)
  let hJ := isTypeI_idealSubalgebra I hI hA
  refine ⟨hJ, iSup_le fun t ↦ ?_⟩
  have ht := (idealDualHomeomorph I hI t).2
  change (idealDualHomeomorph I hI t).1 ∈ idealOpenSet I at ht
  have hopen : idealOpenSet I = fellLevelSet hA γ hγ :=
    idealOpenSet_idealOfSet_eq (fellLevelSet_isOpen hA γ hγ)
  rw [hopen] at ht
  exact (pointFellRank_ideal_le_ambient hSep I hI hA hJ t).trans ht

-- @node: fellLevelIdeal_largest
/-- For [a type I algebra](hyp:hA) and [a countable ordinal γ](hyp:hγ), if
[a closed ideal is type I with Fell rank at most γ](hyp:hK), then
[it is contained in the Fell sublevel ideal at γ](goal). -/
lemma fellLevelIdeal_largest (hA : IsTypeI A) (γ : Ordinal.{1}) (hγ : γ < omegaOne)
    (K : ClosedIdeal A)
    (hK : ∃ hK : IsTypeI (closedIdealAlgebra K), fellRank hK ≤ (γ : WithTop Ordinal)) :
    K.1 ≤ fellLevelIdeal hA γ hγ := by
  obtain ⟨hK, hr⟩ := hK
  apply closedIdeal_le_of_idealOpenSet_subset K
    ⟨fellLevelIdeal hA γ hγ, idealOfSet_isClosed (fellLevelSet hA γ hγ)⟩
  change idealOpenSet K.1 ⊆ idealOpenSet (idealOfSet (fellLevelSet hA γ hγ))
  rw [idealOpenSet_idealOfSet_eq (fellLevelSet_isOpen hA γ hγ)]
  exact idealOpenSet_subset_fellLevelSet_of_rank_le hA K hK γ hγ hr

-- @node: sectionRank_support_eq_elementWeightRank
/-- [The section rank of an element on the set where its weight is nonzero equals the
rank of its element weight on the whole spectrum](goal). -/
lemma sectionRank_support_eq_elementWeightRank (b : A) :
    sectionRank (Function.support (elementWeight b)) b = elementWeightRank b := by
  unfold sectionRank
  rw [spaceRank_eq_iSup_of_positive _ (fun s ↦ pos_iff_ne_zero.mpr s.2)]
  rfl

-- @node: elementWeight_support_subset_fellLevelSet
/-- Suppose the algebra is [separable](hyp:hSep) and [type I](hyp:hA), [γ is countable](hyp:hγ),
and the element is [positive](hyp:hb), [has finite weight at every point](hyp:hf), and
[has element weight rank at most γ](hyp:hr). Under [the Archbold–Somerset trace
estimate](hyp:htrace), [every point where the element weight is nonzero has point Fell
rank at most γ](goal). -/
lemma elementWeight_support_subset_fellLevelSet (hSep : Separability A) (hA : IsTypeI A)
    (γ : Ordinal.{1}) (hγ : γ < omegaOne) {b : A} (hb : Positive b)
    (hf : FiniteWeight (elementWeight b))
    (hr : elementWeightRank b ≤ γ) (htrace : ArchboldSomersetTraceEstimate.{0, 1}) :
    Function.support (elementWeight b) ⊆ fellLevelSet hA γ hγ := by
  intro t ht
  have hs := localSection_support_of_finiteWeight hb
    (elementWeight_isWeight_of_separable hSep hb htrace) hf ⟨t, ht⟩
  apply (pointFellRank_le_sectionRank hA hs).trans
  apply WithTop.coe_le_coe.mpr
  rwa [sectionRank_support_eq_elementWeightRank]

-- @node: localSection_exists_global_rank_realization
/-- Suppose the algebra is [separable](hyp:hSep), [has nontrivial nondegenerate irreducible
representations](hyp:hRep), and is [type I](hyp:hA), and [the element defines a local section
at the specified point on U](hyp:hs). Under [the Archbold–Somerset trace estimate](hyp:htrace),
[there is a positive element with finite weight everywhere whose nonzero weight set is
exactly U and whose element weight rank equals the given section rank](goal). -/
lemma localSection_exists_global_rank_realization (hSep : Separability A)
    (hRep : RepresentationsNondegenerate A) (hA : IsTypeI A)
    {t : Spectrum A} {U : Set (Spectrum A)} {a : A} (hs : LocalSection A t U a)
    (htrace : ArchboldSomersetTraceEstimate.{0, 1}) :
    ∃ b : A, Positive b ∧ FiniteWeight (elementWeight b) ∧
      Function.support (elementWeight b) = U ∧ elementWeightRank b = sectionRank U a := by
  obtain ⟨_, _, _, _, hweight⟩ := hereditary_section hSep hRep hA hs htrace
  have : TopologicalSpace.SeparableSpace A := hSep
  have : SecondCountableTopology A := inferInstance
  have hSepB : Separability (sectionHereditaryAlgebra U a) :=
    (inferInstance : TopologicalSpace.SeparableSpace (sectionHereditaryAlgebra U a))
  obtain ⟨b, hb⟩ := blackadar_separable_strictly_positive_exists hSepB
  have hwb := hweight b hb
  have hsupp : Function.support (elementWeight (b : A)) = U := by
    ext s
    constructor
    · intro hmem
      by_contra hn
      exact hmem (hwb.2 s hn)
    · intro hmem
      rw [Function.mem_support, hwb.1 s hmem]
      exact ne_of_gt (hs.finiteSupport s hmem).1
  let v : U → ℕ∞ := fun s ↦ elementWeight a s.1
  have hv : Function.support v = Set.univ := by
    ext s
    exact iff_of_true (ne_of_gt (hs.finiteSupport s.1 s.2).1) (Set.mem_univ s)
  let e : Function.support v ≃ₜ Function.support (elementWeight (b : A)) :=
    ((Homeomorph.setCongr hv).trans (Homeomorph.Set.univ U)).trans
      (Homeomorph.setCongr hsupp).symm
  refine ⟨b, positive_map_nonUnitalStarAlgHom
    (NonUnitalStarSubalgebraClass.subtype (sectionHereditaryAlgebra U a)) hb.1,
    fun s ↦ (sectionHereditaryAlgebra_elementWeight_lt_top hs b s).ne, hsupp, ?_⟩
  change spaceRank (elementWeight (b : A)) = spaceRank v
  exact (spaceRank_eq_of_support_homeomorph (elementWeight (b : A)) v e
    (fun s ↦ (hwb.1 s.1.1 s.1.2).symm)).symm

-- @node: generatedClosedIdeal_le
/-- If [a set of elements is contained in a closed ideal](hyp:hS), then
[the closed ideal it generates is contained in that ideal](goal). -/
lemma generatedClosedIdeal_le (S : Set A) (J : ClosedIdeal A) (hS : S ⊆ J.1) :
    generatedClosedIdeal S ≤ J.1 := by
  exact sInf_le ⟨J.2, hS⟩

-- @node: subset_generatedClosedIdeal
/-- [Every element of a set belongs to the closed ideal generated by that set](goal). -/
lemma subset_generatedClosedIdeal (S : Set A) : S ⊆ generatedClosedIdeal S := by
  intro b hb
  change b ∈ sInf {I : TwoSidedIdeal A | IsClosed (I : Set A) ∧ S ⊆ I}
  rw [TwoSidedIdeal.mem_sInf]
  intro I hI
  exact hI.2 hb

-- @node: fellLevelIdeal_eq_generatedClosedIdeal
/-- Suppose the algebra is [separable](hyp:hSep), [has nontrivial nondegenerate irreducible
representations](hyp:hRep), and is [type I](hyp:hA), and [γ is countable](hyp:hγ).
Under [the Archbold–Somerset trace estimate](hyp:htrace), [the Fell sublevel ideal at γ
equals the closed ideal generated by positive elements with finite weight everywhere
and element weight rank at most γ](goal). -/
lemma fellLevelIdeal_eq_generatedClosedIdeal (hSep : Separability A)
    (hRep : RepresentationsNondegenerate A) (hA : IsTypeI A) (γ : Ordinal.{1})
    (hγ : γ < omegaOne)
    (htrace : ArchboldSomersetTraceEstimate.{0, 1}) :
    fellLevelIdeal hA γ hγ = generatedClosedIdeal {b : A |
      Positive b ∧ FiniteWeight (elementWeight b) ∧ elementWeightRank b ≤ γ} := by
  let S : Set A := {b | Positive b ∧ FiniteWeight (elementWeight b) ∧
    elementWeightRank b ≤ γ}
  let J : ClosedIdeal A := ⟨generatedClosedIdeal S, generatedClosedIdeal_isClosed S⟩
  have hJS : S ⊆ J.1 := subset_generatedClosedIdeal S
  apply le_antisymm
  · apply closedIdeal_le_of_idealOpenSet_subset
      ⟨fellLevelIdeal hA γ hγ, idealOfSet_isClosed (fellLevelSet hA γ hγ)⟩ J
    change idealOpenSet (idealOfSet (fellLevelSet hA γ hγ)) ⊆ idealOpenSet J.1
    rw [idealOpenSet_idealOfSet_eq (fellLevelSet_isOpen hA γ hγ)]
    intro t ht
    obtain ⟨U, a, hs, hr⟩ := (pointFellRank_le_iff_section hA t γ).mp ht
    obtain ⟨b, hb, hf, hsupp, hbrank⟩ :=
      localSection_exists_global_rank_realization hSep hRep hA hs htrace
    have hbJ : b ∈ J.1 := hJS ⟨hb, hf, hbrank.le.trans hr⟩
    have hbt : t ∈ Function.support (elementWeight b) := hsupp.symm ▸ hs.neighborhood.2
    change ¬ (J.1 : Set A) ⊆ algebraKernel t
    intro hkill
    exact hbt ((elementWeight_eq_zero_iff_mem_algebraKernel b t).mpr (hkill hbJ))
  · apply generatedClosedIdeal_le S
      ⟨fellLevelIdeal hA γ hγ, idealOfSet_isClosed (fellLevelSet hA γ hγ)⟩
    rintro b ⟨hb, hf, hr⟩
    change b ∈ idealOfSet (fellLevelSet hA γ hγ)
    simp only [idealOfSet, TwoSidedIdeal.mem_iInf]
    intro t
    have hz : elementWeight b t.1 = 0 := by
      by_contra hn
      exact t.2 (elementWeight_support_subset_fellLevelSet hSep hA γ hγ hb hf hr htrace hn)
    have hmem := (elementWeight_eq_zero_iff_mem_algebraKernel b t.1).mp hz
    change b ∈ (spectrumKernelIdeal t.1 : Set A)
    rwa [show (spectrumKernelIdeal t.1 : Set A) = algebraKernel t.1 from
      Classical.choose_spec (algebraKernel_isTwoSidedIdeal t.1)]

-- @node: fellLevelSum_open_subset_iUnion
/-- For [a type I algebra](hyp:hA), [every point of the open spectrum associated with the
closed ideal generated by all countable Fell sublevel ideals belongs to some countable
point Fell rank sublevel](goal). -/
lemma fellLevelSum_open_subset_iUnion (hA : IsTypeI A) :
    idealOpenSet (generatedClosedIdeal
      (⋃ (δ : Ordinal.{1}) (hδ : δ < omegaOne), (fellLevelIdeal hA δ hδ : Set A))) ⊆
      ⋃ (δ : Ordinal.{1}) (hδ : δ < omegaOne), fellLevelSet hA δ hδ := by
  classical
  intro t ht
  by_contra hn
  have hker : IsClosed (spectrumKernelIdeal t : Set A) := by
    rw [show (spectrumKernelIdeal t : Set A) = algebraKernel t from
      Classical.choose_spec (algebraKernel_isTwoSidedIdeal t)]
    exact algebraKernel_isClosed t
  have hsub : (⋃ (δ : Ordinal.{1}) (hδ : δ < omegaOne),
      (fellLevelIdeal hA δ hδ : Set A)) ⊆ spectrumKernelIdeal t := by
    intro b hb
    obtain ⟨δ, hδ, hb⟩ := Set.mem_iUnion₂.mp hb
    have htδ : t ∉ fellLevelSet hA δ hδ := fun hmem ↦
      hn (Set.mem_iUnion₂.mpr ⟨δ, hδ, hmem⟩)
    have hmem := idealOfSet_le_algebraKernel_of_not_mem (fellLevelSet hA δ hδ) htδ hb
    change b ∈ (spectrumKernelIdeal t : Set A)
    rwa [show (spectrumKernelIdeal t : Set A) = algebraKernel t from
      Classical.choose_spec (algebraKernel_isTwoSidedIdeal t)]
  have hle := generatedClosedIdeal_le _ ⟨spectrumKernelIdeal t, hker⟩ hsub
  apply ht
  intro b hb
  have hmem : b ∈ (spectrumKernelIdeal t : Set A) := hle hb
  rwa [show (spectrumKernelIdeal t : Set A) = algebraKernel t from
    Classical.choose_spec (algebraKernel_isTwoSidedIdeal t)] at hmem

-- @node: prop:fell-ideals
/-- Suppose the algebra is [separable](hyp:hSep), [has nontrivial nondegenerate irreducible
representations](hyp:hRep), and is [type I](hyp:hA), [γ is a countable ordinal](hyp:hγ), and
[the Archbold–Somerset trace estimate holds](hyp:h_trace_of_gate). Then [the point Fell rank
sublevel at γ is open and corresponds to the largest closed type I ideal of Fell rank
at most γ, generated by positive elements with finite weight everywhere and element
weight rank at most γ; moreover, the closed ideal generated by all countable Fell sublevel
ideals is liminary and contains every closed liminary ideal](goal). -/
lemma fell_ideals (hSep : Separability A) (hRep : RepresentationsNondegenerate A)
    (hA : FellIdealsTypeI A) (γ : Ordinal.{1}) (hγ : FellIdealsOrdinal γ)
    (h_trace_of_gate : ArchboldSomersetTraceEstimate.{0, 1}) :
    IsOpen (fellLevelSet hA γ hγ) ∧
    (∃ J : ClosedIdeal A, J.1 = fellLevelIdeal hA γ hγ ∧
      idealOpenSet J.1 = fellLevelSet hA γ hγ ∧
      (∃ hJ : IsTypeI (closedIdealAlgebra J), fellRank hJ ≤ (γ : WithTop Ordinal)) ∧
      (∀ K : ClosedIdeal A,
        (∃ hK : IsTypeI (closedIdealAlgebra K), fellRank hK ≤ (γ : WithTop Ordinal)) →
          K.1 ≤ J.1) ∧
      J.1 = generatedClosedIdeal {b : A | Positive b ∧ FiniteWeight (elementWeight b) ∧
        elementWeightRank b ≤ γ}) ∧
    (∃ L : ClosedIdeal A,
      L.1 = generatedClosedIdeal
        (⋃ (δ : Ordinal.{1}) (hδ : δ < omegaOne), (fellLevelIdeal hA δ hδ : Set A)) ∧
      IsLiminary (closedIdealAlgebra L) ∧
      ∀ K : ClosedIdeal A, IsLiminary (closedIdealAlgebra K) → K.1 ≤ L.1) := by
  refine ⟨fellLevelSet_isOpen hA γ hγ, ?_, ?_⟩
  · refine ⟨⟨fellLevelIdeal hA γ hγ, idealOfSet_isClosed (fellLevelSet hA γ hγ)⟩,
      rfl, idealOpenSet_idealOfSet_eq (fellLevelSet_isOpen hA γ hγ),
      fellLevelIdeal_rank_le hSep hA γ hγ, fellLevelIdeal_largest hA γ hγ, ?_⟩
    exact fellLevelIdeal_eq_generatedClosedIdeal hSep hRep hA γ hγ h_trace_of_gate
  · let S : Set A := ⋃ (δ : Ordinal.{1}) (hδ : δ < omegaOne), (fellLevelIdeal hA δ hδ : Set A)
    let L : ClosedIdeal A := ⟨generatedClosedIdeal S, generatedClosedIdeal_isClosed S⟩
    have hL : IsTypeI (closedIdealAlgebra L) := isTypeI_idealSubalgebra L.1 L.2 hA
    have : TopologicalSpace.SeparableSpace A := hSep
    have : SecondCountableTopology A := inferInstance
    have hSepL : Separability (closedIdealAlgebra L) :=
      (inferInstance : TopologicalSpace.SeparableSpace (closedIdealAlgebra L))
    have hRepL : RepresentationsNondegenerate (closedIdealAlgebra L) :=
      fun π ↦ ⟨π.nontrivial, π.nondegenerate⟩
    refine ⟨L, rfl, ?_, ?_⟩
    · apply localSections_isLiminary hSepL hRepL hL _ h_trace_of_gate
      intro t
      have ht : (idealDualHomeomorph L.1 L.2 t).1 ∈
          ⋃ (δ : Ordinal.{1}) (hδ : δ < omegaOne), fellLevelSet hA δ hδ :=
        fellLevelSum_open_subset_iUnion hA (idealDualHomeomorph L.1 L.2 t).2
      obtain ⟨δ, _, htδ⟩ := Set.mem_iUnion₂.mp ht
      obtain ⟨U, a, hs, _⟩ := (pointFellRank_le_iff_section hA _ δ).mp htδ
      obtain ⟨V, b, hb, _⟩ := ambientLocalSection_ideal hSep L.1 L.2 hs
      exact ⟨V, b, hb⟩
    · intro K hKlim
      have hK : IsTypeI (closedIdealAlgebra K) := isTypeI_idealSubalgebra K.1 K.2 hA
      have hSepK : Separability (closedIdealAlgebra K) :=
        (inferInstance : TopologicalSpace.SeparableSpace (closedIdealAlgebra K))
      have hRepK : RepresentationsNondegenerate (closedIdealAlgebra K) :=
        fun π ↦ ⟨π.nontrivial, π.nondegenerate⟩
      have hc : fellRank hK < (omegaOne : WithTop Ordinal.{1}) :=
        (localSections_iff_fellRank_countable hSepK hRepK hK h_trace_of_gate).mp
          (fun t ↦ localSections_of_limininary hK hKlim t)
      obtain ⟨δ, hδ⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hc)
      have hδcount : δ < omegaOne := by
        apply WithTop.coe_lt_coe.mp
        rwa [hδ]
      have hKδ : K.1 ≤ fellLevelIdeal hA δ hδcount :=
        fellLevelIdeal_largest hA δ hδcount K ⟨hK, hδ.ge⟩
      intro b hb
      apply subset_generatedClosedIdeal S
      exact Set.mem_iUnion₂.mpr ⟨δ, hδcount, hKδ hb⟩

end Papers.LiminaryCharacterization20261113

