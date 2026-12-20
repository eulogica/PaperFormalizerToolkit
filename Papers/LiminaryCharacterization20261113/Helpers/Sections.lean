module

public import Papers.LiminaryCharacterization20261113.Helpers.CitedSources
public import Papers.LiminaryCharacterization20261113.Helpers.BlackadarStrictPositive
public import Papers.LiminaryCharacterization20261113.Helpers.SupportTraceUpper
public import Papers.LiminaryCharacterization20261113.Helpers.StrictPositiveWeights
public import Papers.LiminaryCharacterization20261113.Helpers.HereditarySupport
public import Papers.LiminaryCharacterization20261113.Helpers.HereditaryTopology
public import Papers.LiminaryCharacterization20261113.Helpers.HereditaryCorrespondence
public import Papers.LiminaryCharacterization20261113.Helpers.IdealOpenSets
public import Papers.LiminaryCharacterization20261113.Helpers.SpectrumCountability
public import Papers.LiminaryCharacterization20261113.Helpers.SpectrumLocalCompact
public import Papers.LiminaryCharacterization20261113.Helpers.Filtrations
public import Papers.LiminaryCharacterization20261113.Helpers.WeightedLocality
public import Papers.LiminaryCharacterization20261113.Helpers.PedersenPointLocality
public import Papers.LiminaryCharacterization20261113.Helpers.SupportInvariants
public import Papers.LiminaryCharacterization20261113.Helpers.ClosedSpectrumBaire
public import Papers.LiminaryCharacterization20261113.Helpers.PedersenLengthOne
public import Papers.LiminaryCharacterization20261113.Helpers.SuccessiveQuotientStrata
public import Papers.LiminaryCharacterization20261113.Helpers.BlackadarHereditaryInduction
public import Papers.LiminaryCharacterization20261113.Helpers.HereditaryGlobalCorrespondence

/-! # Element weights, hereditary sections, Pedersen locality, and the canonical filtration -/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Helpers
open scoped NNReal

-- @env: S2
variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- If [A is separable](hyp:hSep), [a is positive](hyp:ha), and
[the Archbold–Somerset estimate bounds sums of traces at limits by the lower limiting
trace along a convergent net](hyp:htrace), then [the element weight of a is a weight:
its spectrum is second countable and its sum over sequence limits is bounded by the
lower limit of its values along the sequence](goal). -/
-- @node: elementWeight_isWeight_of_separable
lemma elementWeight_isWeight_of_separable (hSep : Separability A) {a : A} (ha : Positive a)
    (htrace : ArchboldSomersetTraceEstimate.{u, u + 1}) : IsWeight (elementWeight a) := by
  have : SecondCountableTopology (Spectrum A) := spectrum_secondCountable_of_separable hSep
  exact elementWeight_isWeight_of_positive ha htrace

-- @node: prop:representation-weights
/-- Suppose [A is separable](hyp:hSep), [its irreducible representations have nonzero
carriers and densely span their carriers through the algebra action](hyp:hRep),
[A is type I and a is positive](hyp:ha), and [the Archbold–Somerset bound on sums of
limiting traces holds](hyp:h_trace_of_gate). Then [the element weight of a is a weight,
every strictly positive element has element weight equal to the dimension weight of A,
and that dimension weight is also a weight](goal). -/
lemma elementWeight_isWeight (hSep : Separability A) (hRep : RepresentationsNondegenerate A)
    (a : A) (ha : RepresentationWeightsDomain a)
    (h_trace_of_gate : ArchboldSomersetTraceEstimate.{u, u + 1}) :
    IsWeight (elementWeight a) ∧
      (∀ h : A, RepresentationWeightsStrictPositive h →
        elementWeight h = dimensionWeight A) ∧ IsWeight (dimensionWeight A) := by
  refine ⟨elementWeight_isWeight_of_separable hSep ha.2 h_trace_of_gate,
    fun _ hh ↦ elementWeight_eq_dimensionWeight_of_strictlyPositive hh, ?_⟩
  -- The remaining obligation is existence of a strictly positive element.
  suffices hremaining : ∃ h : A, RepresentationWeightsStrictPositive h by
    obtain ⟨h, hh⟩ := hremaining
    rw [← elementWeight_eq_dimensionWeight_of_strictlyPositive hh]
    exact elementWeight_isWeight_of_separable hSep hh.1 h_trace_of_gate
  exact blackadar_separable_strictly_positive_exists hSep

/-- If [A is separable](hyp:hSep) and [the Archbold–Somerset bound on sums of limiting
traces holds](hyp:htrace), then [the dimension weight of A is a weight: its spectrum is
second countable and its sum over sequence limits is bounded by the lower limit of its
values along the sequence](goal). -/
-- @node: dimensionWeight_isWeight_of_separable
lemma dimensionWeight_isWeight_of_separable (hSep : Separability A)
    (htrace : ArchboldSomersetTraceEstimate.{u, u + 1}) :
    IsWeight (dimensionWeight A) := by
  obtain ⟨h, hh⟩ := blackadar_separable_strictly_positive_exists hSep
  rw [← elementWeight_eq_dimensionWeight_of_strictlyPositive hh]
  exact elementWeight_isWeight_of_separable hSep hh.1 htrace

-- @node: lem:hereditary-section
/-- Suppose [A is separable](hyp:hSep), [its irreducible representations have nonzero
carriers and densely span their carriers through the algebra action](hyp:hRep),
[A is type I](hyp:hA), [U is an open neighborhood of t and a is positive with positive
finite element weight throughout U](hyp:hs), and [the Archbold–Somerset bound on sums of
limiting traces holds](hyp:h_trace_of_gate). Then [the section hereditary algebra is
type I with finite-dimensional irreducible representations, and its spectrum is
homeomorphic to U in a way that preserves representation kernels and identifies its
dimension weight with the element weight of a; every strictly positive section element
has the same element weight as a on U and weight zero outside U](goal). -/
lemma hereditary_section (hSep : Separability A) (hRep : RepresentationsNondegenerate A)
    (hA : IsTypeI A) {t : Spectrum A} {U : Set (Spectrum A)} {a : A}
    (hs : LocalSection A t U a)
    (h_trace_of_gate : ArchboldSomersetTraceEstimate.{u, u + 1}) :
    IsPreliminary (sectionHereditaryAlgebra U a) ∧
      ∃ e : Spectrum (sectionHereditaryAlgebra U a) ≃ₜ U,
        (∀ (s : U) (b : sectionHereditaryAlgebra U a),
          b ∈ algebraKernel (e.symm s) ↔ (b : A) ∈ algebraKernel s.1) ∧
        (∀ s, dimensionWeight (sectionHereditaryAlgebra U a) s = elementWeight a (e s).1) ∧
        -- @realizes w_B(dimension of the constructed hereditary algebra transported to U)
        ∀ b : sectionHereditaryAlgebra U a, HereditarySectionStrictPositive U a b →
          (∀ s ∈ U, elementWeight (b : A) s = elementWeight a s) ∧
          (∀ s ∉ U, elementWeight (b : A) s = 0) := by
  have hw : IsWeight (elementWeight a) :=
    elementWeight_isWeight_of_separable hSep hs.positive h_trace_of_gate
  exact sectionHereditary_fullCorrespondence hs hw

-- @node: prop:element-hereditary
/-- Suppose [A is separable](hyp:hSep), [its irreducible representations have nonzero
carriers and densely span their carriers through the algebra action](hyp:hRep),
[A is type I and a is positive with finite element weight everywhere](hyp:ha), and
[the Archbold–Somerset bound on sums of limiting traces holds](hyp:h_trace_of_gate).
Then [the rank and length of the element weight of a equal the Pedersen rank and length
of its hereditary algebra; moreover, every strictly positive element of A, when A is
type I with finite-dimensional irreducible representations, has element-weight rank and
length equal to the Pedersen rank and length of A](goal). -/
lemma elementWeight_rank_eq_hereditary
    (hSep : Separability A) (hRep : RepresentationsNondegenerate A)
    (a : A) (ha : ElementHereditaryDomain a)
    (h_trace_of_gate : ArchboldSomersetTraceEstimate.{u, u + 1}) :
    (elementWeightRank a = pedersenRank (hereditaryAlgebra a) ∧
      elementWeightLength a = pedersenLength (hereditaryAlgebra a)) ∧
      ∀ h : A, ElementHereditaryStrictPositive h →
        elementWeightRank h = pedersenRank A ∧ elementWeightLength h = pedersenLength A :=
  by
    refine ⟨?_, fun h hh ↦ elementWeight_invariants_of_strictlyPositive hh.2⟩
    -- The hereditary representation correspondence preserves the support weight.
    -- Transport rank and length together along that same correspondence.
    suffices hcorrespondence :
        ∃ e : Function.support (dimensionWeight (hereditaryAlgebra a)) ≃ₜ
            Function.support (elementWeight a),
          ∀ t, dimensionWeight (hereditaryAlgebra a) t.1 = elementWeight a (e t).1 by
      obtain ⟨e, he⟩ := hcorrespondence
      exact ⟨spaceRank_eq_of_support_homeomorph (elementWeight a)
        (dimensionWeight (hereditaryAlgebra a)) e he |>.symm,
        spaceLength_eq_of_support_homeomorph (elementWeight a)
        (dimensionWeight (hereditaryAlgebra a)) e he |>.symm⟩
    have hw := elementWeight_isWeight_of_separable hSep ha.2.1 h_trace_of_gate
    obtain ⟨e, he⟩ := hereditary_support_homeomorph ha.2.1 hw ha.2.2
    have hsupport : Function.support (dimensionWeight (hereditaryAlgebra a)) = Set.univ := by
      ext q
      exact iff_of_true (ne_of_gt (dimensionWeight_pos q)) (Set.mem_univ q)
    let j := (Homeomorph.setCongr hsupport).trans
      (Homeomorph.Set.univ (Spectrum (hereditaryAlgebra a)))
    exact ⟨j.trans e, fun q ↦ he q.1⟩

-- @node: prop:pedersen-locality
/-- Suppose [A is separable](hyp:hSep), [its irreducible representations have nonzero
carriers and densely span their carriers through the algebra action](hyp:hRep),
[A is type I with finite-dimensional irreducible representations and I is closed](hyp:hI),
[the Archbold–Somerset bound on sums of limiting traces holds](hyp:h_trace_of_gate), and
[primitive spectra of C-star algebras are Baire spaces](hyp:h_baire_of_gate). Then
[the canonical identification of the spectrum of I with its open subset of the spectrum
of A preserves pointwise Pedersen order and rank, and the Pedersen lengths and ranks of
both I and the quotient by I are bounded above by those of A](goal). -/
lemma pedersen_locality (hSep : Separability A) (hRep : RepresentationsNondegenerate A)
    (I : TwoSidedIdeal A) (hI : PedersenLocalityIdeal I)
    (h_trace_of_gate : ArchboldSomersetTraceEstimate.{u, u + 1})
    (h_baire_of_gate : PrimitiveSpectrumBaire.{u}) :
    (∀ t : Spectrum (idealSubalgebra I hI.2),
      pointPedersenOrder t = pointPedersenOrder (idealDualHomeomorph I hI.2 t).1 ∧
      pointPedersenRank t = pointPedersenRank (idealDualHomeomorph I hI.2 t).1) ∧
      pedersenLength (idealSubalgebra I hI.2) ≤ pedersenLength A ∧
      pedersenLength (ClosedIdealQuotient I hI.2) ≤ pedersenLength A ∧
      pedersenRank (idealSubalgebra I hI.2) ≤ pedersenRank A ∧
      pedersenRank (ClosedIdealQuotient I hI.2) ≤ pedersenRank A := by
  refine ⟨pointPedersen_ideal_eq I hI.2, ?_⟩
  -- Dimension preservation reduces all global bounds to derivative exhaustion.
  suffices hex : ∃ α : Ordinal.{u + 1}, weightDerivative (dimensionWeight A) α = ∅ by
    have hideal := pedersen_ideal_global_bounds_of_exhaustion I hI.2 hex
    have hquot := pedersen_quotient_global_bounds_of_exhaustion I hI.2 hex
    exact ⟨hideal.1, hquot.1, hideal.2, hquot.2⟩
  have hw := dimensionWeight_isWeight_of_separable hSep h_trace_of_gate
  have : T1Space (Spectrum A) := spectrum_t1_of_finite_dimensionWeight hw hI.1.2
  -- Compact neighborhoods and finite-weight separation are now available.
  -- The remaining topological input is the Baire property of closed dual subspaces.
  suffices hBaire : FellHereditarilyBaire (Spectrum A) by
    have hX : PreliminarySpace (Spectrum A) (dimensionWeight A) :=
      ⟨hw.toSecondCountableTopology, spectrum_locallyCompact, hBaire,
        (show T0Space (Spectrum A) from inferInstance),
        hw.domain, hw.inequality, hI.1.2, dimensionWeight_pos⟩
    obtain ⟨α, _, hα⟩ := weightDerivative_exhausts_countable (dimensionWeight A) hX
    exact ⟨α, hα⟩
  exact hereditarilyBaire_spectrum h_baire_of_gate

-- @node: prop:homogeneous-filtration
/-- Suppose [A is separable](hyp:hSep), [its irreducible representations have nonzero
carriers and densely span their carriers through the algebra action](hyp:hRep),
[A is type I with finite-dimensional irreducible representations](hyp:hA), and
[the Archbold–Somerset bound on sums of limiting traces holds](hyp:h_trace_of_gate).
Then [the canonical Pedersen ideals form a homogeneous filtration of length equal to
the Pedersen length of A; each successive quotient below that length has a spectrum
homeomorphic to the corresponding dimension-weight stratum, agreeing with the canonical
relative quotient-hull identification and preserving dimension weights, and admits a
homogeneous decomposition; the Pedersen length is one exactly when A is nonzero and its
dimension weight is locally constant](goal). -/
lemma homogeneous_filtration (hSep : Separability A) (hRep : RepresentationsNondegenerate A)
    (hA : HomogeneousFiltrationDomain A)
    (h_trace_of_gate : ArchboldSomersetTraceEstimate.{u, u + 1}) :
    IsHomogeneousFiltration (pedersenLength A) (canonicalPedersenIdeal (A := A)) ∧
      (∀ α, PinSuccessiveQuotients (pedersenLength A) α →
        ∃ e : Spectrum (successiveQuotient (canonicalPedersenIdeal (A := A)) α) ≃ₜ
          weightStratum (dimensionWeight A) α,
          (∀ q : Spectrum (successiveQuotient (canonicalPedersenIdeal (A := A)) α),
            (e q).1 = (relativeQuotientHullHomeomorph
              (canonicalPedersenIdeal (A := A) α)
              (canonicalPedersenIdeal (A := A) (α + 1)) q).1) ∧
          (∀ q : Spectrum (successiveQuotient (canonicalPedersenIdeal (A := A)) α),
            dimensionWeight (successiveQuotient (canonicalPedersenIdeal (A := A)) α) q =
              dimensionWeight A (e q).1) ∧
        HasHomogeneousDecomposition (successiveQuotient (canonicalPedersenIdeal (A := A)) α)) ∧
      (pedersenLength A = 1 ↔ Nontrivial A ∧ IsLocallyConstant (dimensionWeight A)) := by
  have hlength := pedersenLength_eq_one_iff hA
    (dimensionWeight_isWeight_of_separable hSep h_trace_of_gate)
  suffices hchain :
      IsHomogeneousFiltration (pedersenLength A) (canonicalPedersenIdeal (A := A)) ∧
        (∀ α, PinSuccessiveQuotients (pedersenLength A) α →
          ∃ e : Spectrum (successiveQuotient (canonicalPedersenIdeal (A := A)) α) ≃ₜ
            weightStratum (dimensionWeight A) α,
            (∀ q : Spectrum (successiveQuotient (canonicalPedersenIdeal (A := A)) α),
              (e q).1 = (relativeQuotientHullHomeomorph
                (canonicalPedersenIdeal (A := A) α)
                (canonicalPedersenIdeal (A := A) (α + 1)) q).1) ∧
            (∀ q : Spectrum (successiveQuotient (canonicalPedersenIdeal (A := A)) α),
              dimensionWeight (successiveQuotient (canonicalPedersenIdeal (A := A)) α) q =
                dimensionWeight A (e q).1) ∧
          HasHomogeneousDecomposition
            (successiveQuotient (canonicalPedersenIdeal (A := A)) α)) by
    exact ⟨hchain.1, hchain.2, hlength⟩
  classical
  let w := dimensionWeight A
  have hw : IsWeight w := dimensionWeight_isWeight_of_separable hSep h_trace_of_gate
  have hsupp : Function.support w = Set.univ := by
    ext t
    exact iff_of_true (ne_of_gt (dimensionWeight_pos t)) (Set.mem_univ t)
  letI : T1Space (Spectrum A) := spectrum_t1_of_finite_dimensionWeight hw hA.2
  have hX : PreliminarySpace (Spectrum A) w :=
    ⟨hw.toSecondCountableTopology, spectrum_locallyCompact,
      spectrum_fellHereditarilyBaire (A := A),
      (show T0Space (Spectrum A) from inferInstance),
      hw.domain, hw.inequality, hA.2, dimensionWeight_pos⟩
  have hex : ∃ α : Ordinal.{u + 1}, weightDerivative w α = ∅ := by
    obtain ⟨α, _, hα⟩ := weightDerivative_exhausts_countable w hX
    exact ⟨α, hα⟩
  have hsuppOpen : IsOpen (Function.support w) := by
    rw [hsupp]
    exact isOpen_univ
  have hsuppEmpty :
      weightDerivative (fun x : Function.support w ↦ w x.1) (pedersenLength A) = ∅ := by
    unfold pedersenLength spaceLength
    exact csInf_mem (support_derivative_exhausts w hex)
  have hderivEmpty : weightDerivative w (pedersenLength A) = ∅ := by
    have hpre := hsuppEmpty
    rw [weightDerivative_open_preimage w (Function.support w) hsuppOpen] at hpre
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    have ht' : (⟨t, ne_of_gt (dimensionWeight_pos t)⟩ : Function.support w) ∈
        Subtype.val ⁻¹' weightDerivative w (pedersenLength A) := ht
    rw [hpre] at ht'
    exact ht'
  have hzeroOpen :
      idealOpenSet (canonicalPedersenIdeal (A := A) 0).1 = ∅ := by
    change idealOpenSet (idealOfSet (weightDerivative w 0)ᶜ) = ∅
    rw [weightDerivative_zero, Set.compl_univ]
    exact idealOpenSet_idealOfSet_eq isOpen_empty
  have hbotOpen : idealOpenSet (⊥ : TwoSidedIdeal A) = ∅ := by
    ext t
    simp only [idealOpenSet, dualIdealOpen, Set.mem_empty_iff_false]
    rw [TwoSidedIdeal.coe_bot]
    constructor
    · intro h
      apply h
      intro x hx
      have hx0 : x = 0 := Set.mem_singleton_iff.mp hx
      subst x
      refine Quotient.inductionOn t ?_
      intro π
      rw [algebraKernel_mk]
      change π.ρ 0 = 0
      simp
    · exact False.elim
  let botIdeal : ClosedIdeal A := ⟨⊥, by
    rw [TwoSidedIdeal.coe_bot]
    exact isClosed_singleton⟩
  have hzeroIdeal : canonicalPedersenIdeal (A := A) 0 = botIdeal := by
    apply closedIdeal_eq_of_idealOpenSet_eq
    simpa [botIdeal] using hzeroOpen.trans hbotOpen.symm
  have hzero : (canonicalPedersenIdeal (A := A) 0).1 = ⊥ := by
    simpa [botIdeal] using congrArg (fun I : ClosedIdeal A ↦ I.1) hzeroIdeal
  have htopOpen : idealOpenSet (⊤ : TwoSidedIdeal A) = Set.univ := by
    have htopIdeal : idealOfSet (Set.univ : Set (Spectrum A)) = ⊤ := by
      simp [idealOfSet]
    rw [← htopIdeal]
    exact idealOpenSet_idealOfSet_eq isOpen_univ
  have hδOpen :
      idealOpenSet (canonicalPedersenIdeal (A := A) (pedersenLength A)).1 = Set.univ := by
    change idealOpenSet (idealOfSet (weightDerivative w (pedersenLength A))ᶜ) = Set.univ
    rw [hderivEmpty, Set.compl_empty]
    exact idealOpenSet_idealOfSet_eq isOpen_univ
  let topIdeal : ClosedIdeal A := ⟨⊤, by simp⟩
  have htopIdealEq :
      canonicalPedersenIdeal (A := A) (pedersenLength A) = topIdeal := by
    apply closedIdeal_eq_of_idealOpenSet_eq
    simpa [topIdeal] using hδOpen.trans htopOpen.symm
  have htop : (canonicalPedersenIdeal (A := A) (pedersenLength A)).1 = ⊤ := by
    simpa [topIdeal] using congrArg (fun I : ClosedIdeal A ↦ I.1) htopIdealEq
  have hchain :
      IsHomogeneousFiltration (pedersenLength A) (canonicalPedersenIdeal (A := A)) ∧
        (∀ α, PinSuccessiveQuotients (pedersenLength A) α →
          ∃ e : Spectrum (successiveQuotient (canonicalPedersenIdeal (A := A)) α) ≃ₜ
            weightStratum (dimensionWeight A) α,
            (∀ q : Spectrum (successiveQuotient (canonicalPedersenIdeal (A := A)) α),
              (e q).1 = (relativeQuotientHullHomeomorph
                (canonicalPedersenIdeal (A := A) α)
                (canonicalPedersenIdeal (A := A) (α + 1)) q).1) ∧
            (∀ q : Spectrum (successiveQuotient (canonicalPedersenIdeal (A := A)) α),
              dimensionWeight (successiveQuotient (canonicalPedersenIdeal (A := A)) α) q =
                dimensionWeight A (e q).1) ∧
          HasHomogeneousDecomposition
            (successiveQuotient (canonicalPedersenIdeal (A := A)) α)) := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_, hzero, htop, ?_, ?_⟩
      · intro α β hαβ _
        exact canonicalPedersenIdeal_mono (A := A) hαβ
      · intro lam _ hlam
        rw [← Set.iUnion_subtype (fun α : Ordinal.{u + 1} => α < lam)
          (fun β : {α // α < lam} => ((canonicalPedersenIdeal (A := A) β.1).1 : Set A))]
        exact canonicalPedersenIdeal_limit (A := A) lam hlam
      · intro α hα
        exact canonicalPedersenSuccessiveQuotient_homogeneous hA α
    · intro α hα
      refine ⟨canonicalPedersenQuotientStratumHomeomorph (A := A) α, ?_, ?_, ?_⟩
      · intro q
        rfl
      · intro q
        exact dimensionWeight_canonicalPedersenQuotientStratumHomeomorph
          (A := A) α q
      · exact canonicalPedersenSuccessiveQuotient_homogeneous hA α
  exact hchain

end Papers.LiminaryCharacterization20261113



