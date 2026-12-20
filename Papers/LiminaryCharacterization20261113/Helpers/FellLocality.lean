module

public import Papers.LiminaryCharacterization20261113.Helpers.FellRankBounds
public import Papers.LiminaryCharacterization20261113.Helpers.IdealTypeI
public import Papers.LiminaryCharacterization20261113.Helpers.WeightedRankOne
public import Papers.LiminaryCharacterization20261113.Helpers.RankOnePatchTransport
public import Papers.LiminaryCharacterization20261113.Helpers.HereditaryElementWeights
public import Papers.LiminaryCharacterization20261113.Helpers.HomogeneousQuotientPatch
public import Papers.LiminaryCharacterization20261113.Helpers.MatrixCornerPatch

/-! # Ideal locality and rank-one reduction of Fell point ranks -/

public section

universe u v

namespace Papers.LiminaryCharacterization20261113

open Set Helpers

-- @env: S2
variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- If [I is a closed ideal](hyp:hI) and [b is a local section at t on an open neighborhood
U in the spectrum of I](hyp:hs), then [b, viewed in the ambient algebra, is a local section
at the corresponding ambient point on some open neighborhood V, with section rank exactly
equal to its original section rank on U](goal). -/
-- @node: idealLocalSection_ambient
lemma idealLocalSection_ambient (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A))
    {t : Spectrum (idealSubalgebra I hI)} {U : Set (Spectrum (idealSubalgebra I hI))}
    {b : idealSubalgebra I hI} (hs : LocalSection (idealSubalgebra I hI) t U b) :
    ∃ V : Set (Spectrum A),
      LocalSection A (idealDualHomeomorph I hI t).1 V (b : A) ∧
        sectionRank V (b : A) = sectionRank U b := by
  let e : Spectrum (idealSubalgebra I hI) ≃ₜ idealOpenSet I := idealDualHomeomorph I hI
  let g : Spectrum (idealSubalgebra I hI) → Spectrum A := fun s ↦ (e s).1
  let f : U → Spectrum A := fun s ↦ g s.1
  have hge : Topology.IsEmbedding g :=
    (Topology.IsEmbedding.subtypeVal).comp e.isEmbedding
  have hfe : Topology.IsEmbedding f := hge.comp (Topology.IsEmbedding.subtypeVal)
  have hrange : Set.range f = g '' U := by
    ext s
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hopen : IsOpen (Set.range f) := by
    rw [hrange]
    exact ((idealOpenSet_isOpen I).isOpenMap_subtype_val.comp e.isOpenMap)
      U hs.neighborhood.1
  have hsection : LocalSection A (e t).1 (Set.range f) (b : A) := by
    refine ⟨⟨hopen, ⟨⟨t, hs.neighborhood.2⟩, rfl⟩⟩,
      idealElement_positive_coe I hI hs.positive, ?_⟩
    rintro s ⟨x, rfl⟩
    change 0 < elementRank (b : A) (idealDualHomeomorph I hI x.1).1 ∧
      elementRank (b : A) (idealDualHomeomorph I hI x.1).1 < ⊤
    rw [elementRank_idealDualHomeomorph]
    exact hs.finiteSupport x.1 x.2
  refine ⟨Set.range f, hsection, ?_⟩
  let eU : U ≃ₜ Set.range f := hfe.toHomeomorph
  let w : Set.range f → ℕ∞ := fun s ↦ elementWeight (b : A) s.1
  have heq : (fun s : U ↦ elementWeight b s.1) = w ∘ eU := by
    funext s
    exact (elementRank_idealDualHomeomorph I hI b s.1).symm
  change spaceRank w = spaceRank (fun s : U ↦ elementWeight b s.1)
  rw [heq]
  exact (spaceRank_eq_of_support_homeomorph w (w ∘ eU)
    (eU.subtype (fun _ ↦ Iff.rfl)) (fun _ ↦ rfl)).symm

/-- If [I is closed](hyp:hI), [the ambient algebra is type I](hyp:hA), and [the ideal algebra
is type I](hyp:hIdeal), then [the ambient Fell point rank at the point corresponding to t
is at most the Fell point rank of t in the ideal](goal). -/
-- @node: pointFellRank_ambient_le_ideal
lemma pointFellRank_ambient_le_ideal (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) (hA : IsTypeI A)
    (hIdeal : IsTypeI (idealSubalgebra I hI)) (t : Spectrum (idealSubalgebra I hI)) :
    pointFellRank hA (idealDualHomeomorph I hI t).1 ≤ pointFellRank hIdeal t := by
  apply le_iInf
  intro U
  apply le_iInf
  intro b
  apply le_iInf
  intro hs
  obtain ⟨V, hV, hrank⟩ := idealLocalSection_ambient I hI hs
  exact (pointFellRank_le_sectionRank hA hV).trans
    (WithTop.coe_le_coe.mpr hrank.le)

/-- Suppose [U is open](hyp:hU), its hereditary section algebra has spectrum homeomorphic
to U, and [this homeomorphism preserves the weight of every element under inclusion in the
ambient algebra](hyp:he). If [b is a local section at t on V in the hereditary algebra](hyp:hs),
then [b is an ambient local section at the image of t on some open neighborhood W, with
section rank equal to its original section rank on V](goal). -/
-- @node: hereditaryLocalSection_ambient
lemma hereditaryLocalSection_ambient {U : Set (Spectrum A)} {a : A} (hU : IsOpen U)
    (e : Spectrum (sectionHereditaryAlgebra U a) ≃ₜ U)
    (he : ∀ (s : Spectrum (sectionHereditaryAlgebra U a))
      (b : sectionHereditaryAlgebra U a),
        elementWeight b s = elementWeight (b : A) (e s).1)
    {t : Spectrum (sectionHereditaryAlgebra U a)}
    {V : Set (Spectrum (sectionHereditaryAlgebra U a))} {b : sectionHereditaryAlgebra U a}
    (hs : LocalSection (sectionHereditaryAlgebra U a) t V b) :
    ∃ W : Set (Spectrum A), LocalSection A (e t).1 W (b : A) ∧
      sectionRank W (b : A) = sectionRank V b := by
  let g : Spectrum (sectionHereditaryAlgebra U a) → Spectrum A := fun s ↦ (e s).1
  let f : V → Spectrum A := fun s ↦ g s.1
  have hge : Topology.IsEmbedding g := Topology.IsEmbedding.subtypeVal.comp e.isEmbedding
  have hfe : Topology.IsEmbedding f := hge.comp Topology.IsEmbedding.subtypeVal
  have hrange : Set.range f = g '' V := by
    ext s
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hopen : IsOpen (Set.range f) := by
    rw [hrange]
    exact (hU.isOpenMap_subtype_val.comp e.isOpenMap) V hs.neighborhood.1
  have hsection : LocalSection A (e t).1 (Set.range f) (b : A) := by
    refine ⟨⟨hopen, ⟨⟨t, hs.neighborhood.2⟩, rfl⟩⟩, ?_, ?_⟩
    · exact positive_map_nonUnitalStarAlgHom
        (NonUnitalStarSubalgebraClass.subtype (sectionHereditaryAlgebra U a)) hs.positive
    · rintro s ⟨x, rfl⟩
      change 0 < elementWeight (b : A) (e x.1).1 ∧
        elementWeight (b : A) (e x.1).1 < ⊤
      rw [← he x.1 b]
      exact hs.finiteSupport x.1 x.2
  refine ⟨Set.range f, hsection, ?_⟩
  let eV : V ≃ₜ Set.range f := hfe.toHomeomorph
  let w : Set.range f → ℕ∞ := fun s ↦ elementWeight (b : A) s.1
  have hweight : (fun s : V ↦ elementWeight b s.1) = w ∘ eV := by
    funext s
    exact he s.1 b
  change spaceRank w = spaceRank (fun s : V ↦ elementWeight b s.1)
  rw [hweight]
  exact (spaceRank_eq_of_support_homeomorph w (w ∘ eV)
    (eV.subtype (fun _ ↦ Iff.rfl)) (fun _ ↦ rfl)).symm

/-- Suppose [U is open](hyp:hU), [the ambient algebra is type I](hyp:hA), [its hereditary
section algebra is type I](hyp:hB), and their spectra are related by a homeomorphism onto U
that [preserves all element weights under inclusion](hyp:he). Then [the ambient Fell point
rank at the image of t is at most the Fell point rank of t in the hereditary algebra](goal). -/
-- @node: pointFellRank_ambient_le_sectionHereditary
lemma pointFellRank_ambient_le_sectionHereditary {U : Set (Spectrum A)} {a : A}
    (hU : IsOpen U) (hA : IsTypeI A) (hB : IsTypeI (sectionHereditaryAlgebra U a))
    (e : Spectrum (sectionHereditaryAlgebra U a) ≃ₜ U)
    (he : ∀ (s : Spectrum (sectionHereditaryAlgebra U a))
      (b : sectionHereditaryAlgebra U a),
        elementWeight b s = elementWeight (b : A) (e s).1)
    (t : Spectrum (sectionHereditaryAlgebra U a)) :
    pointFellRank hA (e t).1 ≤ pointFellRank hB t := by
  apply le_iInf
  intro V
  apply le_iInf
  intro b
  apply le_iInf
  intro hs
  obtain ⟨W, hW, hr⟩ := hereditaryLocalSection_ambient hU e he hs
  exact (pointFellRank_le_sectionRank hA hW).trans (WithTop.coe_le_coe.mpr hr.le)

/-- If [I is a closed ideal](hyp:hI), [V is open in the ambient spectrum](hyp:hV), and
[V lies in the open spectral set associated with I](hyp:hVI), then [the hereditary section
algebra determined by V and any element a is contained in I](goal). -/
-- @node: sectionHereditaryAlgebra_le_ideal
lemma sectionHereditaryAlgebra_le_ideal (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) {V : Set (Spectrum A)} (hV : IsOpen V)
    (hVI : V ⊆ idealOpenSet I) (a : A) :
    sectionHereditaryAlgebra V a ≤ idealSubalgebra I hI := by
  have hle : idealOfSet V ≤ I :=
    closedIdeal_le_of_idealOpenSet_subset
      ⟨idealOfSet V, idealOfSet_isClosed V⟩ ⟨I, hI⟩ (by
        change idealOpenSet (idealOfSet V) ⊆ idealOpenSet I
        rw [idealOpenSet_idealOfSet_eq hV]
        exact hVI)
  intro b hb
  exact hle hb.1

/-- If [the ambient algebra is separable](hyp:hSep), [I is a closed ideal](hyp:hI), and
[a is a local section at t on U](hyp:hs), then [there is a positive element b of I whose
ambient weight equals that of a on the intersection of U with the open spectral set of I,
and is zero outside that intersection](goal). -/
-- @node: ambientLocalSection_restricted_weight
lemma ambientLocalSection_restricted_weight (hSep : Separability A)
    (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A))
    {t : Spectrum A} {U : Set (Spectrum A)} {a : A}
    (hs : LocalSection A t U a) :
    ∃ b : idealSubalgebra I hI, Positive b ∧
      (∀ s ∈ U ∩ idealOpenSet I, elementWeight (b : A) s = elementWeight a s) ∧
      (∀ s ∉ U ∩ idealOpenSet I, elementWeight (b : A) s = 0) := by
  let V := U ∩ idealOpenSet I
  have hV : IsOpen V := hs.neighborhood.1.inter (idealOpenSet_isOpen I)
  have hsub : V ⊆ idealOpenSet I := fun _ h ↦ h.2
  have : TopologicalSpace.SeparableSpace A := hSep
  have : TopologicalSpace.SeparableSpace (sectionHereditaryAlgebra V a) :=
    Topology.IsEmbedding.subtypeVal.separableSpace
  obtain ⟨c, hc⟩ := blackadar_separable_strictly_positive_exists
    (A := sectionHereditaryAlgebra V a)
    (show TopologicalSpace.SeparableSpace (sectionHereditaryAlgebra V a) from inferInstance)
  let φ := NonUnitalStarSubalgebra.inclusion
    (sectionHereditaryAlgebra_le_ideal I hI hV hsub a)
  refine ⟨φ c, positive_map_nonUnitalStarAlgHom φ hc.1, ?_, ?_⟩
  · intro s hsV
    exact sectionHereditary_elementWeight_eq_of_strictlyPositive V hs.positive c hc s
      (subset_idealOpenSet_idealOfSet hV hsV)
  · intro s hsV
    exact sectionHereditaryAlgebra_elementWeight_eq_zero_outside V a c hsV

/-- If [the ambient algebra is separable](hyp:hSep), [I is a closed ideal](hyp:hI), and
[a is an ambient local section on U at the point corresponding to t in the spectrum of
I](hyp:hs), then [there is a local section b of I at t on some neighborhood V whose section
rank equals the section rank of a on the intersection of U with the open spectral set of
I](goal). -/
-- @node: ambientLocalSection_ideal
lemma ambientLocalSection_ideal (hSep : Separability A)
    (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A))
    {t : Spectrum (idealSubalgebra I hI)} {U : Set (Spectrum A)} {a : A}
    (hs : LocalSection A (idealDualHomeomorph I hI t).1 U a) :
    ∃ V b, LocalSection (idealSubalgebra I hI) t V b ∧
      sectionRank V b = sectionRank (U ∩ idealOpenSet I) a := by
  let e := idealDualHomeomorph I hI
  let W := U ∩ idealOpenSet I
  let V : Set (Spectrum (idealSubalgebra I hI)) := {s | (e s).1 ∈ U}
  obtain ⟨b, hb, heq, _⟩ := ambientLocalSection_restricted_weight hSep I hI hs
  have hweight (s : V) : elementWeight b s.1 = elementWeight a (e s.1).1 := by
    exact (elementRank_idealDualHomeomorph I hI b s.1).symm.trans
      (heq _ ⟨s.2, (e s.1).2⟩)
  have hV : IsOpen V := hs.neighborhood.1.preimage
    (continuous_subtype_val.comp e.continuous)
  have hsection : LocalSection (idealSubalgebra I hI) t V b := by
    refine ⟨⟨hV, hs.neighborhood.2⟩, hb, ?_⟩
    intro s hsV
    rw [show elementWeight b s = elementWeight a (e s).1 from hweight ⟨s, hsV⟩]
    exact hs.finiteSupport _ hsV
  let f : V → Spectrum A := fun s ↦ (e s.1).1
  have hf : Topology.IsEmbedding f :=
    (Topology.IsEmbedding.subtypeVal.comp e.isEmbedding).comp
      Topology.IsEmbedding.subtypeVal
  have hrange : Set.range f = W := by
    ext s
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q.2, (e q.1).2⟩
    · rintro ⟨hsU, hsI⟩
      refine ⟨⟨e.symm ⟨s, hsI⟩, ?_⟩, ?_⟩
      · change (e (e.symm ⟨s, hsI⟩)).1 ∈ U
        simpa using hsU
      · change (e (e.symm ⟨s, hsI⟩)).1 = s
        simp
  let j : V ≃ₜ W := hf.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let w : W → ℕ∞ := fun s ↦ elementWeight a s.1
  have hw : (fun s : V ↦ elementWeight b s.1) = w ∘ j := by
    funext s
    exact hweight s
  refine ⟨V, b, hsection, ?_⟩
  change spaceRank (fun s : V ↦ elementWeight b s.1) = spaceRank w
  rw [hw]
  exact spaceRank_eq_of_support_homeomorph w (w ∘ j)
    (j.subtype (fun _ ↦ Iff.rfl)) (fun _ ↦ rfl)

/-- If [U is open](hyp:hU), [V is open](hyp:hV), [V is contained in U](hyp:hVU), and
[the weight w is strictly positive throughout U](hyp:hpos), then [the space rank of w
restricted to V is at most its space rank restricted to U](goal). -/
-- @node: spaceRank_open_subset_le_of_positive
lemma spaceRank_open_subset_le_of_positive {X : Type v} [TopologicalSpace X]
    (w : X → ℕ∞) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) (hpos : ∀ x ∈ U, 0 < w x) :
    spaceRank (fun x : V ↦ w x.1) ≤ spaceRank (fun x : U ↦ w x.1) := by
  have hVr := spaceRank_eq_iSup_of_positive (fun x : V ↦ w x.1)
    (fun x : V ↦ hpos x.1 (hVU x.2))
  have hUr := spaceRank_eq_iSup_of_positive (fun x : U ↦ w x.1)
    (fun x : U ↦ hpos x.1 x.2)
  have hbound : (⨆ x : V, pointRank (fun y : V ↦ w y.1) x) ≤
      ⨆ x : U, pointRank (fun y : U ↦ w y.1) x := by
    apply Ordinal.iSup_le
    intro x
    have hpV := pointRank_open_restriction w V hV x
    have hpU := pointRank_open_restriction w U hU (⟨x.1, hVU x.2⟩ : U)
    exact hpV.le.trans (hpU.symm.le.trans (Ordinal.le_iSup
      (fun y : U ↦ pointRank (fun z : U ↦ w z.1) y) ⟨x.1, hVU x.2⟩))
  exact hVr.le.trans (hbound.trans hUr.symm.le)

/-- If [a is a local section at t on U](hyp:hs), [V is open](hyp:hV), and [V is contained
in U](hyp:hVU), then [the section rank of a on V is at most its section rank on U](goal). -/
-- @node: localSection_sectionRank_open_subset_le
lemma localSection_sectionRank_open_subset_le {t : Spectrum A}
    {U V : Set (Spectrum A)} {a : A} (hs : LocalSection A t U a)
    (hV : IsOpen V) (hVU : V ⊆ U) : sectionRank V a ≤ sectionRank U a := by
  exact spaceRank_open_subset_le_of_positive (elementWeight a) hs.neighborhood.1 hV hVU
    (fun s hsU ↦ (hs.finiteSupport s hsU).1)

/-- If [the ambient algebra is separable](hyp:hSep), [I is closed](hyp:hI), [the ambient
algebra is type I](hyp:hA), and [the ideal algebra is type I](hyp:hIdeal), then [the Fell
point rank of t in I is at most the ambient Fell point rank at the corresponding point](goal). -/
-- @node: pointFellRank_ideal_le_ambient
lemma pointFellRank_ideal_le_ambient (hSep : Separability A)
    (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A)) (hA : IsTypeI A)
    (hIdeal : IsTypeI (idealSubalgebra I hI)) (t : Spectrum (idealSubalgebra I hI)) :
    pointFellRank hIdeal t ≤ pointFellRank hA (idealDualHomeomorph I hI t).1 := by
  apply le_iInf
  intro U
  apply le_iInf
  intro a
  apply le_iInf
  intro hs
  obtain ⟨V, b, hV, hrank⟩ := ambientLocalSection_ideal hSep I hI hs
  have hr := localSection_sectionRank_open_subset_le hs
    (hs.neighborhood.1.inter (idealOpenSet_isOpen I)) Set.inter_subset_left
  exact (pointFellRank_le_sectionRank hIdeal hV).trans
    (WithTop.coe_le_coe.mpr (hrank.le.trans hr))

-- @node: prop:fell-locality
/-- Suppose [the algebra is separable](hyp:hSep), [all its irreducible representations are
nonzero and nondegenerate](hyp:hRep), [it is type I and I is a closed ideal](hyp:hI), and [the
Archbold–Somerset trace estimate holds](hyp:h_trace_of_gate). Then [I is type I and its
Fell point ranks agree with the corresponding ambient Fell point ranks; moreover, if all
ambient irreducible representations are finite dimensional, the ambient Fell point ranks
and global Fell rank are bounded above by the corresponding Pedersen ranks](goal). -/
lemma fell_locality (hSep : Separability A) (hRep : RepresentationsNondegenerate A)
    (I : TwoSidedIdeal A) (hI : FellLocalityIdeal I)
    (h_trace_of_gate : ArchboldSomersetTraceEstimate.{u, u + 1}) :
    (∃ hIdeal : IsTypeI (idealSubalgebra I hI.2),
      ∀ t : Spectrum (idealSubalgebra I hI.2),
        pointFellRank hIdeal t = pointFellRank hI.1 (idealDualHomeomorph I hI.2 t).1) ∧
      (FellLocalityPreliminary A →
        (∀ t : Spectrum A, pointFellRank hI.1 t ≤ (pointPedersenRank t : WithTop Ordinal)) ∧
        fellRank hI.1 ≤ (pedersenRank A : WithTop Ordinal)) := by
  refine ⟨?_, fun hpre ↦ preliminary_fell_rank_bounds hSep hpre h_trace_of_gate⟩
  suffices hremaining : ∃ hIdeal : IsTypeI (idealSubalgebra I hI.2),
      ∀ t : Spectrum (idealSubalgebra I hI.2),
        pointFellRank hIdeal t ≤ pointFellRank hI.1 (idealDualHomeomorph I hI.2 t).1 by
    obtain ⟨hIdeal, hle⟩ := hremaining
    exact ⟨hIdeal, fun t ↦ le_antisymm (hle t)
      (pointFellRank_ambient_le_ideal I hI.2 hI.1 hIdeal t)⟩
  suffices hIdeal : IsTypeI (idealSubalgebra I hI.2) from
    ⟨hIdeal, pointFellRank_ideal_le_ambient hSep I hI.2 hI.1 hIdeal⟩
  exact isTypeI_idealSubalgebra I hI.2 hI.1

/-- Suppose [b is a local section at t on V](hyp:hsb), [V is contained in U](hyp:hVU),
[the weights of b and a agree on V outside the derivative of order α of the weight of a
on U](hyp:heq), and [the weight of b equals one on V inside that derivative](hyp:hone).
Then [the section rank of b on V is at most ω times α plus one](goal). -/
-- @node: localSection_rank_le_of_rank_one_patch
lemma localSection_rank_le_of_rank_one_patch {t : Spectrum A}
    {U V : Set (Spectrum A)} {a b : A} (hsb : LocalSection A t V b)
    (hVU : V ⊆ U) (α : Ordinal.{u + 1})
    (heq : ∀ s : V,
      (⟨s.1, hVU s.2⟩ : U) ∉
        weightDerivative (fun q : U ↦ elementWeight a q.1) α →
      elementWeight b s.1 = elementWeight a s.1)
    (hone : ∀ s : V,
      (⟨s.1, hVU s.2⟩ : U) ∈
        weightDerivative (fun q : U ↦ elementWeight a q.1) α →
      elementWeight b s.1 = 1) : sectionRank V b ≤ omegaMul α + 1 := by
  let f : V → U := fun s ↦ ⟨s.1, hVU s.2⟩
  exact spaceRank_le_of_rank_one_patch (fun q : U ↦ elementWeight a q.1)
    (fun s : V ↦ elementWeight b s.1) f (by fun_prop) α
    (fun s ↦ (hsb.finiteSupport s.1 s.2).1) heq hone

/-- Suppose [the algebra is separable](hyp:hSep) and [is type I with finite-dimensional
irreducible representations](hyp:hA), [I is closed](hyp:hI), and [the open spectral set of
I is the complement of the derivative of order α of the representation-dimension
weight](hyp:hopen). If [p is positive in the quotient by I](hyp:hp), [its weight is at most
one at every quotient spectral point](hyp:hpone), [its weight at q₀ is one](hyp:hp₀), and
[the Archbold–Somerset trace estimate holds](hyp:htrace), then [the ambient Fell point rank
at the point corresponding to q₀ is at most ω times α plus one](goal). -/
-- @node: pointFellRank_le_of_quotient_rank_one_patch
lemma pointFellRank_le_of_quotient_rank_one_patch (hSep : Separability A)
    (hA : IsPreliminary A) (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A))
    (α : Ordinal.{u + 1})
    (hopen : idealOpenSet I = (weightDerivative (dimensionWeight A) α)ᶜ)
    {p : ClosedIdealQuotient I hI} (hp : Positive p)
    (hpone : ∀ q : Spectrum (ClosedIdealQuotient I hI), elementWeight p q ≤ 1)
    (q₀ : Spectrum (ClosedIdealQuotient I hI)) (hp₀ : elementWeight p q₀ = 1)
    (htrace : ArchboldSomersetTraceEstimate.{u, u + 1}) :
    pointFellRank hA.1 (quotientDualHomeomorph I hI q₀).1 ≤
      ((omegaMul α + 1 : Ordinal) : WithTop Ordinal) := by
  obtain ⟨V, b, hs, hr⟩ :=
    sectionRank_le_of_quotient_rank_one_patch hSep hA I hI α hopen hp hpone q₀ hp₀ htrace
  exact (pointFellRank_le_sectionRank hA.1 hs).trans (WithTop.coe_le_coe.mpr hr)

set_option maxHeartbeats 1000000 in
-- @node: lem:rank-one-reduction
/-- Suppose [the algebra is separable](hyp:hSep), [all its irreducible representations are
nonzero and nondegenerate](hyp:hRep), [it is type I](hyp:hA), [a is a local section at t on U](hyp:hs),
and [α is the point order at t of the weight of a restricted to U](hyp:hα). If [the
Archbold–Somerset trace estimate holds](hyp:h_trace_of_gate) and [Fell's local triviality
theorem for homogeneous algebras holds](hyp:h_homogeneous_of_gate), then [the Fell point rank
at t is at most ω times α plus one](goal). -/
lemma rank_one_reduction (hSep : Separability A) (hRep : RepresentationsNondegenerate A)
    (hA : IsTypeI A) {t : Spectrum A} {U : Set (Spectrum A)} {a : A}
    (hs : LocalSection A t U a) (α : Ordinal.{u + 1})
    (hα : RankOneOrder t U a hs.neighborhood.2 α)
    (h_trace_of_gate : ArchboldSomersetTraceEstimate.{u, u + 1})
    (h_homogeneous_of_gate : FellHomogeneousLocalTriviality.{u}) :
    pointFellRank hA t ≤ ((omegaMul α + 1 : Ordinal) : WithTop Ordinal) := by
  have hw := elementWeight_isWeight_of_separable hSep hs.positive h_trace_of_gate
  have hB := sectionHereditary_canonicalMap_isPreliminary hs
  obtain ⟨e, he, hd⟩ := sectionHereditary_elementWeight_homeomorph hs hw
  let q := e.symm ⟨t, hs.neighborhood.2⟩
  have hpoint : (e q).1 = t := congrArg Subtype.val (e.apply_symm_apply _)
  have hweight : dimensionWeight (sectionHereditaryAlgebra U a) =
      (fun s : U ↦ elementWeight a s.1) ∘ e := funext hd
  have horder : pointOrder (dimensionWeight (sectionHereditaryAlgebra U a)) q = α := by
    rw [hweight, pointOrder_homeomorph, e.apply_symm_apply]
    exact hα.symm
  have htransport := pointFellRank_ambient_le_sectionHereditary
    hs.neighborhood.1 hA hB.1 e he q
  rw [hpoint] at htransport
  apply htransport.trans
  rw [← horder]
  let B := sectionHereditaryAlgebra U a
  have : TopologicalSpace.SeparableSpace A := hSep
  have : SecondCountableTopology A := inferInstance
  have hSepB : Separability B := (inferInstance : TopologicalSpace.SeparableSpace B)
  have hwB := dimensionWeight_isWeight_of_separable hSepB h_trace_of_gate
  have : T1Space (Spectrum B) := spectrum_t1_of_finite_dimensionWeight hwB hB.2
  have hXB : PreliminarySpace (Spectrum B) (dimensionWeight B) :=
    ⟨hwB.toSecondCountableTopology, spectrum_locallyCompact,
      spectrum_fellHereditarilyBaire (A := B),
      (show T0Space (Spectrum B) from inferInstance), hwB.domain, hwB.inequality,
      hB.2, dimensionWeight_pos⟩
  let β := pointOrder (dimensionWeight B) q
  have hstratum := mem_weightStratum_pointOrder_of_preliminary (dimensionWeight B) hXB q
  let F := weightDerivative (dimensionWeight B) β
  let I : TwoSidedIdeal B := idealOfSet Fᶜ
  have hI : IsClosed (I : Set B) := idealOfSet_isClosed Fᶜ
  let Q := ClosedIdealQuotient I hI
  obtain ⟨q₀, n, J, hq₀, hn, hqJ, hhom⟩ :=
    homogeneous_quotient_ideal_at_stratum β hstratum (hB.2 q)
  have : TopologicalSpace.SeparableSpace B := hSepB
  have hSepQ : Separability Q := separability_closedIdealQuotient hSepB I hI
  obtain ⟨z, V, hz, hV, hzV, hchart⟩ :=
    homogeneous_ideal_local_matrix_patch hSepQ J hqJ n hn hhom h_homogeneous_of_gate
  have hopen : idealOpenSet I = Fᶜ :=
    idealOpenSet_idealOfSet_eq (weightDerivative_isClosed _ β).isOpen_compl
  have hqpoint : (quotientDualHomeomorph I hI q₀).1 = q := hq₀
  suffices hpatch : ∃ p : Q, Positive p ∧
      (∀ s : Spectrum Q, elementWeight p s ≤ 1) ∧ elementWeight p q₀ = 1 by
    obtain ⟨p, hp, hpone, hp₀⟩ := hpatch
    have hbound := pointFellRank_le_of_quotient_rank_one_patch
      hSepB hB I hI β hopen hp hpone q₀ hp₀ h_trace_of_gate
    rw [hqpoint] at hbound
    exact hbound
  let K := idealOfSet V
  have hK : IsClosed (K : Set (closedIdealAlgebra J)) := idealOfSet_isClosed V
  have hzK : z ∈ idealOpenSet K := by
    rwa [idealOpenSet_idealOfSet_eq hV]
  let zV := (idealDualHomeomorph K hK).symm ⟨z, hzK⟩
  have hzVpoint : (idealDualHomeomorph K hK zV).1 = z :=
    congrArg Subtype.val ((idealDualHomeomorph K hK).apply_symm_apply ⟨z, hzK⟩)
  suffices hlocal : ∃ p : idealSubalgebra K hK, Positive p ∧
      (∀ s : Spectrum (idealSubalgebra K hK), elementWeight p s ≤ 1) ∧
      elementWeight p zV = 1 by
    have hJpatch := positive_rank_one_patch_of_ideal
      (A := closedIdealAlgebra J) K hK zV hlocal
    rw [hzVpoint] at hJpatch
    have hQpatch := positive_rank_one_patch_of_ideal (A := Q) J.1 J.2 z hJpatch
    rwa [hz] at hQpatch
  have : TopologicalSpace.SeparableSpace Q := hSepQ
  have : SecondCountableTopology Q := inferInstance
  have hSepK : Separability (idealSubalgebra K hK) :=
    (inferInstance : TopologicalSpace.SeparableSpace (idealSubalgebra K hK))
  have hfK : FiniteWeight (dimensionWeight (idealSubalgebra K hK)) := by
    intro s
    change representationDimension s ≠ ⊤
    rw [← representationDimension_idealDualHomeomorph K hK s]
    change dimensionWeight (closedIdealAlgebra J) (idealDualHomeomorph K hK s).1 ≠ ⊤
    rw [hhom]
    exact ENat.natCast_ne_top n
  obtain ⟨chart⟩ := hchart
  exact positive_rank_one_patch_of_matrix_chart hSepK hfK h_trace_of_gate chart zV

end Papers.LiminaryCharacterization20261113
