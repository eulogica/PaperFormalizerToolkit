module

public import Papers.LiminaryCharacterization20261113.Helpers.Sections
public import Papers.LiminaryCharacterization20261113.Helpers.C0SummandRepresentations
public import Papers.LiminaryCharacterization20261113.Helpers.FiniteRepresentationImage

/-! # Preliminary algebras and minimal transfinite homogeneous filtrations -/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Helpers

-- @env: S2
variable {A : Type u} [NonUnitalCStarAlgebra A]

-- @node: finiteWeight_of_starAlgEquiv
/-- If two algebras are related by a star algebra equivalence and [every irreducible
representation of the second is finite-dimensional](hyp:hB), then [every irreducible
representation of the first is finite-dimensional](goal). -/
lemma finiteWeight_of_starAlgEquiv {B : Type u} [NonUnitalCStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) (hB : FiniteWeight (dimensionWeight B)) :
    FiniteWeight (dimensionWeight A) := by
  intro t
  induction t using Quotient.inductionOn with
  | h π =>
    let σ := Helpers.pullbackRepresentation e.symm.toNonUnitalStarAlgHom e.symm.surjective π
    exact hB (Quotient.mk _ σ)

-- @node: finiteWeight_of_isHomogeneous
/-- If [every irreducible representation of the algebra has the same finite dimension
n](hyp:hA), then [all its irreducible representations are finite-dimensional](goal). -/
lemma finiteWeight_of_isHomogeneous {n : ℕ} (hA : IsHomogeneous A n) :
    FiniteWeight (dimensionWeight A) := by
  intro t
  rw [hA t]
  exact ENat.coe_ne_top n

-- @node: finiteWeight_of_homogeneousDecomposition
/-- If [the algebra is a c₀ direct sum of homogeneous algebras of positive finite
dimensions](hyp:hA), then [all its irreducible representations are finite-dimensional](goal). -/
lemma finiteWeight_of_homogeneousDecomposition (hA : HasHomogeneousDecomposition A) :
    FiniteWeight (dimensionWeight A) := by
  obtain ⟨ι, _, D, ⟨e⟩, hD⟩ := hA
  apply finiteWeight_of_starAlgEquiv e
  apply c0Nonunital_finiteWeight
  intro i
  obtain ⟨n, _, hn⟩ := hD i
  exact finiteWeight_of_isHomogeneous hn

-- @node: c0Nonunital_dimension_eq_of_coordinate
/-- If [a representation of a c₀ direct sum acts nontrivially on an element supported
at coordinate i](hyp:ha) and [the algebra at that coordinate is homogeneous of dimension
n](hyp:hn), then [the representation's Hilbert space has dimension n](goal). -/
lemma c0Nonunital_dimension_eq_of_coordinate {ι : Type u} (D : ι → Type u)
    [∀ i, NonUnitalCStarAlgebra (D i)] (π : HilbertRepresentation.{u, u} (c0Sum D))
    (i : ι) (a : D i) (ha : π.ρ (c0NonunitalSingle D i a) ≠ 0)
    {n : ℕ} (hn : IsHomogeneous (D i) n) : hilbertDimension π.H = n := by
  obtain ⟨σ, hσ⟩ := c0Nonunital_coordinate_representation D π i a ha
  rw [← hσ]
  exact hn (Quotient.mk _ σ)

-- @node: locallyConstant_dimensionWeight_of_homogeneousDecomposition
/-- If [the algebra decomposes as a c₀ direct sum of homogeneous algebras of positive
finite dimensions](hyp:hA), then [representation dimension is locally constant on its
spectrum](goal). -/
lemma locallyConstant_dimensionWeight_of_homogeneousDecomposition
    {A : Type u} [NonUnitalCStarAlgebra A] (hA : HasHomogeneousDecomposition A) :
    IsLocallyConstant (dimensionWeight A) := by
  classical
  obtain ⟨ι, _, D, ⟨e⟩, hD⟩ := hA
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro t
  induction t using Quotient.inductionOn with
  | h π =>
    let σ := pullbackRepresentation e.symm.toNonUnitalStarAlgHom e.symm.surjective π
    obtain ⟨i, a, ha⟩ := c0Nonunital_exists_nonzero_coordinate (fun i ↦ (D i).1) σ
    obtain ⟨n, _, hn⟩ := hD i
    let b := e.symm (c0NonunitalSingle (fun i ↦ (D i).1) i a)
    have hb : IsOpen (kernelOpen b) := by
      have hg : (TopologicalSpace.generateFrom
          (Set.range (kernelOpen (A := A)))).IsOpen (kernelOpen b) :=
        TopologicalSpace.isOpen_generateFrom_of_mem ⟨b, rfl⟩
      rw [← algebraDualTopology_eq_generateFrom.{u, u} A] at hg
      exact hg
    refine ⟨kernelOpen b, hb, ha, ?_⟩
    intro s hs
    induction s using Quotient.inductionOn with
    | h τ =>
      let υ := pullbackRepresentation e.symm.toNonUnitalStarAlgHom e.symm.surjective τ
      have hτ : hilbertDimension υ.H = n :=
        c0Nonunital_dimension_eq_of_coordinate (fun i ↦ (D i).1) υ i a hs hn
      have hπ : hilbertDimension σ.H = n :=
        c0Nonunital_dimension_eq_of_coordinate (fun i ↦ (D i).1) σ i a ha hn
      exact hτ.trans hπ.symm

-- @node: pedersenLength_lt_omegaOne
/-- If [the algebra is separable](hyp:hSep), [it is type I and all its irreducible
representations are finite-dimensional](hyp:hA), and [the Archbold–Somerset trace estimate
holds](hyp:htrace), then [its Pedersen length is a countable ordinal](goal). -/
lemma pedersenLength_lt_omegaOne (hSep : Separability A) (hA : IsPreliminary A)
    (htrace : ArchboldSomersetTraceEstimate.{u, u + 1}) :
    pedersenLength A < omegaOne := by
  have hw := dimensionWeight_isWeight_of_separable hSep htrace
  have : T1Space (Spectrum A) := spectrum_t1_of_finite_dimensionWeight hw hA.2
  have hX : PreliminarySpace (Spectrum A) (dimensionWeight A) :=
    ⟨hw.toSecondCountableTopology, spectrum_locallyCompact,
      spectrum_fellHereditarilyBaire, (show T0Space (Spectrum A) from inferInstance),
      hw.domain, hw.inequality, hA.2, dimensionWeight_pos⟩
  obtain ⟨α, hα, hempty⟩ := (derivative_exhausts (dimensionWeight A) hX).1
  have hs : Function.support (dimensionWeight A) = Set.univ := by
    ext t
    exact iff_of_true (ne_of_gt (dimensionWeight_pos t)) (Set.mem_univ t)
  have hle : pedersenLength A ≤ α := by
    apply csInf_le'
    change weightDerivative (fun t : Function.support (dimensionWeight A) ↦
      dimensionWeight A t.1) α = ∅
    rw [weightDerivative_open_preimage (dimensionWeight A) _ (hs ▸ isOpen_univ), hempty]
    exact Set.preimage_empty
  exact hle.trans_lt hα

-- @node: pedersenRank_lt_omegaOne
/-- If [the algebra is separable](hyp:hSep), [it is type I and all its irreducible
representations are finite-dimensional](hyp:hA), and [the Archbold–Somerset trace estimate
holds](hyp:htrace), then [its Pedersen rank is a countable ordinal](goal). -/
lemma pedersenRank_lt_omegaOne (hSep : Separability A) (hA : IsPreliminary A)
    (htrace : ArchboldSomersetTraceEstimate.{u, u + 1}) :
    pedersenRank A < omegaOne := by
  have hw := dimensionWeight_isWeight_of_separable hSep htrace
  have : T1Space (Spectrum A) := spectrum_t1_of_finite_dimensionWeight hw hA.2
  have hX : PreliminarySpace (Spectrum A) (dimensionWeight A) :=
    ⟨hw.toSecondCountableTopology, spectrum_locallyCompact,
      spectrum_fellHereditarilyBaire, (show T0Space (Spectrum A) from inferInstance),
      hw.domain, hw.inequality, hA.2, dimensionWeight_pos⟩
  obtain ⟨α, hα, hempty⟩ := weightDerivative_exhausts_countable (dimensionWeight A) hX
  have hbound : pedersenRank A ≤ omegaMul α := by
    rw [pedersenRank, spaceRank_eq_iSup_of_positive _ dimensionWeight_pos]
    apply Ordinal.iSup_le
    intro t
    obtain ⟨β, hβ, htβ⟩ := exists_stratum_of_notMem_derivative
      (dimensionWeight A) α t (by simp only [hempty, Set.mem_empty_iff_false, not_false_eq_true])
    rw [pointRank, pointOrder_eq_of_mem_stratum _ htβ]
    have hstep : omegaMul β + ((dimensionWeight A t).toNat : Ordinal.{u + 1}) <
        omegaMul (β + 1) := by
      unfold omegaMul
      rw [mul_add, mul_one]
      exact add_lt_add_right (Ordinal.natCast_lt_omega0 _) _
    exact hstep.le.trans (mul_le_mul_right (Order.add_one_le_of_lt hβ) _)
  apply hbound.trans_lt
  change Ordinal.omega0 * α < (Cardinal.aleph 1).ord
  rw [Cardinal.ord_aleph]
  apply Cardinal.lt_omega_iff_card_lt.mpr
  apply Cardinal.lt_aleph_one_iff.mpr
  calc
    (Ordinal.omega0 * α).card = Cardinal.aleph0 * α.card := by
      rw [Ordinal.card_mul, Ordinal.card_omega0]
    _ ≤ Cardinal.aleph0 * Cardinal.aleph0 := by gcongr
    _ = Cardinal.aleph0 := Cardinal.aleph0_mul_eq le_rfl

-- @node: preliminary_has_countable_canonical_filtration
/-- If [the algebra is separable](hyp:hSep), [its representations are nondegenerate](hyp:hRep),
[it is type I with only finite-dimensional irreducible representations](hyp:hA), and
[the Archbold–Somerset trace estimate holds](hyp:htrace), then [its Pedersen length is
countable and its canonical Pedersen ideals form a homogeneous filtration of that length](goal). -/
lemma preliminary_has_countable_canonical_filtration
    (hSep : Separability A) (hRep : RepresentationsNondegenerate A)
    (hA : IsPreliminary A) (htrace : ArchboldSomersetTraceEstimate.{u, u + 1}) :
    pedersenLength A < omegaOne ∧
      IsHomogeneousFiltration (pedersenLength A) (canonicalPedersenIdeal (A := A)) := by
  exact ⟨pedersenLength_lt_omegaOne hSep hA htrace,
    (homogeneous_filtration hSep hRep hA htrace).1⟩

-- @node: filtration_limit_kernel
/-- For [a homogeneous ideal filtration of length δ](hyp:hI), if [λ is at most δ](hyp:hle),
[λ is a limit ordinal](hyp:hlam), and [the representation at t vanishes on every ideal
before λ](hyp:hvanish), then [it also vanishes on the ideal at λ](goal). -/
lemma filtration_limit_kernel {δ : Ordinal.{u + 1}}
    {I : Ordinal.{u + 1} → ClosedIdeal A} (hI : IsHomogeneousFiltration δ I)
    {lam : Ordinal.{u + 1}} (hle : lam ≤ δ) (hlam : Order.IsSuccLimit lam)
    (t : Spectrum A)
    (hvanish : ∀ α < lam, ((I α).1 : Set A) ⊆ Helpers.algebraKernel t) :
    ((I lam).1 : Set A) ⊆ Helpers.algebraKernel t := by
  rw [hI.2.2.2.1 lam hle hlam]
  apply closure_minimal _ (Helpers.algebraKernel_isClosed t)
  intro a ha
  obtain ⟨α, hα, ha⟩ := Set.mem_iUnion₂.mp ha
  exact hvanish α hα ha

-- @node: filtration_first_nonvanishing_stage
/-- Given [a homogeneous ideal filtration of length δ](hyp:hI), [every spectrum point t
first becomes nonzero on an ideal at a successor stage α + 1 at most δ, and its
representation vanishes on all earlier ideals](goal). -/
lemma filtration_first_nonvanishing_stage {δ : Ordinal.{u + 1}}
    {I : Ordinal.{u + 1} → ClosedIdeal A} (hI : IsHomogeneousFiltration δ I)
    (t : Spectrum A) :
    ∃ α, α + 1 ≤ δ ∧ t ∈ idealOpenSet (I (α + 1)).1 ∧
      ∀ β < α + 1, ((I β).1 : Set A) ⊆ Helpers.algebraKernel t := by
  classical
  have htop : t ∈ idealOpenSet (I δ).1 := by
    rw [hI.2.2.1]
    refine Quotient.inductionOn t ?_
    intro π hkill
    obtain ⟨a, ha⟩ := π.exists_nonzero_action
    exact ha (hkill (TwoSidedIdeal.mem_top A))
  let S : Set Ordinal.{u + 1} := {β | β ≤ δ ∧ t ∈ idealOpenSet (I β).1}
  have hS : S.Nonempty := ⟨δ, le_rfl, htop⟩
  let β := sInf S
  have hβ : β ∈ S := csInf_mem hS
  have hbefore : ∀ γ < β, ((I γ).1 : Set A) ⊆ Helpers.algebraKernel t := by
    intro γ hγ
    by_contra hnonzero
    have hmem : γ ∈ S := ⟨hγ.le.trans hβ.1, hnonzero⟩
    exact (not_le_of_gt hγ) (csInf_le' hmem)
  have hzero : β ≠ 0 := by
    intro hz
    have hkill := hβ.2
    change ¬ ((I β).1 : Set A) ⊆ Helpers.algebraKernel t at hkill
    rw [hz, hI.2.1] at hkill
    apply hkill
    intro a ha
    have ha0 : a = 0 := by
      rw [TwoSidedIdeal.coe_bot] at ha
      exact Set.mem_singleton_iff.mp ha
    subst a
    induction t using Quotient.inductionOn with
    | h π => change π.ρ 0 = 0; simp
  have hlimit : ¬ Order.IsSuccLimit β := by
    intro hlam
    exact hβ.2 (filtration_limit_kernel hI hβ.1 hlam t hbefore)
  rcases Order.isMin_or_mem_range_succ_or_isSuccLimit β with hmin | hsucc | hlam
  · exact (hzero (by simpa using hmin.eq_bot)).elim
  · obtain ⟨α, hα⟩ := hsucc
    have heq : α + 1 = β := by simpa only [Order.succ_eq_add_one] using hα
    exact ⟨α, heq ▸ hβ.1, heq ▸ hβ.2, heq ▸ hbefore⟩
  · exact (hlimit hlam).elim

-- @node: filtration_representation_quotient
/-- Given [a homogeneous ideal filtration of length δ](hyp:hI), [every spectrum point t
comes from a spectrum point of a successive quotient at some stage α below δ under the
canonical relative quotient correspondence, with the same representation dimension](goal). -/
lemma filtration_representation_quotient {δ : Ordinal.{u + 1}}
    {I : Ordinal.{u + 1} → ClosedIdeal A} (hI : IsHomogeneousFiltration δ I)
    (t : Spectrum A) :
    ∃ α < δ, ∃ q : Spectrum (successiveQuotient I α),
      (relativeQuotientHullHomeomorph (I α) (I (α + 1)) q).1 = t ∧
        dimensionWeight (successiveQuotient I α) q = dimensionWeight A t := by
  obtain ⟨α, hle, hnonzero, hbefore⟩ := filtration_first_nonvanishing_stage hI t
  have hlt : α < α + 1 := by
    simpa only [Order.succ_eq_add_one] using Order.lt_succ α
  let e := relativeQuotientHullHomeomorph (I α) (I (α + 1))
  let s : {t : Spectrum A // t ∈ Helpers.dualIdealOpen (I (α + 1)).1 ∧
      t ∈ Helpers.dualIdealHull (I α).1} := ⟨t, hnonzero, hbefore α hlt⟩
  refine ⟨α, hlt.trans_le hle, e.symm s, ?_, ?_⟩
  · exact congrArg Subtype.val (e.apply_symm_apply s)
  · change Helpers.representationDimension (e.symm s) =
      Helpers.representationDimension t
    have hd := representationDimension_relativeQuotientHullHomeomorph
      (I α) (I (α + 1)) (e.symm s)
    change Helpers.representationDimension (e (e.symm s)).1 =
      Helpers.representationDimension (e.symm s) at hd
    rw [e.apply_symm_apply] at hd
    exact hd.symm

-- @node: finiteWeight_of_filtration_quotients
/-- If [the ideals form a homogeneous filtration of length δ](hyp:hI) and [every
irreducible representation of each successive quotient before δ is finite-dimensional](hyp:hfinite),
then [every irreducible representation of the ambient algebra is finite-dimensional](goal). -/
lemma finiteWeight_of_filtration_quotients {δ : Ordinal.{u + 1}}
    {I : Ordinal.{u + 1} → ClosedIdeal A} (hI : IsHomogeneousFiltration δ I)
    (hfinite : ∀ α < δ, FiniteWeight (dimensionWeight (successiveQuotient I α))) :
    FiniteWeight (dimensionWeight A) := by
  intro t
  obtain ⟨α, hα, q, _, hdimension⟩ := filtration_representation_quotient hI t
  rw [← hdimension]
  exact hfinite α hα q

-- @node: finiteWeight_of_homogeneousFiltration
/-- If [the algebra has a homogeneous ideal filtration](hyp:hI), then [all its
irreducible representations are finite-dimensional](goal). -/
lemma finiteWeight_of_homogeneousFiltration {δ : Ordinal.{u + 1}}
    {I : Ordinal.{u + 1} → ClosedIdeal A} (hI : IsHomogeneousFiltration δ I) :
    FiniteWeight (dimensionWeight A) := by
  apply finiteWeight_of_filtration_quotients hI
  intro α hα
  exact finiteWeight_of_homogeneousDecomposition (hI.2.2.2.2 α hα)

-- @node: filtration_limit_open
/-- For [a homogeneous ideal filtration of length δ](hyp:hI), if [λ is at most δ](hyp:hle)
and [λ is a limit ordinal](hyp:hlam), then [the open spectrum associated with the ideal
at λ is the union of the open spectra associated with all earlier ideals](goal). -/
lemma filtration_limit_open {δ : Ordinal.{u + 1}}
    {I : Ordinal.{u + 1} → ClosedIdeal A} (hI : IsHomogeneousFiltration δ I)
    {lam : Ordinal.{u + 1}} (hle : lam ≤ δ) (hlam : Order.IsSuccLimit lam) :
    idealOpenSet (I lam).1 = ⋃ α < lam, idealOpenSet (I α).1 := by
  classical
  ext t
  constructor
  · intro ht
    by_contra hnone
    apply ht
    apply filtration_limit_kernel hI hle hlam t
    intro α hα
    by_contra hnonzero
    exact hnone (Set.mem_iUnion₂.mpr ⟨α, hα, hnonzero⟩)
  · intro ht hkill
    obtain ⟨α, hα, htα⟩ := Set.mem_iUnion₂.mp ht
    apply htα
    intro a ha
    exact hkill (hI.1 α lam hα.le hle ha)

-- @node: filtration_derivative_avoids_open
/-- For [a homogeneous ideal filtration of length δ](hyp:hI), suppose [each new open
spectral layer lies where representation dimension is locally constant on the complement
of the preceding open spectrum](hyp:hlayers). If [α is at most δ](hyp:hα), then [the
α-th dimension derivative is disjoint from the open spectrum of the ideal at α](goal). -/
lemma filtration_derivative_avoids_open {δ : Ordinal.{u + 1}}
    {I : Ordinal.{u + 1} → ClosedIdeal A} (hI : IsHomogeneousFiltration δ I)
    (hlayers : ∀ α < δ,
      idealOpenSet (I (α + 1)).1 ∩ (idealOpenSet (I α).1)ᶜ ⊆
        localConstancyLocus (dimensionWeight A) (idealOpenSet (I α).1)ᶜ)
    (α : Ordinal.{u + 1}) (hα : α ≤ δ) :
    weightDerivative (dimensionWeight A) α ⊆ (idealOpenSet (I α).1)ᶜ := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro t _ ht
    apply ht
    rw [hI.2.1, TwoSidedIdeal.coe_bot]
    intro a ha
    have ha0 : a = 0 := Set.mem_singleton_iff.mp ha
    subst a
    induction t using Quotient.inductionOn with
    | h π => change π.ρ 0 = 0; simp
  | add_one α ih =>
    have hlt : α < α + 1 := by
      simpa only [Order.succ_eq_add_one] using Order.lt_succ α
    have hprev := ih (hlt.le.trans hα)
    rw [weightDerivative_succ]
    intro t ht htopen
    have hloc := hlayers α (hlt.trans_le hα) ⟨htopen, hprev ht.1⟩
    apply ht.2
    exact localConstancyLocus_pullback (dimensionWeight A) id continuous_id
      hprev ht.1 hloc
  | limit lam hlam ih =>
    rw [weightDerivative_limit _ _ hlam, filtration_limit_open hI hα hlam]
    intro t ht hopen
    obtain ⟨β, hβ, htβ⟩ := Set.mem_iUnion₂.mp hopen
    exact ih β hβ (hβ.le.trans hα) (Set.mem_iInter.mp ht ⟨β, hβ⟩) htβ

-- @node: pedersenLength_le_filtration_of_local_layers
/-- If [the ideals form a homogeneous filtration of length δ](hyp:hI) and [each new
open spectral layer lies where representation dimension is locally constant on the
complement of the preceding open spectrum](hyp:hlayers), then [the algebra's Pedersen
length is at most δ](goal). -/
lemma pedersenLength_le_filtration_of_local_layers {δ : Ordinal.{u + 1}}
    {I : Ordinal.{u + 1} → ClosedIdeal A} (hI : IsHomogeneousFiltration δ I)
    (hlayers : ∀ α < δ,
      idealOpenSet (I (α + 1)).1 ∩ (idealOpenSet (I α).1)ᶜ ⊆
        localConstancyLocus (dimensionWeight A) (idealOpenSet (I α).1)ᶜ) :
    pedersenLength A ≤ δ := by
  have havoid := filtration_derivative_avoids_open hI hlayers δ le_rfl
  have hempty : weightDerivative (dimensionWeight A) δ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    apply havoid ht
    rw [hI.2.2.1]
    refine Quotient.inductionOn t ?_
    intro π hkill
    obtain ⟨a, ha⟩ := π.exists_nonzero_action
    exact ha (hkill (TwoSidedIdeal.mem_top A))
  apply csInf_le'
  change weightDerivative
    (fun t : Function.support (dimensionWeight A) ↦ dimensionWeight A t.1) δ = ∅
  have hsupp : Function.support (dimensionWeight A) = Set.univ := by
    ext t
    exact iff_of_true (ne_of_gt (dimensionWeight_pos t)) (Set.mem_univ t)
  rw [weightDerivative_open_preimage (dimensionWeight A) _ (hsupp ▸ isOpen_univ),
    hempty]
  exact Set.preimage_empty

-- @node: relativeQuotient_localConstancyLocus
/-- If [representation dimension is locally constant on the relative quotient of J
by I](hyp:hloc), then [every point of the open spectrum of J outside the open spectrum
of I lies where ambient representation dimension is locally constant on the complement
of the open spectrum of I](goal). -/
lemma relativeQuotient_localConstancyLocus (I J : ClosedIdeal A)
    (hloc : IsLocallyConstant (dimensionWeight
      (Helpers.ClosedIdealQuotient (relativeIdeal I J) (relativeIdeal_isClosed I J)))) :
    idealOpenSet J.1 ∩ (idealOpenSet I.1)ᶜ ⊆
      localConstancyLocus (dimensionWeight A) (idealOpenSet I.1)ᶜ := by
  classical
  let L : Set (Spectrum A) :=
    {t | t ∈ Helpers.dualIdealOpen J.1 ∧ t ∈ Helpers.dualIdealHull I.1}
  let e := relativeQuotientHullHomeomorph I J
  have hweight : (fun s : L ↦ dimensionWeight A s.1) =
      dimensionWeight (Helpers.ClosedIdealQuotient (relativeIdeal I J)
        (relativeIdeal_isClosed I J)) ∘ e.symm := by
    funext s
    have hd := representationDimension_relativeQuotientHullHomeomorph I J (e.symm s)
    change dimensionWeight A (e (e.symm s)).1 = _ at hd
    rw [e.apply_symm_apply] at hd
    exact hd
  have hL : IsLocallyConstant (fun s : L ↦ dimensionWeight A s.1) := by
    rw [hweight]
    exact hloc.comp_continuous e.symm.continuous
  intro x hx
  have hxL : x ∈ L := ⟨hx.1, by
    have hkill := hx.2
    change ¬ ¬ _ at hkill
    exact not_not.mp hkill⟩
  obtain ⟨V, hV, hfiber⟩ := isOpen_induced_iff.mp
    (hL.isOpen_fiber (dimensionWeight A x))
  have hxV : x ∈ V := by
    change (⟨x, hxL⟩ : L) ∈ Subtype.val ⁻¹' V
    rw [hfiber]
    rfl
  apply (localConstancyLocus_iff _ _ _).mpr
  refine ⟨hx.2, V ∩ idealOpenSet J.1,
    hV.inter (idealOpenSet_isOpen J.1), ⟨hxV, hx.1⟩, ?_⟩
  intro y hy
  have hyL : y ∈ L := ⟨hy.1.2, by
    have hkill := hy.2
    change ¬ ¬ _ at hkill
    exact not_not.mp hkill⟩
  have hyV : (⟨y, hyL⟩ : L) ∈ Subtype.val ⁻¹' V := hy.1.1
  rw [hfiber] at hyV
  exact hyV

-- @node: pedersenLength_le_filtration_of_locallyConstant_quotients
/-- If [the ideals form a homogeneous filtration of length δ](hyp:hI) and [representation
dimension is locally constant on every successive quotient before δ](hyp:hloc), then
[the ambient algebra's Pedersen length is at most δ](goal). -/
lemma pedersenLength_le_filtration_of_locallyConstant_quotients
    {δ : Ordinal.{u + 1}} {I : Ordinal.{u + 1} → ClosedIdeal A}
    (hI : IsHomogeneousFiltration δ I)
    (hloc : ∀ α < δ, IsLocallyConstant (dimensionWeight (successiveQuotient I α))) :
    pedersenLength A ≤ δ := by
  apply pedersenLength_le_filtration_of_local_layers hI
  intro α hα
  exact relativeQuotient_localConstancyLocus (I α) (I (α + 1)) (hloc α hα)

-- @node: pedersenLength_le_homogeneousFiltration
/-- If [the algebra has a homogeneous ideal filtration of length δ](hyp:hI), then
[its Pedersen length is at most δ](goal). -/
lemma pedersenLength_le_homogeneousFiltration {δ : Ordinal.{u + 1}}
    {I : Ordinal.{u + 1} → ClosedIdeal A} (hI : IsHomogeneousFiltration δ I) :
    pedersenLength A ≤ δ := by
  apply pedersenLength_le_filtration_of_locallyConstant_quotients hI
  intro α hα
  exact locallyConstant_dimensionWeight_of_homogeneousDecomposition (hI.2.2.2.2 α hα)

-- @node: thm:preliminary
/-- If [the algebra is separable](hyp:hSep), [its representations are nondegenerate](hyp:hRep),
[it has a countable dense subset](hyp:hA), and [the Archbold–Somerset
trace estimate holds](hyp:h_trace_of_gate), then [the algebra is preliminary exactly when
it admits a countable homogeneous ideal filtration; when it is preliminary, its Pedersen
length and rank are countable, and its canonical Pedersen filtration has the least length
among all countable homogeneous ideal filtrations](goal). -/
theorem preliminary_iff_filtration
    (hSep : Separability A) (hRep : RepresentationsNondegenerate A)
    (hA : PreliminaryDomain A)
    (h_trace_of_gate : ArchboldSomersetTraceEstimate.{u, u + 1}) :
    (IsPreliminary A ↔ ∃ δ < omegaOne,
      ∃ I : Ordinal.{u + 1} → ClosedIdeal A, IsHomogeneousFiltration δ I) ∧
    (IsPreliminary A → pedersenLength A < omegaOne ∧ pedersenRank A < omegaOne ∧
      IsHomogeneousFiltration (pedersenLength A) (canonicalPedersenIdeal (A := A)) ∧
      IsLeast {δ : Ordinal.{u + 1} | δ < omegaOne ∧
        ∃ I : Ordinal.{u + 1} → ClosedIdeal A, IsHomogeneousFiltration δ I}
        (pedersenLength A)) := by
  have hforward := preliminary_has_countable_canonical_filtration hSep hRep
    (htrace := h_trace_of_gate)
  suffices hremaining :
      (∀ δ < omegaOne, ∀ I : Ordinal.{u + 1} → ClosedIdeal A,
        IsHomogeneousFiltration δ I → IsTypeI A) ∧
      (IsPreliminary A →
        IsLeast {δ : Ordinal.{u + 1} | δ < omegaOne ∧
          ∃ I : Ordinal.{u + 1} → ClosedIdeal A, IsHomogeneousFiltration δ I}
          (pedersenLength A)) by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro hp
      exact ⟨pedersenLength A, (hforward hp).1,
        canonicalPedersenIdeal (A := A), (hforward hp).2⟩
    · rintro ⟨δ, hδ, I, hI⟩
      exact ⟨hremaining.1 δ hδ I hI, finiteWeight_of_homogeneousFiltration hI⟩
    · intro hp
      exact ⟨(hforward hp).1, pedersenRank_lt_omegaOne hSep hp h_trace_of_gate,
        (hforward hp).2, hremaining.2 hp⟩
  refine ⟨?_, ?_⟩
  · intro δ _ I hI
    exact isTypeI_of_finiteWeight (finiteWeight_of_homogeneousFiltration hI)
  · intro hp
    refine ⟨⟨(hforward hp).1, canonicalPedersenIdeal (A := A), (hforward hp).2⟩, ?_⟩
    rintro δ ⟨_, I, hI⟩
    exact pedersenLength_le_homogeneousFiltration hI

end Papers.LiminaryCharacterization20261113


