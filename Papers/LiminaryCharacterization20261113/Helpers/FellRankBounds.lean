module

public import Papers.LiminaryCharacterization20261113.Helpers.Sections
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.SetTheory.Cardinal.Ordinal

/-! # Section witnesses, Fell-rank bounds, and the liminary characterization

The preliminary inequalities use strict positivity and rank neighborhoods.
Local sections give compact hereditary images and countable Fell rank; the global
ordinal bound comes from a countable subcover by open Fell sublevels.
-/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Helpers
open scoped CStarAlgebra

variable {A : Type u} [NonUnitalCStarAlgebra A]

-- @node: pointFellRank_le_sectionRank
/-- If [A is type I](hyp:hA) and [a is positive with positive finite represented rank
throughout an open neighborhood U of t](hyp:hs), then [the Fell rank at t is at most
the rank of this section on U](goal). -/
lemma pointFellRank_le_sectionRank (hA : IsTypeI A) {t : Spectrum A}
    {U : Set (Spectrum A)} {a : A} (hs : LocalSection A t U a) :
    pointFellRank hA t ≤ (sectionRank U a : WithTop Ordinal.{u + 1}) := by
  exact iInf_le_of_le U (iInf_le_of_le a (iInf_le_of_le hs le_rfl))
-- @node: pointFellRank_le_iff_section
/-- For [a type I algebra A](hyp:hA), [the Fell rank at t is at most the ordinal γ if and
only if some positive element has positive finite represented rank on an open neighborhood
of t and the rank of that section is at most γ](goal). -/
lemma pointFellRank_le_iff_section (hA : IsTypeI A) (t : Spectrum A)
    (γ : Ordinal.{u + 1}) :
    pointFellRank hA t ≤ (γ : WithTop Ordinal) ↔
      ∃ U a, LocalSection A t U a ∧ sectionRank U a ≤ γ := by
  classical
  constructor
  · intro h
    by_contra hn
    have hsucc : ((γ + 1 : Ordinal) : WithTop Ordinal) ≤ pointFellRank hA t := by
      refine le_iInf fun U ↦ le_iInf fun a ↦ le_iInf fun hs ↦ ?_
      apply WithTop.coe_le_coe.mpr
      apply Order.add_one_le_of_lt
      exact lt_of_not_ge (fun hr ↦ hn ⟨U, a, hs, hr⟩)
    have hbad : γ + 1 ≤ γ := WithTop.coe_le_coe.mp (hsucc.trans h)
    exact (not_le_of_gt (lt_add_one γ)) hbad
  · rintro ⟨U, a, hs, hr⟩
    exact (pointFellRank_le_sectionRank hA hs).trans (WithTop.coe_le_coe.mpr hr)
-- Openness of an ordinal sublevel does not require a countability bound.
/-- For [a type I algebra A](hyp:hA), [the points whose Fell rank is at most a given
ordinal γ form an open set](goal). -/
lemma pointFellRank_sublevel_isOpen (hA : IsTypeI A) (γ : Ordinal.{u + 1}) :
    IsOpen {t : Spectrum A | pointFellRank hA t ≤ (γ : WithTop Ordinal)} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro t ht
  obtain ⟨U, a, hs, hr⟩ := (pointFellRank_le_iff_section hA t γ).mp ht
  refine ⟨U, ?_, hs.neighborhood.1, hs.neighborhood.2⟩
  intro s hsU
  exact (pointFellRank_le_iff_section hA s γ).mpr
    ⟨U, a, ⟨⟨hs.neighborhood.1, hsU⟩, hs.positive, hs.finiteSupport⟩, hr⟩

-- @node: fellLevelSet_isOpen
/-- If [A is type I](hyp:hA) and [γ is a countable ordinal](hyp:hγ), then [the Fell
level set consisting of points with Fell rank at most γ is open](goal). -/
lemma fellLevelSet_isOpen (hA : IsTypeI A) (γ : Ordinal.{u + 1})
    (hγ : γ < omegaOne) : IsOpen (fellLevelSet hA γ hγ) :=
  pointFellRank_sublevel_isOpen hA γ

-- @node: preliminary_fell_rank_bounds
/-- If [A is separable](hyp:hSep) and [A is type I with finite-dimensional irreducible
representations](hyp:hA), then [each point's Fell rank is at most its Pedersen rank, and the
algebra's Fell rank is at most its Pedersen rank](goal). -/
lemma preliminary_fell_rank_bounds (hSep : Separability A) (hA : IsPreliminary A) :
    (∀ t : Spectrum A, pointFellRank hA.1 t ≤ (pointPedersenRank t : WithTop Ordinal)) ∧
      fellRank hA.1 ≤ (pedersenRank A : WithTop Ordinal) := by
  obtain ⟨h, hh⟩ := blackadar_separable_strictly_positive_exists hSep
  have heq := elementWeight_eq_dimensionWeight_of_strictlyPositive hh
  have hw := dimensionWeight_isWeight_of_separable hSep
  have : T1Space (Spectrum A) := spectrum_t1_of_finite_dimensionWeight hw hA.2
  have hX : PreliminarySpace (Spectrum A) (dimensionWeight A) :=
    ⟨hw.toSecondCountableTopology, spectrum_locallyCompact,
      spectrum_fellHereditarilyBaire (A := A),
      (show T0Space (Spectrum A) from inferInstance), hw.domain, hw.inequality,
      hA.2, dimensionWeight_pos⟩
  have hp (t : Spectrum A) : pointFellRank hA.1 t ≤
      (pointPedersenRank t : WithTop Ordinal) := by
    obtain ⟨U, hU, ht, hr⟩ := exists_open_rank_eq_pointRank (dimensionWeight A) hX t
    have hs : LocalSection A t U h :=
      ⟨⟨hU, ht⟩, hh.1, fun s _ ↦ by
        rw [heq]
        exact ⟨dimensionWeight_pos s, lt_top_iff_ne_top.mpr (hA.2 s)⟩⟩
    have hrank : sectionRank U h = pointPedersenRank t := by
      unfold sectionRank
      rw [heq]
      exact hr
    exact hrank ▸ pointFellRank_le_sectionRank hA.1 hs
  refine ⟨hp, iSup_le fun t ↦ (hp t).trans ?_⟩
  apply WithTop.coe_le_coe.mpr
  rw [pedersenRank_eq_iSup_pointPedersenRank]
  exact Ordinal.le_iSup (fun s : Spectrum A ↦ pointPedersenRank s) t

-- @node: spaceRank_lt_omegaOne_of_preliminary
/-- If [X with weight w is a preliminary space, meaning it is second countable, locally
compact, hereditarily Baire and T0, with a finite positive weight satisfying the weight
domain and limit inequalities](hyp:hX), then [its weighted space rank is a countable
ordinal](goal). -/
lemma spaceRank_lt_omegaOne_of_preliminary {X : Type u} [TopologicalSpace X]
    (w : X → ℕ∞) (hX : PreliminarySpace X w) : spaceRank w < omegaOne := by
  obtain ⟨α, hα, hderiv⟩ := (derivative_exhausts w hX).1
  have hbound : spaceRank w ≤ omegaMul α := by
    rw [spaceRank_eq_iSup_of_positive w hX.positive]
    apply Ordinal.iSup_le
    intro x
    obtain ⟨β, hβ, hxβ⟩ := exists_stratum_of_notMem_derivative w α x (by simp [hderiv])
    rw [pointRank, pointOrder_eq_of_mem_stratum w hxβ]
    have hstep : omegaMul β + ((w x).toNat : Ordinal.{u}) < omegaMul (β + 1) := by
      unfold omegaMul
      rw [mul_add, mul_one]
      exact add_lt_add_right (Ordinal.natCast_lt_omega0 _) _
    exact hstep.le.trans (mul_le_mul_right (Order.add_one_le_of_lt hβ) _)
  apply hbound.trans_lt
  have hω : Ordinal.omega0 < omegaOne := by
    change Ordinal.omega0 < (Cardinal.aleph 1).ord
    rw [Cardinal.lt_ord, Ordinal.card_omega0]
    exact Cardinal.aleph0_lt_aleph_one
  exact Ordinal.isPrincipal_mul_ord (Cardinal.aleph0_le_aleph 1) hω hα

-- @node: sectionRank_lt_omegaOne
/-- If [A is separable](hyp:hSep), [A is type I](hyp:hA), and [a is positive with positive finite
represented rank on an open neighborhood U of t](hyp:hs), then [the section rank of a on U is
countable](goal). -/
lemma sectionRank_lt_omegaOne (hSep : Separability A)
    (hA : IsTypeI A) {t : Spectrum A} {U : Set (Spectrum A)} {a : A}
    (hs : LocalSection A t U a) :
    sectionRank U a < omegaOne := by
  obtain ⟨hB, e, _, he, _⟩ := hereditary_section hSep hA hs
  let B := sectionHereditaryAlgebra U a
  have : TopologicalSpace.SeparableSpace A := hSep
  have : SecondCountableTopology A := inferInstance
  have hSepB : Separability B :=
    (inferInstance : TopologicalSpace.SeparableSpace B)
  have hw := dimensionWeight_isWeight_of_separable hSepB
  have : T1Space (Spectrum B) := spectrum_t1_of_finite_dimensionWeight hw hB.2
  have hX : PreliminarySpace (Spectrum B) (dimensionWeight B) :=
    ⟨hw.toSecondCountableTopology, spectrum_locallyCompact,
      spectrum_fellHereditarilyBaire (A := B),
      (show T0Space (Spectrum B) from inferInstance), hw.domain, hw.inequality,
      hB.2, dimensionWeight_pos⟩
  obtain ⟨α, _, hα⟩ := (derivative_exhausts (dimensionWeight B) hX).1
  have heq : (fun s : U ↦ elementWeight a s.1) = dimensionWeight B ∘ e.symm := by
    funext s
    simpa using (he (e.symm s)).symm
  have hr := (global_invariants_continuous_pullback_le (dimensionWeight B)
    e.symm e.symm.continuous ⟨α, hα⟩).2
  change spaceRank (fun s : U ↦ elementWeight a s.1) < omegaOne
  rw [heq]
  exact hr.trans_lt (spaceRank_lt_omegaOne_of_preliminary (dimensionWeight B) hX)

-- @node: localSections_iff_fellRank_countable
/-- If [A is separable](hyp:hSep) and [A is type I](hyp:hA), then [every spectral point admits a
positive element of positive finite represented rank on an open neighborhood if and only if the Fell
rank of A is less than the first uncountable ordinal](goal). -/
lemma localSections_iff_fellRank_countable
    (hSep : Separability A) (hA : IsTypeI A) :
    (∀ t : Spectrum A, ∃ U a, LocalSection A t U a) ↔
      fellRank hA < (omegaOne : WithTop Ordinal.{u + 1}) := by
  classical
  constructor
  · intro hlocal
    have : SecondCountableTopology (Spectrum A) := spectrum_secondCountable_of_separable hSep
    let D := {γ : Ordinal.{u + 1} // γ < omegaOne}
    have hcover : (Set.univ : Set (Spectrum A)) ⊆ ⋃ γ : D, fellLevelSet hA γ.1 γ.2 := by
      intro t _
      obtain ⟨U, a, hs⟩ := hlocal t
      exact Set.mem_iUnion.mpr ⟨⟨sectionRank U a,
        sectionRank_lt_omegaOne hSep hA hs⟩,
        pointFellRank_le_sectionRank hA hs⟩
    obtain ⟨C, hC, hcov⟩ := isLindelof_univ.elim_countable_subcover
      (fun γ : D ↦ fellLevelSet hA γ.1 γ.2) (fun γ ↦ fellLevelSet_isOpen hA γ.1 γ.2) hcover
    have : Countable C := hC.to_subtype
    let γ : Ordinal.{u + 1} := ⨆ δ : C, δ.1.1
    have hγ : γ < omegaOne := by
      change (⨆ δ : C, δ.1.1) < (Cardinal.aleph 1).ord
      simpa only [Cardinal.ord_aleph] using
        (Ordinal.iSup_lt_omega_one (fun δ : C ↦ by
          simpa only [omegaOne, Cardinal.ord_aleph] using δ.1.2))
    have hbound : fellRank hA ≤ (γ : WithTop Ordinal) := by
      apply iSup_le
      intro t
      obtain ⟨δ, hδC, htδ⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ t))
      exact htδ.trans (WithTop.coe_le_coe.mpr
        (Ordinal.le_iSup (fun ε : C ↦ ε.1.1) ⟨δ, hδC⟩))
    exact hbound.trans_lt (WithTop.coe_lt_coe.mpr hγ)
  · intro h t
    have ht : pointFellRank hA t ≤ (omegaOne : WithTop Ordinal) :=
      (le_iSup (fun s : Spectrum A ↦ pointFellRank hA s) t).trans h.le
    obtain ⟨U, a, hs, _⟩ := (pointFellRank_le_iff_section hA t omegaOne).mp ht
    exact ⟨U, a, hs⟩

-- @node: isCompactOperator_of_finite_closedRangeDimension
/-- If [the closure of the range of a bounded linear operator T on a complex Hilbert
space is finite dimensional](hyp:hf), then [T is a compact operator](goal). -/
lemma isCompactOperator_of_finite_closedRangeDimension
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H)
    (hf : hilbertDimension (LinearMap.range T.toLinearMap).topologicalClosure < ⊤) :
    IsCompactOperator T := by
  let V := (LinearMap.range T.toLinearMap).topologicalClosure
  have : FiniteDimensional ℂ V := by
    by_contra hn
    exact hf.ne (by simp [hilbertDimension, V, hn])
  let f : H →L[ℂ] V := T.codRestrict V (fun x ↦ Submodule.le_topologicalClosure _ ⟨x, rfl⟩)
  exact (isCompactOperator_of_locallyCompactSpace_rng V.subtypeL).comp_clm f

-- @node: localSections_isLiminary
/-- If [A is separable](hyp:hSep), [A is type I](hyp:hA), and [every spectral point admits a
positive element of positive finite represented rank on an open neighborhood](hyp:hlocal), then [A
is liminary: every element acts as a compact operator in every irreducible representation](goal). -/
lemma localSections_isLiminary (hSep : Separability A) (hA : IsTypeI A)
    (hlocal : ∀ t : Spectrum A, ∃ U a, LocalSection A t U a) : IsLiminary A := by
  classical
  let J : TwoSidedIdeal A := TwoSidedIdeal.mk'
    {a | ∀ π : HilbertRepresentation.{u, u} A, IsCompactOperator (π.ρ a)}
    (by intro π; simpa using (isCompactOperator_zero : IsCompactOperator (0 : π.H →L[ℂ] π.H)))
    (by intro a b ha hb π; convert (ha π).add (hb π) using 1 <;> first | rfl | (ext x; simp))
    (by intro a ha π; convert (ha π).neg using 1 <;> first | rfl | (ext x; simp))
    (by intro a b hb π; convert (hb π).clm_comp (π.ρ a) using 1 <;> first | rfl | (ext x; simp [mul_apply_eq_comp]))
    (by intro a b ha π; convert (ha π).comp_clm (π.ρ b) using 1 <;> first | rfl | (ext x; simp [mul_apply_eq_comp]))
  have hJclosed : IsClosed (J : Set A) := by
    have hset : (J : Set A) = ⋂ π : HilbertRepresentation.{u, u} A,
        π.ρ ⁻¹' {T : π.H →L[ℂ] π.H | IsCompactOperator T} := by
      ext a
      simp [J]
    rw [hset]
    apply isClosed_iInter
    intro π
    have hcont : Continuous π.ρ := by
      fun_prop
    exact isClosed_setOfPred_isCompactOperator.preimage hcont
  have hJopen : idealOpenSet J = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨U, a, hs⟩ := hlocal t
    obtain ⟨_, e, _, _, hbweight⟩ := hereditary_section hSep hA hs
    have : TopologicalSpace.SeparableSpace A := hSep
    have : SecondCountableTopology A := inferInstance
    have hSepB : Separability (sectionHereditaryAlgebra U a) :=
      (inferInstance : TopologicalSpace.SeparableSpace (sectionHereditaryAlgebra U a))
    obtain ⟨b, hb⟩ := blackadar_separable_strictly_positive_exists hSepB
    have hbJ : (b : A) ∈ J := by
      change (b : A) ∈ TwoSidedIdeal.mk' _ _ _ _ _ _
      rw [TwoSidedIdeal.mem_mk']
      intro π
      apply isCompactOperator_of_finite_closedRangeDimension
      exact sectionHereditaryAlgebra_elementWeight_lt_top hs b (Quotient.mk _ π)
    have hbpos : 0 < elementWeight (b : A) t := by
      rw [(hbweight b hb).1 t hs.neighborhood.2]
      exact (hs.finiteSupport t hs.neighborhood.2).1
    change ¬ (J : Set A) ⊆ algebraKernel t
    intro hsubset
    exact hbpos.ne' ((elementWeight_eq_zero_iff_mem_algebraKernel (b : A) t).mpr
      (hsubset hbJ))
  let topIdeal : ClosedIdeal A := ⟨⊤, by simp⟩
  have htopOpen : idealOpenSet (⊤ : TwoSidedIdeal A) = Set.univ := by
    have hid : idealOfSet (Set.univ : Set (Spectrum A)) = ⊤ := by simp [idealOfSet]
    rw [← hid]
    exact idealOpenSet_idealOfSet_eq isOpen_univ
  have htop : (⟨J, hJclosed⟩ : ClosedIdeal A) = topIdeal := by
    apply closedIdeal_eq_of_idealOpenSet_eq
    exact hJopen.trans htopOpen.symm
  have hJtop : J = ⊤ := congrArg (fun I : ClosedIdeal A ↦ I.1) htop
  intro π a
  have ha : a ∈ J := hJtop ▸ TwoSidedIdeal.mem_top A
  have hac : ∀ π : HilbertRepresentation.{u, u} A, IsCompactOperator (π.ρ a) := by
    simpa only [J, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] using ha
  exact hac π

/-- If [a is a local section at t on U](hyp:hs), then [its section rank on U is at least
one](goal). -/
-- @node: one_le_sectionRank
lemma one_le_sectionRank {t : Spectrum A} {U : Set (Spectrum A)} {a : A}
    (hs : LocalSection A t U a) :
    1 ≤ sectionRank U a := by
  let w : U → ℕ∞ := fun s ↦ elementWeight a s.1
  let s : U := ⟨t, hs.neighborhood.2⟩
  have hpos : ∀ s : U, 0 < w s := fun s ↦ (hs.finiteSupport s.1 s.2).1
  have hn : 1 ≤ (w s).toNat := Nat.one_le_iff_ne_zero.mpr
    (ne_of_gt (ENat.toNat_pos (ne_of_gt (hpos s))
      (ne_of_lt (hs.finiteSupport t hs.neighborhood.2).2)))
  have hnat : (1 : Ordinal.{u + 1}) ≤ ((w s).toNat : Ordinal.{u + 1}) := by exact_mod_cast hn
  change 1 ≤ spaceRank w
  rw [spaceRank_eq_iSup_of_positive w hpos]
  exact (hnat.trans (show ((w s).toNat : Ordinal.{u + 1}) ≤ pointRank w s from
    le_add_left le_rfl)).trans (Ordinal.le_iSup.{u + 1, u + 1} (fun z : U ↦ pointRank w z) s)

/-- If [the algebra is type I](hyp:hA), then [its Fell point rank at every spectral point
t is at least one](goal). -/
-- @node: one_le_pointFellRank
lemma one_le_pointFellRank (hA : IsTypeI A) (t : Spectrum A) : 1 ≤ pointFellRank hA t := by
  refine le_iInf fun U ↦ le_iInf fun a ↦ le_iInf fun hs ↦ ?_
  exact WithTop.coe_le_coe.mpr (one_le_sectionRank hs)

end Papers.LiminaryCharacterization20261113
