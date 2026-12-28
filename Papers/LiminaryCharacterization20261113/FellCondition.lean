module

public import Papers.LiminaryCharacterization20261113.Helpers.FellRankBounds
public import Papers.LiminaryCharacterization20261113.Helpers.PedersenLengthOne
public import Papers.LiminaryCharacterization20261113.Helpers.SpectrumNorms
public import Papers.LiminaryCharacterization20261113.Helpers.WeightedComplements
public import Papers.LiminaryCharacterization20261113.Helpers.WeightedRankOne
public import Papers.LiminaryCharacterization20261113.T6

/-! # Fell's condition and the extended Pedersen invariants

A C*-algebra satisfies Fell's condition when every point of its spectrum has a neighbourhood on
which one positive element is represented by rank-one projections. For type I algebras this says
that the Fell rank is at most one, and for nonzero type I algebras that it is equal to one.

The Pedersen length and rank are also extended to all type I algebras with the value infinity
when some irreducible representation is infinite-dimensional. For a separable type I algebra each
extended invariant is countable exactly when the algebra is preliminary.
-/

@[expose] public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Filter Helpers Topology
open scoped CStarAlgebra InnerProductSpace

section RankOneOperators

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- [A self-adjoint operator](hyp:hT) [with one-dimensional range](hyp:hr) [has square equal to a
real multiple of itself, and the absolute value of the factor is its norm](goal). -/
lemma exists_mul_self_eq_smul_of_finrank_range_eq_one {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hr : Module.finrank ℂ (LinearMap.range T.toLinearMap) = 1) :
    ∃ c : ℝ, c ≠ 0 ∧ |c| = ‖T‖ ∧ T * T = (c : ℂ) • T := by
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp hr
  have hv0' : (v : H) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  obtain ⟨c, hc⟩ := hv ⟨T v, LinearMap.mem_range_self T.toLinearMap (v : H)⟩
  have hTv : T v = c • (v : H) := (congrArg Subtype.val hc).symm
  have hreal : (starRingEnd ℂ) c = c := by
    have h1 : ⟪T (v : H), (v : H)⟫_ℂ = ⟪(v : H), T (v : H)⟫_ℂ :=
      hT.isSymmetric (v : H) (v : H)
    rw [hTv, inner_smul_left, inner_smul_right] at h1
    exact mul_right_cancel₀ (inner_self_ne_zero.mpr hv0') h1
  obtain ⟨r, rfl⟩ := Complex.conj_eq_iff_real.mp hreal
  have hsq : T * T = (r : ℂ) • T := by
    ext x
    obtain ⟨d, hd⟩ := hv ⟨T x, LinearMap.mem_range_self T.toLinearMap x⟩
    have hTx : T x = d • (v : H) := (congrArg Subtype.val hd).symm
    change T (T x) = (r : ℂ) • T x
    rw [hTx, map_smul, hTv, smul_comm]
  have hT0 : T ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := v.2
    exact hv0' hx.symm
  have hnorm : |r| = ‖T‖ := by
    have h1 : ‖T * T‖ = ‖T‖ * ‖T‖ := by
      have := CStarRing.norm_star_mul_self (x := T)
      rwa [hT.star_eq] at this
    rw [hsq, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h1
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hT0) h1
  refine ⟨r, fun h ↦ ?_, hnorm, hsq⟩
  rw [h, abs_zero] at hnorm
  exact hT0 (norm_eq_zero.mp hnorm.symm)

/-- Let [a self-adjoint operator](hyp:hT) have [one-dimensional range](hyp:hr), and let [a
continuous real function](hyp:hf) [vanish at zero](hyp:hf0) and [take the value one at the two
numbers whose absolute value is the norm of the operator](hyp:hf1). Then [the functional calculus
gives a projection of rank one](goal). -/
lemma isStarProjection_cfcₙ_of_finrank_range_eq_one {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hr : Module.finrank ℂ (LinearMap.range T.toLinearMap) = 1) {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : f 0 = 0) (hf1 : ∀ r, |r| = ‖T‖ → f r = 1) :
    IsStarProjection (cfcₙ f T) ∧
      Module.finrank ℂ (LinearMap.range (cfcₙ f T).toLinearMap) = 1 := by
  obtain ⟨c, hc0, hc, hsq⟩ := exists_mul_self_eq_smul_of_finrank_range_eq_one hT hr
  have hspec : ∀ r ∈ quasispectrum ℝ T, r = 0 ∨ r = c := by
    intro r hr
    have h1 : cfcₙ (fun s : ℝ ↦ s * s - c * s) T = 0 := by
      rw [cfcₙ_sub (fun s : ℝ ↦ s * s) (fun s : ℝ ↦ c * s) T (by fun_prop) (by simp)
        (by fun_prop) (by simp), cfcₙ_mul (fun s : ℝ ↦ s) (fun s : ℝ ↦ s) T (by fun_prop) rfl
        (by fun_prop) rfl, cfcₙ_const_mul c (fun s : ℝ ↦ s) T (by fun_prop) rfl, cfcₙ_id' ℝ T,
        hsq]
      exact sub_eq_zero.mpr (by ext x; simp)
    have h2 : r * r - c * r ∈ quasispectrum ℝ (cfcₙ (fun s : ℝ ↦ s * s - c * s) T) := by
      rw [cfcₙ_map_quasispectrum (fun s : ℝ ↦ s * s - c * s) T (by fun_prop) (by simp)]
      exact ⟨r, hr, rfl⟩
    rw [h1, CFC.quasispectrum_zero_eq] at h2
    have h3 : r * (r - c) = 0 := by linear_combination mem_singleton_iff.mp h2
    rcases mul_eq_zero.mp h3 with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have heq : cfcₙ f T = c⁻¹ • T := by
    have h1 : cfcₙ f T = cfcₙ (fun s : ℝ ↦ c⁻¹ * s) T := by
      refine cfcₙ_congr fun r hr ↦ ?_
      rcases hspec r hr with rfl | rfl
      · simp [hf0]
      · simp only [hf1 r hc, inv_mul_cancel₀ hc0]
    rw [h1, cfcₙ_const_mul c⁻¹ (fun s : ℝ ↦ s) T (by fun_prop) rfl, cfcₙ_id' ℝ T]
  refine ⟨⟨?_, cfcₙ_predicate f T⟩, ?_⟩
  · change cfcₙ f T * cfcₙ f T = cfcₙ f T
    rw [← cfcₙ_mul f f T hf.continuousOn hf0 hf.continuousOn hf0]
    refine cfcₙ_congr fun r hr ↦ ?_
    rcases hspec r hr with rfl | rfl
    · simp [hf0]
    · simp [hf1 r hc]
  · have hrange : LinearMap.range (cfcₙ f T).toLinearMap = LinearMap.range T.toLinearMap := by
      rw [heq]
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨c⁻¹ • x, by simp⟩
      · rintro ⟨x, rfl⟩
        exact ⟨c • x, by simp [smul_smul, inv_mul_cancel₀ hc0]⟩
    rw [hrange, hr]

omit [CompleteSpace H] in
/-- [An operator whose closed range has dimension one has one-dimensional range](goal), and
conversely. -/
lemma hilbertDimension_closedRange_eq_one_iff (T : H →L[ℂ] H) :
    hilbertDimension (LinearMap.range T.toLinearMap).topologicalClosure = 1 ↔
      Module.finrank ℂ (LinearMap.range T.toLinearMap) = 1 := by
  classical
  constructor
  · intro h
    have hfd : FiniteDimensional ℂ (LinearMap.range T.toLinearMap).topologicalClosure := by
      by_contra hn
      rw [hilbertDimension, if_neg hn] at h
      exact ENat.top_ne_one h
    have hfd' : FiniteDimensional ℂ (LinearMap.range T.toLinearMap) :=
      Submodule.finiteDimensional_of_le (Submodule.le_topologicalClosure _)
    have hcl : (LinearMap.range T.toLinearMap).topologicalClosure =
        LinearMap.range T.toLinearMap :=
      (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq
    rw [hcl, hilbertDimension, if_pos hfd'] at h
    exact_mod_cast h
  · intro h
    have hfd' : FiniteDimensional ℂ (LinearMap.range T.toLinearMap) :=
      Module.finite_of_finrank_pos (h ▸ one_pos)
    have hcl : (LinearMap.range T.toLinearMap).topologicalClosure =
        LinearMap.range T.toLinearMap :=
      (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq
    rw [hcl, hilbertDimension, if_pos hfd', h]
    rfl

end RankOneOperators

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- [Unitarily equivalent irreducible representations](hyp:h) [give every element the same
norm](goal). -/
lemma norm_rho_eq_of_mk_eq {π σ : HilbertRepresentation.{u, u} A}
    (h : (Quotient.mk _ π : Spectrum A) = Quotient.mk _ σ) (a : A) : ‖π.ρ a‖ = ‖σ.ρ a‖ := by
  have key (π σ : HilbertRepresentation.{u, u} A)
      (h : (Quotient.mk _ π : Spectrum A) = Quotient.mk _ σ) : ‖π.ρ a‖ ≤ ‖σ.ρ a‖ := by
    obtain ⟨U, hU⟩ := Quotient.exact h
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [← U.norm_map (π.ρ a x), hU, ← U.norm_map x]
    exact (σ.ρ a).le_opNorm _
  exact le_antisymm (key π σ h) (key σ π h.symm)

/-- [A complex C*-algebra](hyp:A) satisfies [Fell's condition](goal) if every point of its
spectrum has a neighbourhood and a positive element whose image in every irreducible
representation belonging to that neighbourhood is a projection of rank one. -/
-- @node: def:fell-condition
def FellCondition (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ t : Spectrum A, ∃ V ∈ 𝓝 t, ∃ p : A, Positive p ∧
    ∀ π : HilbertRepresentation.{u, u} A, Quotient.mk _ π ∈ V →
      IsStarProjection (π.ρ p) ∧ Module.finrank ℂ (LinearMap.range (π.ρ p).toLinearMap) = 1

/-- If [the weight is identically one](hyp:hw), then [the rank of the space is at most
one](goal). -/
lemma spaceRank_le_one_of_eq_one {X : Type u} [TopologicalSpace X] {w : X → ℕ∞}
    (hw : ∀ x, w x = 1) : spaceRank w ≤ 1 := by
  have h1 : weightDerivative w 1 = ∅ := by
    rw [← zero_add (1 : Ordinal.{u}), weightDerivative_succ, weightDerivative_zero]
    ext x
    simp [localConstancyLocus, hw]
  rw [spaceRank_eq_iSup_of_positive w fun x ↦ by rw [hw x]; exact one_pos]
  refine Ordinal.iSup_le fun x ↦ ?_
  obtain ⟨β, hβ, hxβ⟩ := exists_stratum_of_notMem_derivative w 1 x
    (by rw [h1]; exact notMem_empty x)
  rw [Order.lt_one_iff.mp hβ] at hxβ
  rw [pointRank, pointOrder_eq_of_mem_stratum w hxβ, hw x, omegaMul, mul_zero, zero_add]
  exact Nat.cast_one.le

/-- If [every weight is positive](hyp:hpos) and [finite](hyp:hfin), and [the rank of the space is
at most one](hyp:h), then [the weight is identically one](goal). -/
lemma eq_one_of_spaceRank_le_one {X : Type u} [TopologicalSpace X] {w : X → ℕ∞}
    (hpos : ∀ x, 0 < w x) (hfin : ∀ x, w x < ⊤) (h : spaceRank w ≤ 1) (x : X) : w x = 1 := by
  rw [spaceRank_eq_iSup_of_positive w hpos] at h
  have h1 : pointRank w x ≤ 1 := (Ordinal.le_iSup _ x).trans h
  have h2 : ((w x).toNat : Ordinal.{u}) ≤ 1 := le_trans le_add_self h1
  have h3 : (w x).toNat ≤ 1 := by exact_mod_cast h2
  have h4 : 0 < (w x).toNat := ENat.toNat_pos (ne_of_gt (hpos x)) (hfin x).ne
  rw [← ENat.natCast_toNat (hfin x).ne, le_antisymm h3 h4]
  rfl

/-- [A type I algebra](hyp:hA) [satisfies Fell's condition exactly when its Fell rank is at most
one](goal). -/
-- @node: rem:fell-condition
theorem fellCondition_iff_fellRank_le_one (hA : IsTypeI A) :
    FellCondition A ↔ fellRank hA ≤ (1 : Ordinal.{u + 1}) := by
  constructor
  · intro h
    refine iSup_le fun t ↦ ?_
    obtain ⟨V, hV, p, hp, hproj⟩ := h t
    obtain ⟨U, hUV, hU, htU⟩ := mem_nhds_iff.mp hV
    have hone : ∀ s ∈ U, elementWeight p s = 1 := by
      intro s hs
      induction s using Quotient.inductionOn with
      | h π => exact (hilbertDimension_closedRange_eq_one_iff _).mpr (hproj π (hUV hs)).2
    refine (pointFellRank_le_iff_section hA t 1).mpr ⟨U, p, ⟨⟨hU, htU⟩, hp, fun s hs ↦ ?_⟩, ?_⟩
    · rw [hone s hs]
      exact ⟨one_pos, ENat.one_ne_top.lt_top⟩
    · exact spaceRank_le_one_of_eq_one fun s ↦ hone s.1 s.2
  · intro h t
    obtain ⟨U, a, hs, hrank⟩ := (pointFellRank_le_iff_section hA t 1).mp
      ((le_iSup (fun s : Spectrum A ↦ pointFellRank hA s) t).trans h)
    have hone (s : Spectrum A) (hsU : s ∈ U) : elementWeight a s = 1 :=
      eq_one_of_spaceRank_le_one (w := fun q : U ↦ elementWeight a q.1)
        (fun q ↦ (hs.finiteSupport q.1 q.2).1) (fun q ↦ (hs.finiteSupport q.1 q.2).2) hrank
        ⟨s, hsU⟩
    have hsa : IsSelfAdjoint a := by
      let : PartialOrder A := CStarAlgebra.spectralOrder A
      have := CStarAlgebra.spectralOrderedRing A
      exact IsSelfAdjoint.of_nonneg hs.positive
    have hat : 0 < ‖(Quotient.out t).ρ a‖ := by
      refine norm_pos_iff.mpr (((Quotient.out t).closedRangeDimension_pos_iff_nonzero a).mp ?_)
      have h1 := (hs.finiteSupport t hs.neighborhood.2).1
      rwa [← Quotient.out_eq t] at h1
    let ε : ℝ := ‖(Quotient.out t).ρ a‖ / 2
    have hε : 0 < ε := half_pos hat
    let f : ℝ → ℝ := fun r ↦ min 1 (|r| / ε)
    have hf : Continuous f := by fun_prop
    have hf0 : f 0 = 0 := by simp [f]
    refine ⟨U ∩ {s | ε < ‖(Quotient.out s).ρ a‖},
      (hs.neighborhood.1.inter (isOpen_norm_out_gt a ε)).mem_nhds
        ⟨hs.neighborhood.2, half_lt_self hat⟩, cfcₙ f a, ?_, ?_⟩
    · let : PartialOrder A := CStarAlgebra.spectralOrder A
      have := CStarAlgebra.spectralOrderedRing A
      exact cfcₙ_nonneg fun r _ ↦ le_min zero_le_one (by positivity)
    · intro π hπ
      have hnorm : ε < ‖π.ρ a‖ := by
        rw [norm_rho_eq_of_mk_eq (Quotient.out_eq (Quotient.mk _ π : Spectrum A)).symm a]
        exact hπ.2
      have hmap : π.ρ (cfcₙ f a) = cfcₙ f (π.ρ a) :=
        π.ρ.map_cfcₙ f a hf.continuousOn hf0 (map_continuous π.ρ) hsa
      rw [hmap]
      refine isStarProjection_cfcₙ_of_finrank_range_eq_one (hsa.map π.ρ)
        ((hilbertDimension_closedRange_eq_one_iff _).mp (hone _ hπ.1)) hf hf0 fun r hr ↦ ?_
      exact min_eq_left ((one_le_div hε).mpr (hr ▸ hnorm.le))

/-- [A nonzero](hyp:hne) [type I algebra](hyp:hA) [satisfies Fell's condition exactly when its
Fell rank is equal to one](goal). -/
theorem fellCondition_iff_fellRank_eq_one (hne : Nontrivial A) (hA : IsTypeI A) :
    FellCondition A ↔ fellRank hA = (1 : Ordinal.{u + 1}) := by
  rw [fellCondition_iff_fellRank_le_one hA]
  refine ⟨fun h ↦ le_antisymm h ?_, fun h ↦ h.le⟩
  obtain ⟨t⟩ := nonempty_spectrum_of_nontrivial hne
  refine le_trans ?_ (le_iSup (fun s : Spectrum A ↦ pointFellRank hA s) t)
  refine le_iInf fun U ↦ le_iInf fun a ↦ le_iInf fun hs ↦ WithTop.coe_le_coe.mpr ?_
  change 1 ≤ spaceRank fun s : U ↦ elementWeight a s.1
  rw [spaceRank_eq_iSup_of_positive _ fun s : U ↦ (hs.finiteSupport s.1 s.2).1]
  refine le_trans ?_ (Ordinal.le_iSup.{u + 1, u + 1}
    (fun s : U ↦ pointRank (fun q : U ↦ elementWeight a q.1) s) ⟨t, hs.neighborhood.2⟩)
  refine le_trans ?_ le_add_self
  have h1 := hs.finiteSupport t hs.neighborhood.2
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (ENat.toNat_pos h1.1.ne' h1.2.ne).ne'

section ExtendedPedersen

/-- The [extended Pedersen length](goal) of [a complex C*-algebra](hyp:A) is its Pedersen length
if all its irreducible representations are finite-dimensional, and infinity otherwise. -/
noncomputable def extendedPedersenLength (A : Type u) [NonUnitalCStarAlgebra A] :
    WithTop Ordinal.{u + 1} :=
  open Classical in if FiniteWeight (dimensionWeight A) then (pedersenLength A : WithTop Ordinal)
    else ⊤

/-- The [extended Pedersen rank](goal) of [a complex C*-algebra](hyp:A) is its Pedersen rank if
all its irreducible representations are finite-dimensional, and infinity otherwise. -/
noncomputable def extendedPedersenRank (A : Type u) [NonUnitalCStarAlgebra A] :
    WithTop Ordinal.{u + 1} :=
  open Classical in if FiniteWeight (dimensionWeight A) then (pedersenRank A : WithTop Ordinal)
    else ⊤

/-- For [a separable](hyp:hSep) [type I algebra](hyp:hA), [the extended Pedersen length is a
countable ordinal exactly when the algebra is preliminary, and so is the extended Pedersen
rank](goal). -/
-- @node: rem:pedersen-infinity
theorem extendedPedersen_countable_iff_preliminary (hSep : Separability A) (hA : IsTypeI A) :
    (extendedPedersenLength A < (omegaOne : Ordinal.{u + 1}) ↔ IsPreliminary A) ∧
      (extendedPedersenRank A < (omegaOne : Ordinal.{u + 1}) ↔ IsPreliminary A) := by
  classical
  by_cases hf : FiniteWeight (dimensionWeight A)
  · have hp : IsPreliminary A := ⟨hA, hf⟩
    rw [extendedPedersenLength, extendedPedersenRank, if_pos hf, if_pos hf]
    exact ⟨iff_of_true (WithTop.coe_lt_coe.mpr (pedersenLength_lt_omegaOne hSep hp)) hp,
      iff_of_true (WithTop.coe_lt_coe.mpr (pedersenRank_lt_omegaOne hSep hp)) hp⟩
  · rw [extendedPedersenLength, extendedPedersenRank, if_neg hf, if_neg hf]
    exact ⟨iff_of_false not_top_lt fun h ↦ hf h.2, iff_of_false not_top_lt fun h ↦ hf h.2⟩

end ExtendedPedersen

end Papers.LiminaryCharacterization20261113
