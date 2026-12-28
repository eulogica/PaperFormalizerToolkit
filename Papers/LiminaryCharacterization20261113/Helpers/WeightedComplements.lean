module

public import Papers.LiminaryCharacterization20261113.Helpers.WeightedLocality
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Semicontinuity.Basic
public import Toolkit.Foundations.Topology.LocallyCompact

/-! # Elementary facts about weights, and the bounds between length and rank

Weights are lower semicontinuous and restrict to weights on subspaces; open and closed subspaces
of a Fell space are Fell spaces. For a nonempty preliminary space the length and the rank are
nonzero countable ordinals. The rank is at most ω times the length, with equality when the length
is a limit ordinal, and it is at least ω · β + 1 when the length is β + 1.
-/

@[expose] public section

universe u
namespace Papers.LiminaryCharacterization20261113
open Set Filter Order
open scoped Topology Cardinal Ordinal

variable {X : Type u} [TopologicalSpace X]

/-- [A weight](hyp:hw) is [lower semicontinuous](goal). -/
-- @node: rem:weight-basics
lemma lowerSemicontinuous_of_isWeight {w : X → ℕ∞} (hw : IsWeight w) :
    LowerSemicontinuous w := by
  classical
  have := hw.toSecondCountableTopology
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨z, hz, hzx⟩ := mem_closure_iff_seq_limit.mp hx
  have h1 : w x ≤ finiteSubsum w (sequenceLimits z) := by
    unfold finiteSubsum
    exact le_iSup_of_le ({⟨x, hzx⟩} : Finset (sequenceLimits z)) (by simp)
  refine h1.trans ((hw.inequality z).trans ?_)
  refine (liminf_le_liminf (v := fun _ ↦ c) (Eventually.of_forall hz)).trans ?_
  exact (liminf_const c).le

/-- [The restriction of a weight](hyp:hw) to any subspace is [a weight](goal). -/
lemma isWeight_restrict {w : X → ℕ∞} (hw : IsWeight w) (Y : Set X) :
    IsWeight fun y : Y ↦ w y.1 := by
  classical
  have := hw.toSecondCountableTopology
  refine { toSecondCountableTopology := inferInstance, domain := fun y ↦ hw.domain y.1,
           inequality := fun z ↦ ?_ }
  refine le_trans ?_ (hw.inequality fun n ↦ (z n).1)
  refine iSup_le fun F ↦ ?_
  let i : sequenceLimits z ↪ sequenceLimits fun n ↦ (z n).1 :=
    { toFun := fun y ↦ ⟨y.1.1, (continuous_subtype_val.tendsto y.1).comp y.2⟩
      inj' := fun y y' h ↦ Subtype.ext (Subtype.ext (congrArg (fun s : sequenceLimits _ ↦ s.1) h)) }
  refine le_iSup_of_le (F.map i) ?_
  rw [Finset.sum_map]
  exact le_rfl

/-- [An open subset](hyp:hU) of [a Fell space](hyp:hX) is [a Fell space](goal). -/
lemma fellSpace_of_isOpen (hX : FellSpace X) {U : Set X} (hU : IsOpen U) : FellSpace U := by
  have : SecondCountableTopology X := hX.secondCountable
  have : _root_.LocallyCompactSpace X := hX.locallyCompact
  have : T0Space X := hX.t0
  refine ⟨(inferInstance : SecondCountableTopology U), hU.locallyCompactSpace, fun C hC ↦ ?_,
    (inferInstance : T0Space U)⟩
  obtain ⟨D, hD, rfl⟩ := isClosed_induced_iff.mp hC
  have hbaire : BaireSpace D := hX.hereditarilyBaire D hD
  let i : ((Subtype.val : U → X) ⁻¹' D) → D := fun x ↦ ⟨x.1.1, x.2⟩
  have hi : Topology.IsOpenEmbedding i := by
    refine ⟨⟨⟨?_⟩, fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun d : D ↦ d.1) h))⟩, ?_⟩
    · rw [instTopologicalSpaceSubtype, instTopologicalSpaceSubtype, instTopologicalSpaceSubtype,
        induced_compose, induced_compose]
      rfl
    · have : range i = (Subtype.val : D → X) ⁻¹' U := by
        ext d
        exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.1.2, fun hd ↦ ⟨⟨⟨d.1, hd⟩, d.2⟩, rfl⟩⟩
      rw [this]
      exact hU.preimage continuous_subtype_val
  exact hi.baireSpace

/-- [A closed subset](hyp:hC) of [a Fell space](hyp:hX) is [a Fell space](goal). -/
lemma fellSpace_of_isClosed (hX : FellSpace X) {C : Set X} (hC : IsClosed C) : FellSpace C := by
  have : SecondCountableTopology X := hX.secondCountable
  have : _root_.LocallyCompactSpace X := hX.locallyCompact
  have : T0Space X := hX.t0
  refine ⟨(inferInstance : SecondCountableTopology C), hC.locallyCompactSpace, fun E hE ↦ ?_,
    (inferInstance : T0Space C)⟩
  have hbaire : BaireSpace (Subtype.val '' E : Set X) :=
    hX.hereditarilyBaire _ (hC.isClosedMap_subtype_val E hE)
  exact (Topology.IsEmbedding.subtypeVal.homeomorphImage E).symm.baireSpace

/-- In [a preliminary space](hyp:hX), [the derivative at the length of the space is empty](goal). -/
lemma weightDerivative_spaceLength_eq_empty {w : X → ℕ∞} (hX : PreliminarySpace X w) :
    weightDerivative w (spaceLength w) = ∅ := by
  have hs : Function.support w = univ := by
    ext x
    exact iff_of_true (ne_of_gt (hX.positive x)) (mem_univ x)
  have hopen : IsOpen (Function.support w) := hs ▸ isOpen_univ
  obtain ⟨α, _, hα⟩ := weightDerivative_exhausts_countable w hX
  have h1 : weightDerivative (fun x : Function.support w ↦ w x.1) (spaceLength w) = ∅ :=
    csInf_mem (support_derivative_exhausts w ⟨α, hα⟩)
  rw [weightDerivative_open_preimage w _ hopen] at h1
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have h2 : (⟨x, ne_of_gt (hX.positive x)⟩ : Function.support w) ∈
      Subtype.val ⁻¹' weightDerivative w (spaceLength w) := hx
  rw [h1] at h2
  exact h2

/-- In [a preliminary space](hyp:hX), if [the derivative at a stage is empty](hyp:hα), then
[the length of the space is at most that stage](goal). -/
lemma spaceLength_le_of_derivative_eq_empty {w : X → ℕ∞} (hX : PreliminarySpace X w)
    {α : Ordinal.{u}} (hα : weightDerivative w α = ∅) : spaceLength w ≤ α := by
  have hs : Function.support w = univ := by
    ext x
    exact iff_of_true (ne_of_gt (hX.positive x)) (mem_univ x)
  apply csInf_le'
  change weightDerivative (fun x : Function.support w ↦ w x.1) α = ∅
  rw [weightDerivative_open_preimage w _ (hs ▸ isOpen_univ), hα]
  exact preimage_empty

/-- In [a preliminary space](hyp:hX), [the order of each point is less than the length of the
space](goal). -/
lemma pointOrder_lt_spaceLength {w : X → ℕ∞} (hX : PreliminarySpace X w) (x : X) :
    pointOrder w x < spaceLength w := by
  obtain ⟨β, hβ, hxβ⟩ := exists_stratum_of_notMem_derivative w (spaceLength w) x
    (by rw [weightDerivative_spaceLength_eq_empty hX]; exact notMem_empty x)
  rwa [pointOrder_eq_of_mem_stratum w hxβ]

/-- In [a preliminary space](hyp:hX), if [a stage is below the length](hyp:hγ), then [some point
has order at least that stage](goal). -/
lemma exists_le_pointOrder {w : X → ℕ∞} (hX : PreliminarySpace X w) {γ : Ordinal.{u}}
    (hγ : γ < spaceLength w) : ∃ x, γ ≤ pointOrder w x := by
  obtain ⟨x, hx⟩ : (weightDerivative w γ).Nonempty := by
    rw [nonempty_iff_ne_empty]
    exact fun h ↦ absurd (spaceLength_le_of_derivative_eq_empty hX h) (not_le.mpr hγ)
  refine ⟨x, ?_⟩
  obtain ⟨β, _, hxβ⟩ := exists_stratum_of_notMem_derivative w (spaceLength w) x
    (by rw [weightDerivative_spaceLength_eq_empty hX]; exact notMem_empty x)
  rw [pointOrder_eq_of_mem_stratum w hxβ]
  by_contra h
  exact hxβ.2 (weightDerivative_antitone w (Order.add_one_le_of_lt (not_le.mp h)) hx)

/-- [The rank of a point of order γ is less than ω times the successor of γ](goal). -/
lemma pointRank_lt_omegaMul_succ (w : X → ℕ∞) (x : X) :
    pointRank w x < omegaMul (pointOrder w x + 1) := by
  unfold pointRank omegaMul
  rw [mul_add, mul_one]
  exact add_lt_add_right (Ordinal.natCast_lt_omega0 _) _

/-- In [a preliminary space](hyp:hX), [the rank is at most ω times the length](goal). -/
lemma spaceRank_le_omegaMul_spaceLength {w : X → ℕ∞} (hX : PreliminarySpace X w) :
    spaceRank w ≤ omegaMul (spaceLength w) := by
  rw [spaceRank_eq_iSup_of_positive w hX.positive]
  refine Ordinal.iSup_le fun x ↦ ?_
  exact (pointRank_lt_omegaMul_succ w x).le.trans
    (mul_le_mul_right (Order.add_one_le_of_lt (pointOrder_lt_spaceLength hX x)) _)

/-- In [a preliminary space](hyp:hX) [whose length is a limit ordinal](hyp:hlim), [the rank is ω
times the length](goal). -/
-- @node: rem:length-bounds
lemma spaceRank_eq_omegaMul_of_isSuccLimit {w : X → ℕ∞} (hX : PreliminarySpace X w)
    (hlim : IsSuccLimit (spaceLength w)) : spaceRank w = omegaMul (spaceLength w) := by
  refine le_antisymm (spaceRank_le_omegaMul_spaceLength hX) ?_
  unfold omegaMul
  rw [Ordinal.mul_le_iff_of_isSuccLimit hlim]
  intro γ hγ
  obtain ⟨x, hx⟩ := exists_le_pointOrder hX hγ
  rw [spaceRank_eq_iSup_of_positive w hX.positive]
  refine le_trans ?_ (Ordinal.le_iSup _ x)
  exact (mul_le_mul_right hx _).trans le_self_add

/-- In [a preliminary space](hyp:hX) [whose length is the successor of β](hyp:hβ), [the rank is at
least ω · β + 1 and at most ω · (β + 1)](goal). -/
lemma spaceRank_bounds_of_length_eq_succ {w : X → ℕ∞} (hX : PreliminarySpace X w)
    {β : Ordinal.{u}} (hβ : spaceLength w = β + 1) :
    omegaMul β + 1 ≤ spaceRank w ∧ spaceRank w ≤ omegaMul (β + 1) := by
  refine ⟨?_, hβ ▸ spaceRank_le_omegaMul_spaceLength hX⟩
  obtain ⟨x, hx⟩ := exists_le_pointOrder hX (hβ ▸ lt_add_one β)
  rw [spaceRank_eq_iSup_of_positive w hX.positive]
  refine le_trans ?_ (Ordinal.le_iSup _ x)
  refine add_le_add (mul_le_mul_right hx _) ?_
  have h1 : 1 ≤ (w x).toNat :=
    Nat.one_le_iff_ne_zero.mpr (ENat.toNat_pos (ne_of_gt (hX.positive x)) (hX.finite x)).ne'
  exact_mod_cast h1

/-- For [a preliminary space](hyp:hX) [with at least one point](hyp:hne), [the length and the rank
are nonzero and countable](goal). -/
lemma length_rank_pos_and_countable [hne : Nonempty X] {w : X → ℕ∞} (hX : PreliminarySpace X w) :
    (0 < spaceLength w ∧ spaceLength w < omegaOne) ∧ 0 < spaceRank w ∧ spaceRank w < omegaOne := by
  obtain ⟨x⟩ := hne
  have h1 : spaceLength w < omegaOne := by
    obtain ⟨α, hα, hempty⟩ := (derivative_exhausts w hX).1
    exact (spaceLength_le_of_derivative_eq_empty hX hempty).trans_lt hα
  refine ⟨⟨bot_le.trans_lt (pointOrder_lt_spaceLength hX x), h1⟩, ?_, ?_⟩
  · rw [spaceRank_eq_iSup_of_positive w hX.positive]
    refine lt_of_lt_of_le ?_ (Ordinal.le_iSup _ x)
    have h2 : (0 : Ordinal.{u}) < ((w x).toNat : Ordinal.{u}) := by
      exact_mod_cast ENat.toNat_pos (ne_of_gt (hX.positive x)) (hX.finite x)
    exact h2.trans_le le_add_self
  · refine (spaceRank_le_omegaMul_spaceLength hX).trans_lt ?_
    change Ordinal.omega0 * spaceLength w < (Cardinal.aleph 1).ord
    change spaceLength w < (Cardinal.aleph 1).ord at h1
    rw [Cardinal.ord_aleph] at h1 ⊢
    have h2 := Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp h1)
    apply Cardinal.lt_omega_iff_card_lt.mpr
    apply Cardinal.lt_aleph_one_iff.mpr
    calc
      (Ordinal.omega0 * spaceLength w).card = Cardinal.aleph0 * (spaceLength w).card := by
        rw [Ordinal.card_mul, Ordinal.card_omega0]
      _ ≤ Cardinal.aleph0 * Cardinal.aleph0 := by gcongr
      _ = Cardinal.aleph0 := Cardinal.aleph0_mul_eq le_rfl

section ConvergentSequence

/-! ### Two weights on a convergent sequence (Remark 2.8) -/

/-- The [convergent sequence](goal) is the one-point compactification of the natural numbers; it is
homeomorphic to the subspace of the real line consisting of 0 and the numbers 1/n. -/
abbrev ConvergentSequence : Type := OnePoint ℕ

/-- For [an extended natural number c](hyp:c), the [dropping weight](goal) takes the value 1 at the
limit of the convergent sequence and the value c at every other point. -/
def dropWeight (c : ℕ∞) : ConvergentSequence → ℕ∞
  | OnePoint.infty => 1
  | OnePoint.some _ => c

/-- [The convergent sequence is a Fell space](goal). -/
lemma convergentSequence_fellSpace : FellSpace ConvergentSequence := by
  have h1 : SecondCountableTopology ConvergentSequence :=
    Toolkit.Foundations.Topology.OnePoint.secondCountableTopology (X := ℕ)
  refine ⟨h1, (inferInstance : _root_.LocallyCompactSpace ConvergentSequence), fun C hC ↦ ?_,
    (inferInstance : T0Space ConvergentSequence)⟩
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  exact BaireSpace.of_t2Space_locallyCompactSpace

/-- On [a second-countable Hausdorff space](hyp:hT), [a lower semicontinuous
function](hyp:hw) with extended natural-number values is [a weight](goal). -/
lemma isWeight_of_lowerSemicontinuous [hT : T2Space X] [SecondCountableTopology X] {w : X → ℕ∞}
    (hw : LowerSemicontinuous w) : IsWeight w := by
  classical
  refine { toSecondCountableTopology := inferInstance, domain := fun x ↦ ⟨w x, rfl⟩,
           inequality := fun z ↦ ?_ }
  refine iSup_le fun F ↦ ?_
  have hsub (x y : sequenceLimits z) : x = y := Subtype.ext (tendsto_nhds_unique x.2 y.2)
  rcases F.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hF : F = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y _ ↦ hsub y x⟩
    rw [hF, Finset.sum_singleton]
    exact (lowerSemicontinuousAt_iff_le_liminf.mp (hw x.1)).trans
      (Filter.liminf_le_liminf_of_le x.2)

/-- For [a positive finite value c](hyp:hc), [the dropping weight makes the convergent sequence a
preliminary space](goal). -/
lemma dropWeight_preliminarySpace {c : ℕ∞} (hc : 1 ≤ c) (hc' : c ≠ ⊤) :
    PreliminarySpace ConvergentSequence (dropWeight c) := by
  have hF := convergentSequence_fellSpace
  have : SecondCountableTopology ConvergentSequence := hF.secondCountable
  have hle (x : ConvergentSequence) : 1 ≤ dropWeight c x := by
    induction x using OnePoint.rec with
    | infty => exact le_rfl
    | coe n => exact hc
  have hlsc : LowerSemicontinuous (dropWeight c) := by
    intro x y hy
    induction x using OnePoint.rec with
    | infty => exact Eventually.of_forall fun x ↦ lt_of_lt_of_le hy (hle x)
    | coe n =>
      have h1 : ({(n : ConvergentSequence)} : Set ConvergentSequence) ∈ 𝓝 (n : OnePoint ℕ) := by
        have h2 := OnePoint.isOpenEmbedding_coe.isOpenMap {n} (isOpen_discrete _)
        rw [image_singleton] at h2
        exact h2.mem_nhds rfl
      filter_upwards [h1] with x hx
      rw [mem_singleton_iff.mp hx]
      exact hy
  have hw := isWeight_of_lowerSemicontinuous hlsc
  refine ⟨hF.secondCountable, hF.locallyCompact, hF.hereditarilyBaire, hF.t0, hw.domain,
    hw.inequality, fun x ↦ ?_, fun x ↦ zero_lt_one.trans_le (hle x)⟩
  induction x using OnePoint.rec with
  | infty => exact ENat.one_ne_top
  | coe n => exact hc'

/-- If [the weight of a preliminary space](hyp:hX) [is one at a point](hyp:h0), [is locally constant
at every other point](hyp:hloc), and [is not locally constant at that point](hyp:hdrop), then [the
length is 2 and the rank is ω + 1](goal). -/
lemma length_rank_of_unique_drop {w : X → ℕ∞} (hX : PreliminarySpace X w) {x₀ : X}
    (h0 : w x₀ = 1) (hloc : ∀ x, x ≠ x₀ → ∀ᶠ y in 𝓝 x, w y = w x)
    (hdrop : ¬ ∀ᶠ y in 𝓝 x₀, w y = w x₀) :
    spaceLength w = 2 ∧ spaceRank w = Ordinal.omega0 + 1 := by
  have h1 : weightDerivative w 1 = {x₀} := by
    rw [← zero_add (1 : Ordinal.{u}), weightDerivative_succ, weightDerivative_zero]
    ext x
    simp only [localConstancyLocus, Set.mem_sdiff, mem_univ, true_and, nhdsWithin_univ,
      mem_ofPred_eq, mem_singleton_iff]
    constructor
    · intro h
      by_contra hx
      exact h (hloc x hx)
    · rintro rfl
      exact hdrop
  have h2 : weightDerivative w 2 = ∅ := by
    rw [← one_add_one_eq_two, weightDerivative_succ, h1]
    ext x
    simp only [localConstancyLocus, Set.mem_sdiff, mem_singleton_iff, mem_ofPred_eq,
      mem_empty_iff_false, iff_false, not_and]
    rintro rfl h
    exact h rfl (eventually_nhdsWithin_of_forall fun z hz ↦ by rw [mem_singleton_iff.mp hz])
  have hlen : spaceLength w = 1 + 1 := by
    refine le_antisymm ?_ (Order.add_one_le_of_lt ?_)
    · rw [one_add_one_eq_two]
      exact spaceLength_le_of_derivative_eq_empty hX h2
    · by_contra h
      have h3 := weightDerivative_antitone w (not_lt.mp h)
      rw [weightDerivative_spaceLength_eq_empty hX, h1] at h3
      exact h3 rfl
  refine ⟨hlen.trans one_add_one_eq_two, ?_⟩
  rw [spaceRank_eq_lastStratumRank _ hX 1 hlen, lastStratumRank]
  have hstratum : weightStratum w 1 = {x₀} := by
    rw [weightStratum, one_add_one_eq_two, h1, h2, sdiff_empty]
  have h4 : ⨆ x : weightStratum w 1, ((w x.1).toNat : Ordinal.{u}) = 1 := by
    have h5 (x : weightStratum w 1) : ((w x.1).toNat : Ordinal.{u}) = 1 := by
      have h6 : x.1 ∈ ({x₀} : Set X) := hstratum ▸ x.2
      rw [mem_singleton_iff.mp h6, h0]
      exact Nat.cast_one
    have : Nonempty (weightStratum w 1) := ⟨⟨x₀, by rw [hstratum]; rfl⟩⟩
    simp only [h5, ciSup_const]
  rw [h4, omegaMul, mul_one]

/-- For [a value c different from one](hyp:hc), [the dropping weight is locally constant at every
point of the convergent sequence other than its limit, and is not locally constant at the
limit](goal). -/
lemma dropWeight_locally_constant {c : ℕ∞} (hc : c ≠ 1) :
    (∀ x : ConvergentSequence, x ≠ OnePoint.infty →
        ∀ᶠ y in 𝓝 x, dropWeight c y = dropWeight c x) ∧
      ¬ ∀ᶠ y in 𝓝 (OnePoint.infty : ConvergentSequence),
        dropWeight c y = dropWeight c OnePoint.infty := by
  constructor
  · intro x hx
    induction x using OnePoint.rec with
    | infty => exact absurd rfl hx
    | coe n =>
      have h2 := OnePoint.isOpenEmbedding_coe.isOpenMap {n} (isOpen_discrete _)
      rw [image_singleton] at h2
      filter_upwards [h2.mem_nhds rfl] with x hx
      rw [mem_singleton_iff.mp hx]
  · intro h
    obtain ⟨n, hn⟩ := ((OnePoint.tendsto_coe_infty (X := ℕ)).eventually h).exists
    exact hc hn

/-- For [a finite value c greater than one](hyp:hc,hc'), [the convergent sequence with the dropping
weight has length 2 and rank ω + 1](goal). -/
lemma dropWeight_length_rank {c : ℕ∞} (hc : 1 < c) (hc' : c ≠ ⊤) :
    spaceLength (dropWeight c) = 2 ∧ spaceRank (dropWeight c) = Ordinal.omega0 + 1 :=
  length_rank_of_unique_drop (dropWeight_preliminarySpace hc.le hc') rfl
    (dropWeight_locally_constant hc.ne').1 (dropWeight_locally_constant hc.ne').2

/-- The [coordinate function](goal) of the convergent sequence takes the value 0 at the limit and
the value 1/(n+1) at the point n. -/
noncomputable def sequenceCoordinate : C(ConvergentSequence, ℝ) where
  toFun
    | OnePoint.infty => 0
    | OnePoint.some n => 1 / ((n : ℝ) + 1)
  continuous_toFun := by
    rw [OnePoint.continuous_iff_from_nat]
    exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- [The coordinate of a point of the convergent sequence other than its limit is not
zero](goal). -/
lemma sequenceCoordinate_coe_ne_zero (n : ℕ) :
    sequenceCoordinate (n : OnePoint ℕ) ≠ 0 := by
  change 1 / ((n : ℝ) + 1) ≠ 0
  positivity

/-- [The one-point compactification of the natural numbers is homeomorphic to the subspace of the
real line consisting of 0 and the numbers 1/(n+1)](goal). -/
theorem convergentSequence_homeomorph :
    Nonempty (ConvergentSequence ≃ₜ {x : ℝ | x = 0 ∨ ∃ n : ℕ, x = 1 / ((n : ℝ) + 1)}) := by
  let g : ConvergentSequence → ℝ := sequenceCoordinate
  have hg : Continuous g := map_continuous sequenceCoordinate
  have hinj : Function.Injective g := by
    intro x y h
    induction x using OnePoint.rec with
    | infty =>
      induction y using OnePoint.rec with
      | infty => rfl
      | coe m => exact absurd h.symm (sequenceCoordinate_coe_ne_zero m)
    | coe n =>
      induction y using OnePoint.rec with
      | infty => exact absurd h (sequenceCoordinate_coe_ne_zero n)
      | coe m =>
        change 1 / ((n : ℝ) + 1) = 1 / ((m : ℝ) + 1) at h
        have h1 : (n : ℝ) + 1 = m + 1 := by simpa using h
        have h2 : n = m := by exact_mod_cast add_right_cancel h1
        rw [h2]
  have hrange : range g = {x : ℝ | x = 0 ∨ ∃ n : ℕ, x = 1 / ((n : ℝ) + 1)} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      induction y using OnePoint.rec with
      | infty => exact Or.inl rfl
      | coe n => exact Or.inr ⟨n, rfl⟩
    · rintro (rfl | ⟨n, rfl⟩)
      · exact ⟨OnePoint.infty, rfl⟩
      · exact ⟨(n : OnePoint ℕ), rfl⟩
  exact ⟨((hg.isClosedEmbedding hinj).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr hrange)⟩

/-- If [the weight of a nonempty preliminary space](hyp:hX) has [a constant value c](hyp:hconst),
then [the length is 1 and the rank is c](goal). -/
lemma constantWeight_length_rank [Nonempty X] {w : X → ℕ∞} (hX : PreliminarySpace X w) {c : ℕ}
    (hconst : ∀ x, w x = c) : spaceLength w = 1 ∧ spaceRank w = c := by
  have h1 : weightDerivative w 1 = ∅ := by
    rw [← zero_add (1 : Ordinal.{u}), weightDerivative_succ, weightDerivative_zero]
    ext x
    simp [localConstancyLocus, hconst]
  have hlen : spaceLength w = 0 + 1 := by
    rw [zero_add]
    exact le_antisymm (spaceLength_le_of_derivative_eq_empty hX h1)
      (Order.one_le_iff_pos.mpr (length_rank_pos_and_countable hX).1.1)
  refine ⟨hlen.trans (zero_add 1), ?_⟩
  rw [spaceRank_eq_lastStratumRank _ hX 0 hlen, lastStratumRank, omegaMul, mul_zero, zero_add]
  have hstratum : weightStratum w 0 = univ := by
    rw [weightStratum, zero_add, h1, weightDerivative_zero, sdiff_empty]
  have : Nonempty (weightStratum w 0) := by
    rw [hstratum]
    exact ⟨⟨Classical.arbitrary X, trivial⟩⟩
  simp only [hconst, ENat.toNat_natCast, ciSup_const]

/-- [On the convergent sequence there are weights u ≤ v such that u has rank ω + 1 and v has
rank 2](goal): a pointwise inequality between weights gives no inequality between their
ranks. -/
-- @node: rem:no-monotonicity
theorem weight_rank_not_monotone :
    ∃ u v : ConvergentSequence → ℕ∞, PreliminarySpace ConvergentSequence u ∧
      PreliminarySpace ConvergentSequence v ∧ (∀ x, u x ≤ v x) ∧
      spaceRank u = Ordinal.omega0 + 1 ∧ spaceRank v = 2 := by
  have h2 : (1 : ℕ∞) < 2 := by norm_num
  have h2' : (2 : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top 2
  have hu := dropWeight_preliminarySpace h2.le h2'
  have hconst : IsWeight fun _ : ConvergentSequence ↦ (2 : ℕ∞) := by
    have : SecondCountableTopology ConvergentSequence :=
      convergentSequence_fellSpace.secondCountable
    exact isWeight_of_lowerSemicontinuous lowerSemicontinuous_const
  have hv : PreliminarySpace ConvergentSequence fun _ ↦ 2 :=
    ⟨hu.secondCountable, hu.locallyCompact, hu.hereditarilyBaire, hu.t0, hconst.domain,
      hconst.inequality, fun _ ↦ h2', fun _ ↦ zero_lt_one.trans h2⟩
  refine ⟨dropWeight 2, fun _ ↦ 2, hu, hv, fun x ↦ ?_, (dropWeight_length_rank h2 h2').2, ?_⟩
  · induction x using OnePoint.rec with
    | infty => exact h2.le
    | coe n => exact le_rfl
  · exact (constantWeight_length_rank hv (c := 2) fun _ ↦ rfl).2

end ConvergentSequence

end Papers.LiminaryCharacterization20261113
