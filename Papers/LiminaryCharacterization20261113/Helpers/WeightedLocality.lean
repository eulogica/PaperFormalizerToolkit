module

public import Papers.LiminaryCharacterization20261113.Helpers.WeightedRestriction

/-! # Restriction, local ranks, and finite-range bounds -/

@[expose] public section

universe u
namespace Papers.LiminaryCharacterization20261113
open Set

-- @env: S1
variable {X : Type u} [TopologicalSpace X]

-- @node: ass:open-locality-domain
/-- The [open-locality domain condition](goal) for [a subset of the space](hyp:U)
means that this subset is open. -/
def OpenLocalityDomain (U : Set X) : Prop := IsOpen U
-- @node: ass:open-locality-subset
/-- For [a weight function](hyp:_w) and [a subset of its space](hyp:Y), the
[open-locality subset condition](goal) means that the subset, with its inherited topology,
is second countable, locally compact, hereditarily Baire, and T₀. -/
def OpenLocalitySubset (_w : X → ℕ∞) (Y : Set X) : Prop := FellSpace Y
-- @node: ass:finite-range-values
/-- For [a weight function](hyp:w) and [a finite list of natural numbers](hyp:v), the
[finite-range list condition](goal) requires that [the list is strictly increasing](step:1),
[the list has at least one entry](step:2), and
[every weight equals an entry of the list](step:3). -/
def FiniteRangeValues (w : X → ℕ∞) {N : ℕ} (v : Fin N → ℕ) : Prop :=
  StrictMono v ∧ 1 ≤ N ∧ ∀ x, w x ∈ Set.range (fun i => (v i : ℕ∞))
  -- @realizes N(length of strictly increasing list)
  -- @realizes v_i(strictly increasing finite list containing the range)
-- @node: ass:finite-range-integer
/-- The [finite-range integer condition](goal) on [a natural-number bound](hyp:n)
means that the bound is at least one. -/
def FiniteRangeInteger (n : ℕ) : Prop := 1 ≤ n
  -- @realizes n(positive natural bound)

-- @node: lem:open-locality
/-- If [the space is second countable, locally compact, hereditarily Baire, and T₀, with
positive finite weights whose sum over any sequence's limits is at most the lower limit
of its weights](hyp:hX)
and [the chosen subset is open](hyp:hU), then [restriction to it intersects every derivative
and stratum with that subset and preserves each point's order and rank; restriction to any
second countable, locally compact, hereditarily Baire T₀ subspace gives derivative inclusions
and cannot increase the space's length or rank](goal). -/
lemma open_locality (w : X → ℕ∞) (hX : PreliminarySpace X w)
    (U : Set X) (hU : OpenLocalityDomain U) :
    (∀ α : Ordinal.{u},
      Subtype.val '' weightDerivative (fun x : U => w x.1) α = U ∩ weightDerivative w α ∧
      Subtype.val '' weightStratum (fun x : U => w x.1) α = U ∩ weightStratum w α) ∧
    (∀ x : U, pointOrder (fun y : U => w y.1) x = pointOrder w x.1 ∧
      pointRank (fun y : U => w y.1) x = pointRank w x.1) ∧
    (∀ Y : Set X, OpenLocalitySubset w Y →
      (∀ α : Ordinal.{u}, Subtype.val '' weightDerivative (fun x : Y => w x.1) α ⊆
        Y ∩ weightDerivative w α) ∧
      spaceLength (fun x : Y => w x.1) ≤ spaceLength w ∧
      spaceRank (fun x : Y => w x.1) ≤ spaceRank w) := by
  have hUopen : IsOpen U := hU
  have hex : ∃ α : Ordinal.{u}, weightDerivative w α = ∅ := by
    obtain ⟨α, _, hα⟩ := weightDerivative_exhausts_countable w hX
    exact ⟨α, hα⟩
  refine ⟨?_, ?_, ?_⟩
  · intro α
    constructor
    · rw [weightDerivative_open_preimage w U hUopen]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, hy⟩
      · rintro ⟨hxU, hxD⟩
        exact ⟨⟨x, hxU⟩, hxD, rfl⟩
    · rw [weightStratum_open_preimage w U hUopen]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, hy⟩
      · rintro ⟨hxU, hxS⟩
        exact ⟨⟨x, hxU⟩, hxS, rfl⟩
  · intro x
    have ho : pointOrder (fun y : U ↦ w y.1) x = pointOrder w x.1 := by
      unfold pointOrder
      congr 1
      ext α
      change x ∈ weightStratum (fun y : U ↦ w y.1) α ↔ x.1 ∈ weightStratum w α
      rw [weightStratum_open_preimage w U hUopen]
      rfl
    exact ⟨ho, by simp only [pointRank, ho]⟩
  · intro Y _hY
    refine ⟨?_, restriction_global_invariants_le w Y hex⟩
    intro α x hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y.2, weightDerivative_pullback_subset w Subtype.val continuous_subtype_val α hy⟩

-- @node: spaceRank_eq_iSup_of_positive
/-- If [every point has strictly positive weight](hyp:hw), then
[the rank of the space is the supremum of its point ranks](goal). -/
lemma spaceRank_eq_iSup_of_positive (w : X → ℕ∞) (hw : ∀ x, 0 < w x) :
    spaceRank w = ⨆ x : X, pointRank w x := by
  have hs : Function.support w = Set.univ := by
    ext x
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact ne_of_gt (hw x)
  have ho : IsOpen (Function.support w) := hs ▸ isOpen_univ
  have heq (x : Function.support w) :
      pointRank (fun y : Function.support w ↦ w y.1) x = pointRank w x.1 := by
    have hord : pointOrder (fun y : Function.support w ↦ w y.1) x =
        pointOrder w x.1 := by
      unfold pointOrder
      congr 1
      ext α
      change x ∈ weightStratum (fun y : Function.support w ↦ w y.1) α ↔
        x.1 ∈ weightStratum w α
      rw [weightStratum_open_preimage w _ ho]
      rfl
    simp only [pointRank, hord]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro x
    exact (heq x).le.trans (Ordinal.le_iSup _ x.1)
  · apply Ordinal.iSup_le
    intro x
    let y : Function.support w := ⟨x, ne_of_gt (hw x)⟩
    exact (heq y).symm.le.trans (Ordinal.le_iSup _ y)

-- @node: spaceRank_eq_lastStratumRank
/-- If [the space is second countable, locally compact, hereditarily Baire, and T₀, with
positive finite weights whose sum over any sequence's limits is at most the lower limit
of its weights](hyp:hX)
and [its length is the successor of β](hyp:hβ), then
[its rank equals the rank of its last stratum, at stage β](goal). -/
lemma spaceRank_eq_lastStratumRank (w : X → ℕ∞) (hX : PreliminarySpace X w)
    (β : Ordinal.{u}) (hβ : spaceLength w = β + 1) :
    spaceRank w = lastStratumRank w β := by
  classical
  have hs : Function.support w = Set.univ := by
    ext x
    exact iff_of_true (ne_of_gt (hX.positive x)) (Set.mem_univ x)
  have hopen : IsOpen (Function.support w) := hs ▸ isOpen_univ
  have hex : ∃ α : Ordinal.{u}, weightDerivative w α = ∅ := by
    obtain ⟨α, _, hα⟩ := weightDerivative_exhausts_countable w hX
    exact ⟨α, hα⟩
  have hsupport : weightDerivative (fun x : Function.support w ↦ w x.1)
      (spaceLength w) = ∅ := csInf_mem (support_derivative_exhausts w hex)
  rw [weightDerivative_open_preimage w _ hopen, hβ] at hsupport
  have hempty : weightDerivative w (β + 1) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx' : (⟨x, ne_of_gt (hX.positive x)⟩ : Function.support w) ∈
        Subtype.val ⁻¹' weightDerivative w (β + 1) := hx
    rw [hsupport] at hx'
    exact hx'
  have hnonempty : (weightDerivative w β).Nonempty := by
    by_contra h
    have hzero : weightDerivative w β = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hle : spaceLength w ≤ β := by
      apply csInf_le'
      change weightDerivative (fun x : Function.support w ↦ w x.1) β = ∅
      rw [weightDerivative_open_preimage w _ hopen, hzero]
      exact Set.preimage_empty
    rw [hβ] at hle
    exact (not_le_of_gt (lt_add_one β)) hle
  have hstratum : (weightStratum w β).Nonempty := by
    simpa only [weightStratum, hempty, Set.sdiff_empty] using hnonempty
  let : Nonempty (weightStratum w β) := hstratum.to_subtype
  rw [spaceRank_eq_iSup_of_positive w hX.positive, lastStratumRank, Ordinal.add_iSup]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro x
    obtain ⟨α, hα, hxα⟩ := exists_stratum_of_notMem_derivative w (β + 1) x
      (by simp only [hempty, Set.mem_empty_iff_false, not_false_eq_true])
    have hαle : α ≤ β := Order.lt_succ_iff.mp hα
    rw [pointRank, pointOrder_eq_of_mem_stratum w hxα]
    rcases lt_or_eq_of_le hαle with hlt | rfl
    · have hstep : omegaMul α + ((w x).toNat : Ordinal.{u}) < omegaMul (α + 1) := by
        unfold omegaMul
        rw [mul_add, mul_one]
        exact add_lt_add_right (Ordinal.natCast_lt_omega0 _) _
      have hmono : omegaMul (α + 1) ≤ omegaMul β :=
        mul_le_mul_right (Order.add_one_le_of_lt hlt) _
      obtain ⟨y, hy⟩ := hstratum
      exact (hstep.le.trans hmono).trans ((show omegaMul β ≤
        omegaMul β + ((w y).toNat : Ordinal.{u}) from le_self_add).trans
          (Ordinal.le_iSup _ (⟨y, hy⟩ : weightStratum w β)))
    · exact Ordinal.le_iSup _ (⟨x, hxα⟩ : weightStratum w α)
  · apply Ordinal.iSup_le
    intro x
    have hrank : pointRank w x.1 = omegaMul β + ((w x.1).toNat : Ordinal.{u}) := by
      rw [pointRank, pointOrder_eq_of_mem_stratum w x.2]
    exact hrank ▸ Ordinal.le_iSup (fun y : X ↦ pointRank w y) x.1

-- @node: lem:rank-neighborhood
/-- If [the space is second countable, locally compact, hereditarily Baire, and T₀, with
positive finite weights whose sum over any sequence's limits is at most the lower limit
of its weights](hyp:hX),
then [every point has an open neighborhood whose restricted space rank equals that point's
rank in the original space](goal). -/
lemma exists_open_rank_eq_pointRank (w : X → ℕ∞) (hX : PreliminarySpace X w)
    (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      spaceRank (fun y : U => w y.1) = pointRank w x := by
  obtain ⟨γ, _, hγ⟩ := weightDerivative_exhausts_countable w hX
  obtain ⟨α, _, hxα⟩ := exists_stratum_of_notMem_derivative w γ x (by simp [hγ])
  have hox : pointOrder w x = α := pointOrder_eq_of_mem_stratum w hxα
  have hxloc : x ∈ localConstancyLocus w (weightDerivative w α) := by
    rwa [← weightStratum_eq_localConstancyLocus]
  obtain ⟨_, U, hU, hxU, hc⟩ := (localConstancyLocus_iff _ _ _).mp hxloc
  have hnot (y : U) : y.1 ∉ weightDerivative w (α + 1) := by
    rw [weightDerivative_succ]
    rintro ⟨hyD, hyN⟩
    apply hyN
    apply (localConstancyLocus_iff _ _ _).mpr
    exact ⟨hyD, U, hU, y.2, fun z hz ↦ (hc z hz).trans (hc y.1 ⟨y.2, hyD⟩).symm⟩
  have hbound (y : U) : pointRank w y.1 ≤ pointRank w x := by
    obtain ⟨β, hβα, hyβ⟩ := exists_stratum_of_notMem_derivative w (α + 1) y.1 (hnot y)
    have hoy : pointOrder w y.1 = β := pointOrder_eq_of_mem_stratum w hyβ
    have hle : β ≤ α := Order.lt_succ_iff.mp hβα
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have hfinite : ((w y.1).toNat : Ordinal.{u}) < Ordinal.omega0 :=
        Ordinal.natCast_lt_omega0 _
      have hstep : omegaMul β + ((w y.1).toNat : Ordinal.{u}) < omegaMul (β + 1) := by
        unfold omegaMul
        rw [mul_add, mul_one]
        exact add_lt_add_right hfinite _
      have hmono : omegaMul (β + 1) ≤ omegaMul α :=
        mul_le_mul_right (Order.add_one_le_of_lt hlt) _
      unfold pointRank
      rw [hoy, hox]
      exact (hstep.le.trans hmono).trans (le_self_add)
    · have hw : w y.1 = w x := hc y.1 ⟨y.2, hyβ.1⟩
      simp only [pointRank, hoy, hox, hw]
      exact le_rfl
  refine ⟨U, hU, hxU, ?_⟩
  rw [spaceRank_eq_iSup_of_positive _ (fun y : U ↦ hX.positive y.1)]
  have hlocal := (open_locality w hX U hU).2.1
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro y
    rw [(hlocal y).2]
    exact hbound y
  · rw [← (hlocal ⟨x, hxU⟩).2]
    exact Ordinal.le_iSup (fun y : U ↦ pointRank (fun z : U ↦ w z.1) y) ⟨x, hxU⟩

-- @node: maximumWeight_mem_localConstancyLocus
/-- If [the space is second countable, locally compact, hereditarily Baire, and T₀, with
positive finite weights whose sum over any sequence's limits is at most the lower limit
of its weights](hyp:hX),
[a point belongs to a subset](hyp:hx), and [its weight is at least the weight of every point
in that subset](hyp:hmax), then [the weight is locally constant at that point relative to
the subset](goal). -/
lemma maximumWeight_mem_localConstancyLocus (w : X → ℕ∞)
    (hX : PreliminarySpace X w) (S : Set X) {x : X} (hx : x ∈ S)
    (hmax : ∀ y ∈ S, (w y).toNat ≤ (w x).toNat) :
    x ∈ localConstancyLocus w S := by
  have hpos : 0 < (w x).toNat := ENat.toNat_pos (ne_of_gt (hX.positive x)) (hX.finite x)
  let U : Set X := {y | (w y).toNat ≤ (w x).toNat - 1}ᶜ
  have hU : IsOpen U := (derivative_weight_sublevel_isClosed w hX _).isOpen_compl
  apply (localConstancyLocus_iff _ _ _).mpr
  refine ⟨hx, U, hU, ?_, ?_⟩
  · change ¬ (w x).toNat ≤ (w x).toNat - 1
    omega
  · intro y hy
    have hlo : ¬ (w y).toNat ≤ (w x).toNat - 1 := hy.1
    have hhi := hmax y hy.2
    have heq : (w y).toNat = (w x).toNat := by omega
    rw [← ENat.natCast_toNat (hX.finite y), ← ENat.natCast_toNat (hX.finite x), heq]

-- @node: finiteRange_derivative_values
/-- Suppose [the space is second countable, locally compact, hereditarily Baire, and T₀, with
positive finite weights whose sum over any sequence's limits is at most the lower limit
of its weights](hyp:hX)
and [a nonempty strictly increasing finite list contains every weight value](hyp:hvals).
Then [after k derivative steps, every surviving weight equals a list entry whose zero-based
index plus k is smaller than the list's length](goal). -/
lemma finiteRange_derivative_values (w : X → ℕ∞) (hX : PreliminarySpace X w)
    {N : ℕ} (v : Fin N → ℕ) (hvals : FiniteRangeValues w v) (k : ℕ) :
    ∀ x ∈ weightDerivative w (k : Ordinal.{u}),
      ∃ i : Fin N, i.val + k < N ∧ (w x).toNat = v i := by
  induction k with
  | zero =>
    intro x _
    obtain ⟨i, hi⟩ := hvals.2.2 x
    exact ⟨i, by omega, by rw [← hi, ENat.toNat_natCast]⟩
  | succ k ih =>
    intro x hx
    rw [Nat.cast_add, Nat.cast_one, weightDerivative_succ] at hx
    obtain ⟨i, hi, hwi⟩ := ih x hx.1
    refine ⟨i, ?_, hwi⟩
    by_contra hbad
    have hlocal : x ∈ localConstancyLocus w (weightDerivative w (k : Ordinal.{u})) := by
      apply maximumWeight_mem_localConstancyLocus w hX _ hx.1
      intro y hy
      obtain ⟨j, hj, hwj⟩ := ih y hy
      rw [hwj, hwi]
      apply hvals.1.monotone
      change j.val ≤ i.val
      omega
    exact hx.2 hlocal

-- @node: pointOrder_zero_iff_locallyConstant
/-- If [the space is second countable, locally compact, hereditarily Baire, and T₀, with
positive finite weights whose sum over any sequence's limits is at most the lower limit
of its weights](hyp:hX),
then [all point orders are zero if and only if the weight is locally constant](goal). -/
lemma pointOrder_zero_iff_locallyConstant (w : X → ℕ∞) (hX : PreliminarySpace X w) :
    (∀ x, pointOrder w x = 0) ↔ IsLocallyConstant w := by
  have hex : ∃ α : Ordinal.{u}, weightDerivative w α = ∅ := by
    obtain ⟨α, _, hα⟩ := weightDerivative_exhausts_countable w hX
    exact ⟨α, hα⟩
  constructor
  · intro ho
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨γ, hγ⟩ := hex
    obtain ⟨α, _, hxα⟩ := exists_stratum_of_notMem_derivative w γ x (by simp [hγ])
    have hα : α = 0 := (pointOrder_eq_of_mem_stratum w hxα).symm.trans (ho x)
    subst α
    rw [weightStratum_eq_localConstancyLocus, weightDerivative_zero] at hxα
    simpa [localConstancyLocus] using hxα.2
  · intro hloc x
    apply pointOrder_eq_of_mem_stratum
    rw [weightStratum_eq_localConstancyLocus, weightDerivative_zero]
    exact ⟨Set.mem_univ x, by simpa using hloc.eventually_eq x⟩

-- @node: prop:finite-range
/-- If [the space is second countable, locally compact, hereditarily Baire, and T₀, with
positive finite weights whose sum over any sequence's limits is at most the lower limit
of its weights](hyp:hX),
then [any nonempty increasing list of N natural numbers containing all weight values bounds
the length by N and the rank by ω · (N − 1) plus the first list entry; for every
positive natural number n, rank at most n is equivalent to local constancy and all weights
being at most n](goal). -/
lemma finite_range_bounds (w : X → ℕ∞) (hX : PreliminarySpace X w) :
    (∀ (N : ℕ) (v : Fin N → ℕ), ∀ hvals : FiniteRangeValues w v,
      spaceLength w ≤ (N : Ordinal.{u}) ∧
      spaceRank w ≤ omegaMul ((N - 1 : ℕ) : Ordinal.{u}) +
        (v ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hvals.2.1⟩ : Ordinal.{u})) ∧
    (∀ n : ℕ, FiniteRangeInteger n →
      (spaceRank w ≤ (n : Ordinal.{u}) ↔
        IsLocallyConstant w ∧ ∀ x, w x ≤ (n : ℕ∞))) := by
  constructor
  · intro N v hvals
    have hN : 1 ≤ N := hvals.2.1
    have hempty : weightDerivative w (N : Ordinal.{u}) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨i, hi, _⟩ := finiteRange_derivative_values w hX v hvals N x hx
      omega
    constructor
    · apply csInf_le'
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hx' := weightDerivative_pullback_subset w Subtype.val continuous_subtype_val
        (N : Ordinal.{u}) hx
      simp [hempty] at hx'
    · rw [spaceRank_eq_iSup_of_positive w hX.positive]
      apply Ordinal.iSup_le
      intro x
      obtain ⟨α, hα, hxα⟩ := exists_stratum_of_notMem_derivative w (N : Ordinal.{u}) x
        (by simp [hempty])
      have hcast : (N : Ordinal.{u}) = ((N - 1 : ℕ) : Ordinal.{u}) + 1 := by
        have hnat : N = N - 1 + 1 := by omega
        exact_mod_cast hnat
      have hle : α ≤ ((N - 1 : ℕ) : Ordinal.{u}) := by
        rw [hcast] at hα
        exact Order.lt_succ_iff.mp hα
      rw [pointRank, pointOrder_eq_of_mem_stratum w hxα]
      rcases lt_or_eq_of_le hle with hlt | rfl
      · have hstep : omegaMul α + ((w x).toNat : Ordinal.{u}) < omegaMul (α + 1) := by
          unfold omegaMul
          rw [mul_add, mul_one]
          exact add_lt_add_right (Ordinal.natCast_lt_omega0 _) _
        have hmono : omegaMul (α + 1) ≤ omegaMul ((N - 1 : ℕ) : Ordinal.{u}) :=
          mul_le_mul_right (Order.add_one_le_of_lt hlt) _
        exact (hstep.le.trans hmono).trans le_self_add
      · obtain ⟨i, hi, hwi⟩ := finiteRange_derivative_values w hX v hvals (N - 1) x hxα.1
        have hi0 : i = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩ := by
          apply Fin.ext
          dsimp
          omega
        rw [hwi, hi0]
  · intro n _hn
    rw [← pointOrder_zero_iff_locallyConstant w hX]
    have hrank := spaceRank_eq_iSup_of_positive w hX.positive
    constructor
    · intro hbound
      have hp (x : X) : pointRank w x ≤ (n : Ordinal.{u}) :=
        (hrank ▸ Ordinal.le_iSup (fun y : X ↦ pointRank w y) x).trans hbound
      have ho (x : X) : pointOrder w x = 0 := by
        by_contra hne
        have hone : (1 : Ordinal.{u}) ≤ pointOrder w x :=
          Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne)
        have hω : Ordinal.omega0 ≤ omegaMul (pointOrder w x) := by
          simpa [omegaMul] using (mul_le_mul_right hone Ordinal.omega0)
        have hbad := hω.trans ((show omegaMul (pointOrder w x) ≤ pointRank w x from
          le_self_add).trans (hp x))
        exact (not_le_of_gt (Ordinal.natCast_lt_omega0 n)) hbad
      refine ⟨ho, ?_⟩
      intro x
      have hb := hp x
      simp only [pointRank, ho x, omegaMul, mul_zero, zero_add] at hb
      have hnat : (w x).toNat ≤ n := by exact_mod_cast hb
      rw [← ENat.natCast_toNat (hX.finite x)]
      exact_mod_cast hnat
    · rintro ⟨ho, hw⟩
      rw [hrank]
      apply Ordinal.iSup_le
      intro x
      simp only [pointRank, ho x, omegaMul, mul_zero, zero_add]
      exact_mod_cast ENat.toNat_le_of_le_natCast (hw x)

end Papers.LiminaryCharacterization20261113

