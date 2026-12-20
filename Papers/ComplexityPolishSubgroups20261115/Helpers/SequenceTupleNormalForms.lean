module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRootRank
public import Papers.ComplexityPolishSubgroups20261115.TTheoremComplexity

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Order
open scoped Ordinal

variable (s : CofinalSystem)

/-- The ordinal entries of a source tuple after `k` successive predecessor steps. -/
def finiteTupleRanks (γ : CountableOrdinal) (k : ℕ) : List CountableOrdinal :=
  (List.range k).map (finiteStageIndex γ)

@[simp] theorem finiteTupleRanks_zero (γ : CountableOrdinal) : finiteTupleRanks γ 0 = [] := rfl

@[simp] theorem finiteTupleRanks_length (γ : CountableOrdinal) (k : ℕ) :
    (finiteTupleRanks γ k).length = k := by
  simp [finiteTupleRanks]

theorem finiteTupleRanks_getElem_val (γ : CountableOrdinal) (k i : ℕ) (hi : i < k) :
    ((finiteTupleRanks γ k)[i]'(by simpa using hi)).val = γ.val + (i : Ordinal) := by
  simp [finiteTupleRanks]

theorem finiteTupleRanks_succ (γ : CountableOrdinal) (k : ℕ) :
    finiteTupleRanks γ k.succ = finiteTupleRanks γ k ++ [finiteStageIndex γ k] := by
  simp only [finiteTupleRanks, List.range_succ, List.map_append, List.map_cons, List.map_nil]

private theorem finiteStageIndex_succ_gt (γ : CountableOrdinal) (k : ℕ) :
    γ.val < (finiteStageIndex γ k.succ).val := by
  have h : (0 : Ordinal) < (k.succ : Ordinal) := by exact_mod_cast Nat.succ_pos k
  simpa only [finiteStageIndex_val, add_zero] using (add_lt_add_iff_left γ.val).2 h

private theorem finitePath_at_layer_iff (γ : CountableOrdinal) (k : ℕ) (p : List ℕ) :
    (s.Valid (finiteStageIndex γ k) p ∧ s.pathLevel (finiteStageIndex γ k) p = γ) ↔
      p.length = k := by
  induction k generalizing p with
  | zero =>
    rw [finiteStageIndex_zero]
    constructor
    · rintro ⟨hValid, hLevel⟩
      apply List.length_eq_zero_iff.mpr
      by_contra hNonempty
      exact (ne_of_lt (s.pathLevel_lt_start_of_ne_nil γ p hValid hNonempty))
        (congrArg Subtype.val hLevel)
    · intro hLength
      rw [List.length_eq_zero_iff.mp hLength]
      exact ⟨trivial, rfl⟩
  | succ k ih =>
    have hPositive : (finiteStageIndex γ k.succ).val ≠ 0 :=
      ne_of_gt (zero_le.trans_lt (finiteStageIndex_succ_gt γ k))
    cases p with
    | nil =>
      constructor
      · rintro ⟨_, hLevel⟩
        exact ((ne_of_gt (finiteStageIndex_succ_gt γ k)) (congrArg Subtype.val hLevel)).elim
      · simp
    | cons n p =>
      have hChild : s.childLevel (finiteStageIndex γ k.succ) n = finiteStageIndex γ k := by
        rw [finiteStageIndex_succ, s.child_succ]
      constructor
      · rintro ⟨⟨_, hValid⟩, hLevel⟩
        change s.Valid (s.childLevel (finiteStageIndex γ k.succ) n) p at hValid
        change s.pathLevel (s.childLevel (finiteStageIndex γ k.succ) n) p = γ at hLevel
        rw [hChild] at hValid hLevel
        exact congrArg Nat.succ ((ih p).mp ⟨hValid, hLevel⟩)
      · intro hLength
        obtain ⟨hValid, hLevel⟩ := (ih p).mpr (Nat.succ.inj hLength)
        rw [← hChild] at hValid hLevel
        exact ⟨⟨hPositive, hValid⟩, hLevel⟩

private theorem finitePath_ranks_of_length (γ : CountableOrdinal) (k : ℕ) (p : List ℕ)
    (hLength : p.length = k) :
    (s.pathRanks (finiteStageIndex γ k) p).reverse = finiteTupleRanks γ k := by
  induction k generalizing p with
  | zero =>
    rw [List.length_eq_zero_iff.mp hLength]
    rfl
  | succ k ih =>
    cases p with
    | nil => simp at hLength
    | cons n p =>
      have hp : p.length = k := Nat.succ.inj hLength
      rw [finiteStageIndex_succ]
      simp only [pathRanks, s.child_succ, List.reverse_cons, ih p hp, finiteTupleRanks_succ]

/-- The source layer at height `γ + k` consists of arbitrary natural tuples of length `k`,
paired with the ranks `γ` through `γ + k - 1`. At `k = 0` this is the root. -/
theorem tupleAt_add_nat_iff (γ : CountableOrdinal) (k : ℕ)
    (ns : List ℕ) (bs : List CountableOrdinal) :
    s.TupleAt (finiteStageIndex γ k) γ ns bs ↔
      ns.length = k ∧ bs = finiteTupleRanks γ k := by
  rw [s.tupleAt_iff_path]
  constructor
  · rintro ⟨p, hp, hLevel, rfl, hRanks⟩
    have hLength := (s.finitePath_at_layer_iff γ k p).mp ⟨hp, hLevel⟩
    exact ⟨by simpa using hLength, hRanks.symm.trans (s.finitePath_ranks_of_length γ k p hLength)⟩
  · rintro ⟨hLength, rfl⟩
    have hReverse : ns.reverse.length = k := by simpa using hLength
    obtain ⟨hp, hLevel⟩ := (s.finitePath_at_layer_iff γ k ns.reverse).mpr hReverse
    exact ⟨ns.reverse, hp, hLevel, List.reverse_reverse ns,
      s.finitePath_ranks_of_length γ k ns.reverse hReverse⟩

/-- The actual countable ordinal `γ + ω`. -/
def addOmega (γ : CountableOrdinal) : CountableOrdinal :=
  γ.add ⟨ω, Ordinal.omega0_lt_omega_one⟩

@[simp] theorem addOmega_val (γ : CountableOrdinal) : (addOmega γ).val = γ.val + ω := rfl

private theorem lt_addOmega (γ : CountableOrdinal) : γ.val < (addOmega γ).val := by
  simpa only [addOmega_val, add_zero] using
    (add_lt_add_iff_left γ.val).2 Ordinal.omega0_pos

/-- A selected child at height `γ + ω` is at least `γ` precisely when its height is
`γ + k` for some finite offset `k`. The cofinal sequence may start below `γ`. -/
theorem omegaChild_has_finite_offset_iff (γ : CountableOrdinal) (n : ℕ) :
    γ.val ≤ (s.childLevel (addOmega γ) n).val ↔
      ∃ k : ℕ, s.childLevel (addOmega γ) n = finiteStageIndex γ k := by
  let δ := s.childLevel (addOmega γ) n
  change γ.val ≤ δ.val ↔ ∃ k : ℕ, δ = finiteStageIndex γ k
  constructor
  · intro hLower
    have hPositive : (addOmega γ).val ≠ 0 := ne_of_gt (zero_le.trans_lt (lt_addOmega γ))
    have hUpper := s.childLevel_lt (addOmega γ) hPositive n
    have hDecompose := Ordinal.add_sub_cancel_of_le hLower
    have hFinite : δ.val - γ.val < ω := (add_lt_add_iff_left γ.val).mp (by
      rw [hDecompose]
      exact hUpper)
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hFinite
    refine ⟨k, Subtype.ext ?_⟩
    rw [finiteStageIndex_val, ← hk, hDecompose]
  · rintro ⟨k, hk⟩
    rw [hk, finiteStageIndex_val]
    exact le_self_add

/-- The source layer at height `γ + ω`. Its last natural coordinate `n` selects
a cofinal child of height `γ + k`, and the preceding natural tuple has length `k`. -/
theorem tupleAt_add_omega_iff (γ : CountableOrdinal) (ns : List ℕ) (bs : List CountableOrdinal) :
    s.TupleAt (addOmega γ) γ ns bs ↔
      ∃ (n k : ℕ) (lower : List ℕ), ns = lower ++ [n] ∧ lower.length = k ∧
        s.childLevel (addOmega γ) n = finiteStageIndex γ k ∧
        bs = finiteTupleRanks γ k.succ := by
  have hPositive : (addOmega γ).val ≠ 0 := ne_of_gt (zero_le.trans_lt (lt_addOmega γ))
  constructor
  · intro hTuple
    obtain ⟨p, hValid, hLevel, hNs, hBs⟩ := s.exists_path_of_tupleAt hTuple
    cases p with
    | nil => exact ((ne_of_gt (lt_addOmega γ)) (congrArg Subtype.val hLevel)).elim
    | cons n p =>
      have hp : s.Valid (s.childLevel (addOmega γ) n) p := hValid.2
      have hr : s.pathLevel (s.childLevel (addOmega γ) n) p = γ := hLevel
      have hLower := s.pathLevel_le_start _ p hp
      rw [hr] at hLower
      obtain ⟨k, hChild⟩ := (s.omegaChild_has_finite_offset_iff γ n).mp hLower
      rw [hChild] at hp hr
      have hLength := (s.finitePath_at_layer_iff γ k p).mp ⟨hp, hr⟩
      refine ⟨n, k, p.reverse, ?_, by simpa using hLength, hChild, ?_⟩
      · simpa only [List.reverse_cons] using hNs.symm
      · rw [← hBs, pathRanks, hChild, List.reverse_cons, finiteTupleRanks_succ,
          s.finitePath_ranks_of_length γ k p hLength]
  · rintro ⟨n, k, lower, rfl, hLength, hChild, rfl⟩
    have hLower : s.TupleAt (finiteStageIndex γ k) γ lower (finiteTupleRanks γ k) :=
      (s.tupleAt_add_nat_iff γ k lower (finiteTupleRanks γ k)).mpr ⟨hLength, rfl⟩
    have hChildTuple : s.TupleAt (s.childLevel (addOmega γ) n) γ lower (finiteTupleRanks γ k) := by
      rwa [hChild]
    rw [finiteTupleRanks_succ, ← hChild]
    exact TupleAt.extend hPositive n hChildTuple

/-- At layer zero the source tuples are exactly the reversals of the actual leaf
paths and their successive ranks. This includes the root at height zero. -/
theorem tupleAt_zero_iff_leaf (α : CountableOrdinal) (ns : List ℕ) (bs : List CountableOrdinal) :
    s.TupleAt α CountableOrdinal.zero ns bs ↔
      ∃ u : s.Leaf α, u.val.val.reverse = ns ∧ (s.pathRanks α u.val.val).reverse = bs := by
  rw [s.tupleAt_iff_path]
  constructor
  · rintro ⟨p, hValid, hLevel, hNs, hBs⟩
    exact ⟨⟨⟨p, hValid⟩, congrArg Subtype.val hLevel⟩, hNs, hBs⟩
  · rintro ⟨u, hNs, hBs⟩
    exact ⟨u.val.val, u.val.property, Subtype.ext u.property, hNs, hBs⟩

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
