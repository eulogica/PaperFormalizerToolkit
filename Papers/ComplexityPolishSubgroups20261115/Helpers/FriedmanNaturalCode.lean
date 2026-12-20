module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.MembershipCodeNormalize

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.MembershipCode

open Order Topology
open scoped Ordinal Cardinal

/-- The finite ordinal `n`, represented by its membership relation with root `n`. -/
def naturalCode (n : ℕ) : MembershipCode :=
  ((fun k ↦ decide (k ≤ n), n), fun k l ↦ decide (k < l ∧ l ≤ n))

@[simp] theorem naturalCode_root (n : ℕ) : (naturalCode n).root = n := rfl

@[simp] theorem naturalCode_active (n k : ℕ) : (naturalCode n).active k ↔ k ≤ n := by
  simp [naturalCode, active]

@[simp] theorem naturalCode_edge (n k l : ℕ) : (naturalCode n).edge k l ↔ k < l ∧ l ≤ n := by
  simp [naturalCode, edge]

theorem continuous_naturalCode : Continuous naturalCode := continuous_of_discreteTopology

private theorem naturalCode_wellFounded (n : ℕ) : WellFounded (naturalCode n).edge :=
  Nat.lt_wfRel.2.mono (fun k l he ↦ ((naturalCode_edge n k l).mp he).1)

private theorem naturalCode_rank (n k : ℕ) (hk : k ≤ n) :
    ((naturalCode_wellFounded n).apply k).rank = (k : Ordinal.{0}) := by
  revert hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro hk
      rw [Acc.rank_eq]
      apply le_antisymm
      · apply Ordinal.iSup_le
        intro j
        have hj := ((naturalCode_edge n j.val k).mp j.property).1
        have he : (((naturalCode_wellFounded n).apply k).inv j.property).rank = (j.val : Ordinal.{0}) :=
          ih j.val hj (hj.le.trans hk)
        rw [he]
        exact Order.succ_le_iff.mpr (by exact_mod_cast hj)
      · cases k with
        | zero => simp
        | succ k =>
            let j : {j // (naturalCode n).edge j (k + 1)} :=
              ⟨k, (naturalCode_edge n _ _).mpr ⟨Nat.lt_succ_self k, hk⟩⟩
            have hI := Ordinal.le_iSup (fun j : {j // (naturalCode n).edge j (k + 1)} ↦
              Order.succ (((naturalCode_wellFounded n).apply (k + 1)).inv j.property).rank) j
            have he : (((naturalCode_wellFounded n).apply (k + 1)).inv j.property).rank = (k : Ordinal.{0}) :=
              ih k (Nat.lt_succ_self k) ((Nat.le_succ k).trans hk)
            simpa only [he, Ordinal.natCast_succ] using hI

/-- The first rank bound for this hierarchy is the countable ordinal ω. -/
def friedmanBaseRank : CountableOrdinal := ⟨ω, Ordinal.omega0_lt_omega_one⟩

theorem rawValid_naturalCode (n : ℕ) : (naturalCode n).RawValid friedmanBaseRank := by
  refine ⟨(naturalCode_active n n).mpr le_rfl, ?_, ?_, ?_⟩
  · intro k l he
    obtain ⟨hkl, hln⟩ := (naturalCode_edge n k l).mp he
    exact ⟨(naturalCode_active n k).mpr (hkl.le.trans hln), (naturalCode_active n l).mpr hln⟩
  · intro k hk
    have hkn := (naturalCode_active n k).mp hk
    apply (relationRankBelow_iff_rank_lt _ _ _).mpr
    exact ⟨(naturalCode_wellFounded n).apply k, naturalCode_rank n k hkn ▸ Ordinal.natCast_lt_omega0 k⟩
  · intro k hk
    change Relation.ReflTransGen (naturalCode n).edge k n
    obtain hlt | rfl := ((naturalCode_active n k).mp hk).lt_or_eq
    · exact .single ((naturalCode_edge n k n).mpr ⟨hlt, le_rfl⟩)
    · exact .refl

theorem collapse_naturalCode_rank (n : ℕ) :
    (relationCollapse (rawValid_naturalCode n).wellFounded (naturalCode n).root).rank = (n : Ordinal.{0}) := by
  rw [naturalCode_root, rank_relationCollapse]
  exact naturalCode_rank n n le_rfl

theorem collapse_naturalCode_eq_iff (n m : ℕ) :
    relationCollapse (rawValid_naturalCode n).wellFounded (naturalCode n).root =
      relationCollapse (rawValid_naturalCode m).wellFounded (naturalCode m).root ↔ n = m := by
  constructor
  · intro he
    have h := congrArg ZFSet.rank he
    rw [collapse_naturalCode_rank, collapse_naturalCode_rank] at h
    exact_mod_cast h
  · rintro rfl
    rfl

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.MembershipCode
