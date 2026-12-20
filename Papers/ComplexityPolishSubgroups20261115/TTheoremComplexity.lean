module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiTwoStageClassification

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Order BorelHierarchy FractionalOrdinal CosetComplexity
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

def finiteStageIndex (a : CountableOrdinal) (n : ℕ) : CountableOrdinal :=
  a.add ⟨n, (Ordinal.natCast_lt_omega0 n).trans Ordinal.omega0_lt_omega_one⟩

@[simp] theorem finiteStageIndex_val (a : CountableOrdinal) (n : ℕ) :
    (finiteStageIndex a n).val = a.val + (n : Ordinal.{0}) := rfl

@[simp] theorem finiteStageIndex_zero (a : CountableOrdinal) : finiteStageIndex a 0 = a := by
  apply Subtype.ext
  simp

theorem finiteStageIndex_succ (a : CountableOrdinal) (n : ℕ) :
    finiteStageIndex a n.succ = (finiteStageIndex a n).succ := by
  apply Subtype.ext
  simp [Nat.cast_succ, add_assoc]

-- @node: def:complexity-terminal-stages
noncomputable def complexityLastStage (H : PolishSubgroup G) (a : CountableOrdinal) (n : ℕ) :
    PolishSubgroup G :=
  soleckiStage H (finiteStageIndex a (n - 1))

-- @node: def:complexity-two-stage-test
noncomputable def complexityEarlierStage (H : PolishSubgroup G) (a : CountableOrdinal) (n : ℕ) :
    PolishSubgroup G :=
  soleckiStage H (finiteStageIndex a (n - 2))

private theorem terminal_successor (a : CountableOrdinal) (n : ℕ) :
    successorRank (finiteStageIndex a n.succ).val = 1 + (finiteStageIndex a n).val + 2 := by
  rw [finiteStageIndex_succ, CountableOrdinal.succ_val, successorRank]
  simp only [add_assoc, one_add_one_eq_two]

/-- The full relative-stage classification, with the stated exact ambient
pointclass and least fractional index in each of the printed cases. -/
-- @node: thm:theorem-complexity
theorem theorem_complexity (H : PolishSubgroup G) (hNonopen : ¬ IsOpen (H.subgroup : Set G))
    (a0 : CountableOrdinal) (ha0 : a0.val = 0 ∨ IsSuccLimit a0.val) (n : ℕ)
    (hRank : soleckiRank H = a0.val + (n : Ordinal.{0})) :
    let a := finiteStageIndex a0 n
    let d := finiteStageIndex a0 (n - 1)
    let p := finiteStageIndex a0 (n - 2)
    let S := complexityLastStage H a0 n
    let T := complexityEarlierStage H a0 n
    let relD := @IsDifferencePi S.subgroup S.topology 2 (S.subgroup.subtype ⁻¹' (H.subgroup : Set G))
    let relA := @IsSigma S.subgroup S.topology 2 (S.subgroup.subtype ⁻¹' (H.subgroup : Set G))
    let earlyA := @IsSigma T.subgroup T.topology 3 (T.subgroup.subtype ⁻¹' (H.subgroup : Set G))
    (n = 0 → cosetBorelIndex H = whole a0 ∧ IsPi G (1 + a0.val) (H.subgroup : Set G) ∧
      ¬ IsSigma G (1 + a0.val) (H.subgroup : Set G)) ∧
    (1 ≤ n →
      (¬ relD → cosetBorelIndex H = whole a ∧
        IsPi G (successorRank a.val) (H.subgroup : Set G) ∧
        ¬ IsSigma G (successorRank a.val) (H.subgroup : Set G)) ∧
      (relD → ¬ relA → IsDifferencePi G (successorRank d.val) (H.subgroup : Set G) ∧
        ¬ IsDifferencePi G (successorRank d.val) (H.subgroup : Set G)ᶜ ∧
        (n = 1 → cosetBorelIndex H = upper a0) ∧ (2 ≤ n → cosetBorelIndex H = half d)) ∧
      (n = 1 → relA → cosetBorelIndex H = half a0 ∧
        IsSigma G (successorRank a0.val) (H.subgroup : Set G) ∧
        ¬ IsPi G (successorRank a0.val) (H.subgroup : Set G)) ∧
      (2 ≤ n → relA →
        (earlyA → cosetBorelIndex H = nextLower p ∧
          IsSigma G (successorRank d.val) (H.subgroup : Set G) ∧
          ¬ IsPi G (successorRank d.val) (H.subgroup : Set G)) ∧
        (¬ earlyA → cosetBorelIndex H = half d ∧
          IsDifferencePi G (successorRank d.val) (H.subgroup : Set G) ∧
          ¬ IsDifferencePi G (successorRank d.val) (H.subgroup : Set G)ᶜ)) ∧
      (@NonarchimedeanGroup H.subgroup _ H.topology →
        (relD → relA) ∧ (2 ≤ n → ¬ earlyA))) := by
  dsimp only
  constructor
  · rintro rfl
    exact soleckiLimit_exact_ambient_pi H hNonopen a0 ha0 (by simpa using hRank)
  · intro hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let d := finiteStageIndex a0 m
    have hd : soleckiRank H = d.val + 1 := by
      simpa only [d, Nat.cast_succ, finiteStageIndex_val, add_assoc] using hRank
    simp only [Nat.succ_sub_one, complexityLastStage, complexityEarlierStage]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h
      rw [terminal_successor a0 m, finiteStageIndex_succ a0 m]
      exact soleckiSuccessor_exact_pi_of_not_relative_difference H d hd h
    · intro hD hA
      obtain ⟨hDiff, hNotDual⟩ := soleckiSuccessor_difference_of_relative_difference H d hd hD hA
      obtain ⟨hSucc, hNo⟩ := soleckiSuccessor_index_of_relative_difference H d hd hD hA
      refine ⟨hDiff, hNotDual, ?_, ?_⟩
      · intro hm
        have hZero : m = 0 := Nat.succ.inj hm
        have he : d = a0 := by simp [d, hZero]
        have hns : ¬ ∃ b : Ordinal.{0}, d.val = b + 1 := by
          rw [he]
          rintro ⟨b, hb⟩
          rcases ha0 with hz | hl
          · exact (ne_of_gt ((show (0 : Ordinal.{0}) ≤ b from bot_le).trans_lt (lt_add_one b)))
              (hb.symm.trans hz)
          · have hStrict := hl.succ_lt (hb ▸ lt_add_one b)
            exact (lt_irrefl a0.val) (by simpa only [succ_eq_add_one, ← hb] using hStrict)
        simpa only [he] using hNo hns
      · intro hm
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        exact hSucc ⟨(finiteStageIndex a0 k).val, by simp [d, hk, finiteStageIndex_succ]⟩
    · intro hm hA
      have hZero : m = 0 := Nat.succ.inj hm
      have he : d = a0 := by simp [d, hZero]
      exact soleckiSuccessor_exact_sigma_of_nonsuccessor_relative_sigma H a0 ha0
        (he ▸ hd) (he ▸ hA)
    · intro hm hA
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      let b := finiteStageIndex a0 k
      have hds : d = b.succ := finiteStageIndex_succ a0 k
      have hRank' : soleckiRank H = b.succ.val + 1 := hds ▸ hd
      have hCut : k.succ.succ - 2 = k := by omega
      constructor
      · intro hTest
        change sourceInStageSigma H (finiteStageIndex a0 (k.succ.succ - 2)) 3 at hTest
        rw [hCut] at hTest
        simp only [hCut, terminal_successor a0 k]
        exact soleckiSuccessor_exact_additive_of_two_stage_test H b hRank' hTest
      · intro hTest
        change ¬ sourceInStageSigma H (finiteStageIndex a0 (k.succ.succ - 2)) 3 at hTest
        rw [hCut] at hTest
        rw [finiteStageIndex_succ a0 k]
        exact soleckiSuccessor_exact_difference_of_failed_two_stage_test H b hRank' (hds ▸ hA) hTest
    · intro hNA
      refine ⟨nonarchimedean_sourceInStage_difference_implies_sigma_two H hNA d, ?_⟩
      intro hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      let b := finiteStageIndex a0 k
      have hds : d = b.succ := finiteStageIndex_succ a0 k
      have hCut : k.succ.succ - 2 = k := by omega
      change ¬ sourceInStageSigma H (finiteStageIndex a0 (k.succ.succ - 2)) 3
      rw [hCut]
      exact nonarchimedean_not_two_stage_test_at_exact_rank H hNA b (hds ▸ hd)

end Papers.ComplexityPolishSubgroups20261115
