module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.Solecki
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelMonotonicity

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Order
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Stage zero has the sharp multiplicative bound because its carrier is the ambient closure. -/
theorem soleckiStage_zero_isPi_one (H : PolishSubgroup G) :
    BorelHierarchy.IsPi G 1 ((soleckiStage H
      (⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩ : CountableOrdinal)).subgroup :
        Set G) := by
  rw [soleckiStage_zero_subgroup]
  exact (BorelHierarchy.isPi_one_iff G).mpr H.subgroup.isClosed_topologicalClosure

/-- Intersecting the actual cofinal sequence of stages yields the sharp multiplicative
bound at a limit. Each predecessor may have its weaker successor-sized upper bound. -/
theorem soleckiStage_limit_isPi_of_earlier (H : PolishSubgroup G) (a : CountableOrdinal)
    (ha : IsSuccLimit a.val) (hEarlier : ∀ b : CountableOrdinal, b.val < a.val →
      BorelHierarchy.IsPi G (1 + b.val + 1) ((soleckiStage H b).subgroup : Set G)) :
    BorelHierarchy.IsPi G (1 + a.val) ((soleckiStage H a).subgroup : Set G) := by
  let b := SequenceGroups.chosenCofinalSystem.childLevel a
  have hb (n : ℕ) : (b n).val < a.val :=
    SequenceGroups.chosenCofinalSystem.childLevel_lt a ha.ne_bot n
  have hRank (n : ℕ) : (1 + (b n).val + 1 + 1 : Ordinal.{0}) < 1 + a.val := by
    have hSucc : (b n).val + 1 < a.val := by simpa only [succ_eq_add_one] using ha.succ_lt (hb n)
    have hNext : (b n).val + 1 + 1 < a.val := by
      simpa only [succ_eq_add_one] using ha.succ_lt hSucc
    simpa only [add_assoc] using (add_lt_add_iff_left (1 : Ordinal.{0})).mpr hNext
  rw [soleckiStage_limit_stage H a ha, PolishSubgroup.intersection_subgroup, Subgroup.coe_iInf]
  change BorelHierarchy.IsSigma G (1 + a.val)
    (⋂ n, ((soleckiStage H (b n)).subgroup : Set G))ᶜ
  rw [compl_iInter]
  refine BorelHierarchy.IsSigma.lowerUnion (fun n ↦ 1 + (b n).val + 1 + 1)
    (fun n ↦ ((soleckiStage H (b n)).subgroup : Set G)ᶜ)
    (fun n ↦ ⟨(show 0 ≤ 1 + (b n).val + 1 from bot_le).trans_lt (lt_add_one _), hRank n⟩) ?_
  intro n
  exact BorelHierarchy.IsSigma.compl_at G (hEarlier (b n) (hb n))
    ((show 0 ≤ 1 + (b n).val from bot_le).trans_lt (lt_add_one _)) (lt_add_one _)

end Papers.ComplexityPolishSubgroups20261115
