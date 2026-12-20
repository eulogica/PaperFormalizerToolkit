module

public import Mathlib.Algebra.Order.SuccPred
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Order.SuccPred.Limit
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.Principal

/-!
# Paired ordinal indices for the two active sides

Successor stages are scheduled at 2 * β + 1 on the left and
2 * β + 2 on the right. These maps are disjoint, cover all successor
ordinals, and each is strictly cofinal below every nonzero limit ordinal.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Order

/-- The left-side stage paired with the ordinal β. -/
def pairedLeftStageIndex (β : Ordinal) : Ordinal := (2 : Ordinal) * β + 1

/-- The right-side stage paired with the ordinal β. -/
def pairedRightStageIndex (β : Ordinal) : Ordinal := (2 : Ordinal) * β + 2

private theorem pairedTwoPos : (0 : Ordinal) < 2 :=
  zero_lt_one.trans one_lt_two

private theorem pairedTwoLtOmega : (2 : Ordinal) < Ordinal.omega0 :=
  Ordinal.natCast_lt_omega0 2

/-- Left phase indices are successor ordinals. -/
theorem pairedLeftStageIndex_eq_succ (β : Ordinal) :
    pairedLeftStageIndex β = Order.succ ((2 : Ordinal) * β) := by
  simp [pairedLeftStageIndex, Order.succ_eq_add_one]

/-- Right phase indices are the successors of their paired left indices. -/
theorem pairedRightStageIndex_eq_succ (β : Ordinal) :
    pairedRightStageIndex β = Order.succ (pairedLeftStageIndex β) := by
  change (2 : Ordinal) * β + 2 = Order.succ ((2 : Ordinal) * β + 1)
  rw [Order.succ_eq_add_one]
  calc
    (2 : Ordinal) * β + 2 = (2 : Ordinal) * β + (1 + 1) := by
      rw [one_add_one_eq_two]
    _ = ((2 : Ordinal) * β + 1) + 1 := (add_assoc _ _ _).symm

/-- The right phase is the next left-multiplication block. -/
theorem pairedRightStageIndex_eq_two_mul_succ (β : Ordinal) :
    pairedRightStageIndex β = (2 : Ordinal) * Order.succ β := by
  simpa only [pairedRightStageIndex] using (Ordinal.mul_succ (2 : Ordinal) β).symm

/-- Consecutive indices within one pair are strictly ordered. -/
theorem pairedLeftStageIndex_lt_right (β : Ordinal) :
    pairedLeftStageIndex β < pairedRightStageIndex β := by
  rw [pairedRightStageIndex_eq_succ]
  exact Order.lt_succ _

/-- The left phase is strictly increasing. -/
theorem pairedLeftStageIndex_strictMono : StrictMono pairedLeftStageIndex := by
  intro α β hαβ
  calc
    pairedLeftStageIndex α = Order.succ ((2 : Ordinal) * α) :=
      pairedLeftStageIndex_eq_succ α
    _ < Order.succ ((2 : Ordinal) * β) :=
      Order.succ_strictMono <|
        (Ordinal.isNormal_mul_right pairedTwoPos).strictMono hαβ
    _ = pairedLeftStageIndex β := (pairedLeftStageIndex_eq_succ β).symm

/-- The right phase is strictly increasing. -/
theorem pairedRightStageIndex_strictMono : StrictMono pairedRightStageIndex := by
  intro α β hαβ
  calc
    pairedRightStageIndex α = Order.succ (pairedLeftStageIndex α) :=
      pairedRightStageIndex_eq_succ α
    _ < Order.succ (pairedLeftStageIndex β) :=
      Order.succ_strictMono (pairedLeftStageIndex_strictMono hαβ)
    _ = pairedRightStageIndex β := (pairedRightStageIndex_eq_succ β).symm

/-- Each phase map is injective. -/
theorem pairedLeftStageIndex_injective : Function.Injective pairedLeftStageIndex :=
  pairedLeftStageIndex_strictMono.injective

theorem pairedRightStageIndex_injective : Function.Injective pairedRightStageIndex :=
  pairedRightStageIndex_strictMono.injective

/-- On a nonzero limit ordinal, left multiplication by two fixes the bound. -/
theorem two_mul_eq_self_of_isSuccLimit {η : Ordinal} (hη : Order.IsSuccLimit η) :
    (2 : Ordinal) * η = η := by
  exact Ordinal.mul_omega0_dvd pairedTwoPos pairedTwoLtOmega
    (Ordinal.isSuccPrelimit_iff_omega0_dvd.mp hη.isSuccPrelimit)

/-- Both indices in a pair remain below any nonzero limit bound. -/
theorem pairedStageIndices_lt_of_isSuccLimit {η β : Ordinal}
    (hη : Order.IsSuccLimit η) (hβ : β < η) :
    pairedLeftStageIndex β < η ∧ pairedRightStageIndex β < η := by
  have hsucc : Order.succ β < η := hη.succ_lt hβ
  have hmul : (2 : Ordinal) * Order.succ β < (2 : Ordinal) * η :=
    (Ordinal.isNormal_mul_right pairedTwoPos).strictMono hsucc
  have hright : pairedRightStageIndex β < η := by
    rw [pairedRightStageIndex_eq_two_mul_succ]
    exact hmul.trans_eq (two_mul_eq_self_of_isSuccLimit hη)
  exact ⟨(pairedLeftStageIndex_lt_right β).trans hright, hright⟩

/-- Every ordinal is strictly below its paired left index. -/
theorem ordinal_lt_pairedLeftStageIndex (β : Ordinal) : β < pairedLeftStageIndex β := by
  calc
    β ≤ (2 : Ordinal) * β := Ordinal.le_mul_right β pairedTwoPos
    _ < Order.succ ((2 : Ordinal) * β) := Order.lt_succ _
    _ = pairedLeftStageIndex β := (pairedLeftStageIndex_eq_succ β).symm

/-- The left indices are strictly cofinal below every nonzero limit ordinal. -/
theorem pairedLeftStageIndex_strictly_cofinal_below (η : Ordinal)
    (hη : Order.IsSuccLimit η) :
    ∀ α < η, ∃ β < η, α < pairedLeftStageIndex β := by
  intro α hα
  exact ⟨α, hα, ordinal_lt_pairedLeftStageIndex α⟩

/-- The right indices are strictly cofinal below every nonzero limit ordinal. -/
theorem pairedRightStageIndex_strictly_cofinal_below (η : Ordinal)
    (hη : Order.IsSuccLimit η) :
    ∀ α < η, ∃ β < η, α < pairedRightStageIndex β := by
  intro α hα
  refine ⟨α, hα, ?_⟩
  exact (ordinal_lt_pairedLeftStageIndex α).trans (pairedLeftStageIndex_lt_right α)

/-- The left phase indices have residue one modulo two. -/
theorem pairedLeftStageIndex_mod_two (β : Ordinal) :
    pairedLeftStageIndex β % 2 = 1 := by
  rw [pairedLeftStageIndex, Ordinal.mul_add_mod_self]
  exact Ordinal.mod_eq_of_lt one_lt_two

/-- The right phase indices have residue zero modulo two. -/
theorem pairedRightStageIndex_mod_two (β : Ordinal) :
    pairedRightStageIndex β % 2 = 0 := by
  rw [pairedRightStageIndex_eq_two_mul_succ]
  exact Ordinal.mul_mod (2 : Ordinal) (Order.succ β)

/-- A left phase index never equals a right phase index. -/
theorem pairedLeftStageIndex_ne_right (α β : Ordinal) :
    pairedLeftStageIndex α ≠ pairedRightStageIndex β := by
  intro h
  have hmod := congrArg (fun γ : Ordinal => γ % 2) h
  rw [pairedLeftStageIndex_mod_two, pairedRightStageIndex_mod_two] at hmod
  exact one_ne_zero hmod

/-- The images of the two phase maps are disjoint. -/
theorem pairedStageIndex_ranges_disjoint :
    Disjoint (Set.range pairedLeftStageIndex) (Set.range pairedRightStageIndex) := by
  rw [Set.disjoint_left]
  intro γ hγ
  rcases hγ with ⟨α, rfl⟩
  rintro ⟨β, hEq⟩
  exact pairedLeftStageIndex_ne_right α β hEq.symm

/-- The remainder on division by two is either zero or one. -/
private theorem mod_two_eq_zero_or_one (α : Ordinal) :
    α % 2 = 0 ∨ α % 2 = 1 := by
  have hlt : α % 2 < 2 := Ordinal.mod_lt α (ne_of_gt pairedTwoPos)
  exact Order.le_one_iff.mp (Order.lt_two_iff.mp hlt)

/-- Every non-prelimit ordinal, hence every successor ordinal, belongs to one of
the two phase ranges. The quotient and remainder are those of ordinal division by two. -/
theorem exists_pairedStageIndex_of_not_isSuccPrelimit {α : Ordinal}
    (hα : ¬ Order.IsSuccPrelimit α) :
    ∃ β, α = pairedLeftStageIndex β ∨ α = pairedRightStageIndex β := by
  let q : Ordinal := α / 2
  rcases mod_two_eq_zero_or_one α with hrem | hrem
  · have hdecomp : α = (2 : Ordinal) * q := by
      dsimp [q]
      calc
        α = (2 : Ordinal) * (α / 2) + α % 2 := (Ordinal.div_add_mod α 2).symm
        _ = (2 : Ordinal) * (α / 2) + 0 := by rw [hrem]
        _ = (2 : Ordinal) * (α / 2) := by simp
    have hq : ¬ Order.IsSuccPrelimit q := by
      intro hq
      have hdiv : Ordinal.omega0 ∣ q :=
        Ordinal.isSuccPrelimit_iff_omega0_dvd.mp hq
      have hfix : (2 : Ordinal) * q = q :=
        Ordinal.mul_omega0_dvd pairedTwoPos pairedTwoLtOmega hdiv
      apply hα
      rw [hdecomp, hfix]
      exact hq
    obtain ⟨β, _, hβ⟩ := Order.not_isSuccPrelimit_iff_succ_eq.mp hq
    refine ⟨β, Or.inr ?_⟩
    calc
      α = (2 : Ordinal) * q := hdecomp
      _ = (2 : Ordinal) * Order.succ β :=
        congrArg (fun γ : Ordinal => (2 : Ordinal) * γ) hβ.symm
      _ = (2 : Ordinal) * β + 2 := Ordinal.mul_succ (2 : Ordinal) β
      _ = pairedRightStageIndex β := rfl
  · have hdecomp : α = (2 : Ordinal) * q + 1 := by
      dsimp [q]
      calc
        α = (2 : Ordinal) * (α / 2) + α % 2 := (Ordinal.div_add_mod α 2).symm
        _ = (2 : Ordinal) * (α / 2) + 1 := by rw [hrem]
    exact ⟨q, Or.inl (by simpa [pairedLeftStageIndex] using hdecomp)⟩

/-- The division-based classification applies in particular to an explicit successor. -/
theorem exists_pairedStageIndex_of_successor {α : Ordinal}
    (hα : ∃ β, Order.succ β = α) :
    ∃ β, α = pairedLeftStageIndex β ∨ α = pairedRightStageIndex β := by
  obtain ⟨β, rfl⟩ := hα
  apply exists_pairedStageIndex_of_not_isSuccPrelimit
  exact Order.not_isSuccPrelimit_succ β

end Papers.DixmierSpectra260926319v2.Certificate
