module

public import Toolkit.Foundations.SetTheory.BooleanNameCountable

/-!
# Names of sets of natural numbers

Let B be a complete Boolean algebra. A sequence c of elements of B gives the name `realN c` of the
set of the natural numbers n that belong to it with value c(n). Every name of a subset of ω is equal
to such a name (`le_eqV_of_forall_natN`). An ultrafilter U on B evaluates each name a to a real
`realOf U a`, and evaluates `realN c` to the set of n with c(n) in U. -/

@[expose] public section

open Set

namespace Toolkit.Foundations.SetTheory

universe u

open BooleanValuedTruth (BooleanUltrafilter)
open BooleanUltrafilterLemmas

namespace BooleanName

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- [No name is a member of itself](goal). -/
theorem memV_self (a : BooleanName B) : memV a a = ⊥ := by
  induction a with
  | mk ι x b ih =>
    set a := mk ι x b
    refine bot_unique (iSup_le fun j ↦ ?_)
    calc a.val j ⊓ eqV a (a.elt j) ≤ eqV a (a.elt j) ⊓ memV (a.elt j) a :=
          le_inf inf_le_right (inf_le_left.trans (val_le_memV a j))
      _ ≤ memV (a.elt j) (a.elt j) := eqV_inf_memV_le _ _ _
      _ = ⊥ := ih j

theorem memV_natN_of_lt {m n : ℕ} (h : m < n) :
    memV (natN m) (natN n : BooleanName B) = ⊤ := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero m)
  | succ n ih =>
    rw [natN, memV_succN]
    rcases (Nat.lt_succ_iff.1 h).eq_or_lt with rfl | h'
    · rw [eqV_refl, sup_top_eq]
    · rw [ih h', top_sup_eq]

/-- [The names of distinct natural numbers are distinct](goal). -/
theorem eqV_natN_of_ne {m n : ℕ} (h : m ≠ n) : eqV (natN m) (natN n : BooleanName B) = ⊥ := by
  have key {m n : ℕ} (h : m < n) : eqV (natN m) (natN n : BooleanName B) = ⊥ := by
    refine bot_unique ?_
    calc eqV (natN m) (natN n : BooleanName B)
        ≤ eqV (natN n) (natN m) ⊓ memV (natN m) (natN n) := by
          rw [memV_natN_of_lt h, inf_top_eq, eqV_comm]
      _ ≤ memV (natN m) (natN m) := eqV_inf_memV_le _ _ _
      _ = ⊥ := memV_self _
  rcases h.lt_or_gt with h | h
  · exact key h
  · rw [eqV_comm, key h]

/-- [The name of a set of natural numbers](goal) that contains n with value c(n). -/
def realN (c : ℕ → B) : BooleanName B :=
  mk (ULift.{u} ℕ) (fun n ↦ natN n.down) fun n ↦ c n.down

theorem memV_realN (z : BooleanName B) (c : ℕ → B) :
    memV z (realN c) = ⨆ n, c n ⊓ eqV z (natN n) := by
  rw [realN, memV_mk, iSup_ulift]

@[simp] theorem memV_natN_realN (n : ℕ) (c : ℕ → B) : memV (natN n) (realN c) = c n := by
  rw [memV_realN]
  refine le_antisymm (iSup_le fun m ↦ ?_) (le_iSup_of_le n (by rw [eqV_refl, inf_top_eq]))
  by_cases h : n = m
  · exact h ▸ inf_le_left
  · rw [eqV_natN_of_ne h, inf_bot_eq]
    exact bot_le

/-- [The Boolean value of a ⊆ ω](goal). -/
def subV (a : BooleanName B) : B := ⨅ w, memV w a ⇨ memV w omegaN

theorem extensional_subV : Extensional (subV : BooleanName B → B) :=
  .iInf fun w ↦ (Extensional.memV_right w).himp (.const _)

@[simp] theorem subV_realN (c : ℕ → B) : subV (realN c) = ⊤ := by
  refine top_unique (le_iInf fun w ↦ ?_)
  rw [le_himp_iff, top_inf_eq, memV_realN, memV_omegaN]
  exact iSup_mono fun n ↦ inf_le_right

/-- [Two names of subsets of ω](hyp:ha,hb) [are equal](goal) to the extent that [they have the same
natural numbers as members](hyp:h,h'). -/
theorem le_eqV_of_forall_natN {a b : BooleanName B} {c : B} (ha : c ≤ subV a) (hb : c ≤ subV b)
    (h : ∀ n, c ⊓ memV (natN n) a ≤ memV (natN n) b)
    (h' : ∀ n, c ⊓ memV (natN n) b ≤ memV (natN n) a) : c ≤ eqV a b := by
  have key {a b : BooleanName B} (ha : c ≤ subV a)
      (h : ∀ n, c ⊓ memV (natN n) a ≤ memV (natN n) b) (w : BooleanName B) :
      c ⊓ memV w a ≤ memV w b := by
    have h1 : c ⊓ memV w a ≤ ⨆ n : ℕ, eqV w (natN n) := by
      rw [← memV_omegaN, ← le_himp_iff]
      exact ha.trans (iInf_le _ w)
    rw [← inf_eq_left.2 h1, inf_iSup_eq]
    refine iSup_le fun n ↦ ?_
    calc c ⊓ memV w a ⊓ eqV w (natN n)
        ≤ eqV (natN n) w ⊓ (c ⊓ (eqV w (natN n) ⊓ memV w a)) := by
          rw [eqV_comm (natN n) w]
          exact le_inf inf_le_right (le_inf (inf_le_left.trans inf_le_left)
            (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
      _ ≤ eqV (natN n) w ⊓ (c ⊓ memV (natN n) a) :=
          inf_le_inf_left _ (inf_le_inf_left _ (eqV_inf_memV_le' _ _ _))
      _ ≤ eqV (natN n) w ⊓ memV (natN n) b := inf_le_inf_left _ (h n)
      _ ≤ memV w b := eqV_inf_memV_le' _ _ _
  exact le_eqV_iff.2 ⟨key ha h, key hb h'⟩

variable (U : BooleanUltrafilter B)

open scoped Classical in
/-- [The value of a name at an ultrafilter](goal), as a real. -/
noncomputable def realOf (a : BooleanName B) : ℕ → Bool :=
  fun n ↦ decide (memV (natN n) a ∈ U.carrier)

theorem realOf_eq_true_iff {a : BooleanName B} {n : ℕ} :
    realOf U a n = true ↔ memV (natN n) a ∈ U.carrier := by simp [realOf]

/-- [Equal names](hyp:h) [have the same value](goal). -/
theorem realOf_congr {a b : BooleanName B} (h : eqV a b ∈ U.carrier) :
    realOf U a = realOf U b := by
  funext n
  rw [Bool.eq_iff_iff, realOf_eq_true_iff, realOf_eq_true_iff]
  refine ⟨fun h' ↦ U.upward (eqV_inf_memV_le _ _ _) (U.inf_mem h h'), fun h' ↦ ?_⟩
  rw [eqV_comm] at h
  exact U.upward (eqV_inf_memV_le _ _ _) (U.inf_mem h h')

/-- [The name of the i-th part of a real](goal), if a real is seen as a sequence of reals. -/
def partN (i : ℕ) (a : BooleanName B) : BooleanName B :=
  realN fun n ↦ memV (natN (Nat.pair i n)) a

theorem realOf_partN (i : ℕ) (a : BooleanName B) (n : ℕ) :
    realOf U (partN i a) n = realOf U a (Nat.pair i n) := by
  rw [Bool.eq_iff_iff, realOf_eq_true_iff, realOf_eq_true_iff, partN, memV_natN_realN]

theorem partN_congr (i : ℕ) (a b : BooleanName B) : eqV a b ≤ eqV (partN i a) (partN i b) :=
  le_eqV_of_forall_natN (by simp [partN]) (by simp [partN])
    (fun n ↦ by
      rw [partN, partN, memV_natN_realN, memV_natN_realN]
      exact eqV_inf_memV_le _ _ _)
    fun n ↦ by
      rw [partN, partN, memV_natN_realN, memV_natN_realN, eqV_comm]
      exact eqV_inf_memV_le _ _ _

end BooleanName

end Toolkit.Foundations.SetTheory
