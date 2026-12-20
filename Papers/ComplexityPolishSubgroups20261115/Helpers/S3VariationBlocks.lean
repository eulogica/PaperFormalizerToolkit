module

public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.S3VariationExample

/-- With `i` representing coordinate `i+1`, the number of internal transitions is `2^(i+2)`. -/
def transitions (i : ℕ) : ℕ := 2 ^ (i + 2)
def width (i : ℕ) : ℕ := transitions i + 2

theorem transitions_pos (i : ℕ) : 0 < transitions i := Nat.pow_pos (by decide)
theorem width_pos (i : ℕ) : 0 < width i := by unfold width; omega
theorem transitions_mod_two (i : ℕ) : transitions i % 2 = 0 := by
  rw [transitions, pow_succ']
  exact Nat.mul_mod_right ..

/-- The block begins with one transition turning on `y`, and ends with one turning it off. -/
def start : ℕ → ℕ
  | 0 => 0
  | i + 1 => start i + width i

@[simp] theorem start_zero : start 0 = 0 := rfl
@[simp] theorem start_succ (i : ℕ) : start (i + 1) = start i + width i := rfl

theorem start_strictMono : StrictMono start :=
  strictMono_nat_of_lt_succ fun i ↦ by rw [start_succ]; exact Nat.lt_add_of_pos_right (width_pos i)

theorem index_le_start (i : ℕ) : i ≤ start i := by
  induction i with
  | zero => simp
  | succ i hi =>
    have h := width_pos i
    rw [start_succ]
    omega

abbrev Step := Σ i : ℕ, Fin (width i)

def encode (s : Step) : ℕ := start s.1 + s.2.val

theorem encode_lt_end (s : Step) : encode s < start (s.1 + 1) := by
  rw [encode, start_succ]
  exact Nat.add_lt_add_left s.2.isLt _

theorem start_le_encode (s : Step) : start s.1 ≤ encode s := Nat.le_add_right _ _

theorem encode_injective : Function.Injective encode := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  have hi : i ≤ j := by
    by_contra! hi
    have hUpper := encode_lt_end (⟨j, l⟩ : Step)
    have hLower := start_le_encode (⟨i, k⟩ : Step)
    have hOrd := start_strictMono.monotone (by omega : j + 1 ≤ i)
    exact (not_lt_of_ge (hLower.trans_eq h)) (hUpper.trans_le hOrd)
  have hj : j ≤ i := by
    by_contra! hj
    have hUpper := encode_lt_end (⟨i, k⟩ : Step)
    have hLower := start_le_encode (⟨j, l⟩ : Step)
    have hOrd := start_strictMono.monotone (by omega : i + 1 ≤ j)
    exact (not_lt_of_ge (hLower.trans_eq h.symm)) (hUpper.trans_le hOrd)
  have hij := le_antisymm hi hj
  subst j
  have hkl : k = l := Fin.ext (Nat.add_left_cancel h)
  rw [hkl]

theorem encode_surjective : Function.Surjective encode := by
  intro n
  have hEx : ∃ i : ℕ, n < start (i + 1) := ⟨n, (Nat.lt_succ_self n).trans_le (index_le_start (n + 1))⟩
  let i := Nat.find hEx
  have hUpper : n < start (i + 1) := Nat.find_spec hEx
  have hLower : start i ≤ n := by
    cases h : i with
    | zero => simp
    | succ j =>
      apply Nat.le_of_not_gt
      have hlt : j < Nat.find hEx := by change j < i; omega
      simpa only [h, Nat.succ_eq_add_one] using Nat.find_min hEx hlt
  have hk : n - start i < width i := by rw [start_succ] at hUpper; omega
  exact ⟨⟨i, ⟨n - start i, hk⟩⟩, Nat.add_sub_of_le hLower⟩

/-- The actual chronological concatenation of the finite blocks is indexed by `ℕ`. -/
noncomputable def stepEquiv : Step ≃ ℕ := Equiv.ofBijective encode ⟨encode_injective, encode_surjective⟩

noncomputable def locate (n : ℕ) : Step := stepEquiv.symm n

@[simp] theorem locate_encode (s : Step) : locate (encode s) = s := stepEquiv.symm_apply_apply s
@[simp] theorem encode_locate (n : ℕ) : encode (locate n) = n := stepEquiv.apply_symm_apply n

theorem locate_encode_succ_inside (i : ℕ) (k : Fin (width i)) (hk : k.val + 1 < width i) :
    locate (encode ⟨i, k⟩ + 1) = ⟨i, ⟨k.val + 1, hk⟩⟩ := by
  rw [← show encode (⟨i, ⟨k.val + 1, hk⟩⟩ : Step) = encode ⟨i, k⟩ + 1 from (Nat.add_assoc ..).symm]
  exact locate_encode _

theorem locate_encode_succ_boundary (i : ℕ) (k : Fin (width i)) (hk : k.val + 1 = width i) :
    locate (encode ⟨i, k⟩ + 1) = ⟨i + 1, ⟨0, width_pos (i + 1)⟩⟩ := by
  have h : encode (⟨i + 1, ⟨0, width_pos (i + 1)⟩⟩ : Step) = encode ⟨i, k⟩ + 1 := by
    simp only [encode, start_succ, Nat.add_zero, add_assoc, hk]
  rw [← h, locate_encode]

theorem lt_locate_after_end (i n : ℕ) (hn : start (i + 1) ≤ n) : i < (locate n).1 := by
  by_contra! h
  have hUpper := encode_lt_end (locate n)
  rw [encode_locate] at hUpper
  exact (not_lt_of_ge hn) (hUpper.trans_le (start_strictMono.monotone (by omega)))

end Papers.ComplexityPolishSubgroups20261115.S3VariationExample
