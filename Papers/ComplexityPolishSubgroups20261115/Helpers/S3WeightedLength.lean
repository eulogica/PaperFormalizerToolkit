module

public import Mathlib.Analysis.Normed.Group.Seminorm
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.S3VariationExample

noncomputable section

abbrev S3 := Equiv.Perm (Fin 3)

/-- The manuscript labels the three letters 1, 2, 3. Lean uses their predecessors. -/
def a : S3 := Equiv.swap 0 1
def b : S3 := Equiv.swap 1 2

theorem a_inv : a⁻¹ = a := Equiv.swap_inv _ _
theorem b_inv : b⁻¹ = b := Equiv.swap_inv _ _
theorem a_ne_one : a ≠ 1 := by decide
theorem b_ne_one : b ≠ 1 := by decide
theorem b_ne_a : b ≠ a := by decide
theorem conjugate_ne_one : b⁻¹ * a * b ≠ 1 := by decide
theorem conjugate_ne_a : b⁻¹ * a * b ≠ a := by decide

/-- The `i`th Lean coordinate represents coordinate `i+1` in the manuscript. -/
def delta (i : ℕ) : ℝ := ((1 : ℝ) / 2) ^ (i + 1)
def epsilon (i : ℕ) : ℝ := ((1 : ℝ) / 2) ^ (3 * (i + 1))

theorem delta_pos (i : ℕ) : 0 < delta i := pow_pos (by norm_num) _
theorem epsilon_pos (i : ℕ) : 0 < epsilon i := pow_pos (by norm_num) _
theorem epsilon_le_delta (i : ℕ) : epsilon i ≤ delta i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

def generator : Bool → S3
  | false => a
  | true => b

theorem generator_inv (c : Bool) : (generator c)⁻¹ = generator c := by
  cases c
  · exact a_inv
  · exact b_inv

def letterWeight (i : ℕ) : Bool → ℝ
  | false => epsilon i
  | true => delta i

/-- A binary word records precisely the manuscript's two transposition generators. -/
def evalWord (w : List Bool) : S3 := (w.map generator).prod
def wordCost (i : ℕ) (w : List Bool) : ℝ := (w.map (letterWeight i)).sum

@[simp] theorem evalWord_nil : evalWord [] = 1 := rfl
@[simp] theorem evalWord_cons (c : Bool) (w : List Bool) :
    evalWord (c :: w) = generator c * evalWord w := rfl
@[simp] theorem evalWord_append (u v : List Bool) : evalWord (u ++ v) = evalWord u * evalWord v := by
  simp [evalWord, List.prod_append]
@[simp] theorem evalWord_reverse (w : List Bool) : evalWord w.reverse = (evalWord w)⁻¹ := by
  induction w with
  | nil => simp
  | cons c w ih =>
    simp only [List.reverse_cons, evalWord_append, ih, evalWord_cons, evalWord_nil, mul_one,
      mul_inv_rev, generator_inv]

@[simp] theorem wordCost_nil (i : ℕ) : wordCost i [] = 0 := rfl
@[simp] theorem wordCost_cons (i : ℕ) (c : Bool) (w : List Bool) :
    wordCost i (c :: w) = letterWeight i c + wordCost i w := rfl
@[simp] theorem wordCost_append (i : ℕ) (u v : List Bool) :
    wordCost i (u ++ v) = wordCost i u + wordCost i v := by
  simp [wordCost, List.sum_append]
@[simp] theorem wordCost_reverse (i : ℕ) (w : List Bool) : wordCost i w.reverse = wordCost i w := by
  simp [wordCost]

theorem epsilon_le_letterWeight (i : ℕ) (c : Bool) : epsilon i ≤ letterWeight i c := by
  cases c
  · exact le_rfl
  · exact epsilon_le_delta i

theorem letterWeight_le_delta (i : ℕ) (c : Bool) : letterWeight i c ≤ delta i := by
  cases c
  · exact epsilon_le_delta i
  · exact le_rfl

theorem wordCost_nonneg (i : ℕ) (w : List Bool) : 0 ≤ wordCost i w := by
  induction w with
  | nil => exact le_rfl
  | cons c w ih =>
    exact add_nonneg ((epsilon_pos i).le.trans (epsilon_le_letterWeight i c)) ih

theorem wordCost_le_length_mul (i : ℕ) (w : List Bool) : wordCost i w ≤ w.length * delta i := by
  induction w with
  | nil => simp
  | cons c w ih =>
    simpa only [wordCost_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm] using
      add_le_add (letterWeight_le_delta i c) ih

theorem epsilon_le_wordCost_of_nonempty (i : ℕ) {w : List Bool} (hw : w ≠ []) :
    epsilon i ≤ wordCost i w := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons c w => exact (epsilon_le_letterWeight i c).trans (le_add_of_nonneg_right (wordCost_nonneg i w))

theorem delta_le_wordCost_of_true_mem (i : ℕ) {w : List Bool} (hw : true ∈ w) :
    delta i ≤ wordCost i w := by
  induction w with
  | nil => simp at hw
  | cons c w ih =>
    rw [wordCost_cons]
    rcases List.mem_cons.mp hw with rfl | hw
    · exact le_add_of_nonneg_right (wordCost_nonneg i w)
    · exact (ih hw).trans (le_add_of_nonneg_left ((epsilon_pos i).le.trans (epsilon_le_letterWeight i c)))

theorem evalWord_eq_one_or_a_of_true_not_mem {w : List Bool} (h : true ∉ w) :
    evalWord w = 1 ∨ evalWord w = a := by
  induction w with
  | nil => exact Or.inl rfl
  | cons c w ih =>
    cases c
    · rcases ih (fun hw ↦ h (List.mem_cons_of_mem _ hw)) with hw | hw
      · exact Or.inr (by simp [hw, generator])
      · apply Or.inl
        rw [evalWord_cons, hw]
        exact (congrArg (fun x : S3 ↦ x * a) a_inv).symm.trans (inv_mul_cancel a)
    · exact (h (List.mem_cons_self ..)).elim

/-- These six words exhaust the literal permutation group on three letters. -/
theorem exists_short_word (g : S3) : ∃ w : List Bool, evalWord w = g ∧ w.length ≤ 3 := by
  have h : ∀ s : S3, s = 1 ∨ s = a ∨ s = b ∨ s = a * b ∨ s = b * a ∨ s = a * b * a := by
    decide
  rcases h g with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[], rfl, by decide⟩
  · exact ⟨[false], by simp [generator], by decide⟩
  · exact ⟨[true], by simp [generator], by decide⟩
  · exact ⟨[false, true], by simp [generator], by decide⟩
  · exact ⟨[true, false], by simp [generator], by decide⟩
  · exact ⟨[false, true, false], by simp [generator, mul_assoc], by decide⟩

def wordCosts (i : ℕ) (g : S3) : Set ℝ := {c | ∃ w : List Bool, evalWord w = g ∧ wordCost i w = c}

theorem wordCosts_nonempty (i : ℕ) (g : S3) : (wordCosts i g).Nonempty := by
  obtain ⟨w, hw, _⟩ := exists_short_word g
  exact ⟨wordCost i w, w, hw, rfl⟩

theorem wordCosts_bddBelow (i : ℕ) (g : S3) : BddBelow (wordCosts i g) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨w, _, rfl⟩
  exact wordCost_nonneg i w

/-- The actual weighted word length, taking the infimum over every representing word. -/
noncomputable def ell (i : ℕ) (g : S3) : ℝ := sInf (wordCosts i g)

theorem ell_le_wordCost (i : ℕ) {g : S3} {w : List Bool} (hw : evalWord w = g) :
    ell i g ≤ wordCost i w := csInf_le (wordCosts_bddBelow i g) ⟨w, hw, rfl⟩

theorem ell_nonneg (i : ℕ) (g : S3) : 0 ≤ ell i g := by
  apply le_csInf (wordCosts_nonempty i g)
  rintro _ ⟨w, _, rfl⟩
  exact wordCost_nonneg i w

@[simp] theorem ell_one (i : ℕ) : ell i 1 = 0 :=
  le_antisymm (ell_le_wordCost i (w := []) rfl) (ell_nonneg i 1)

theorem ell_mul_le (i : ℕ) (g h : S3) : ell i (g * h) ≤ ell i g + ell i h := by
  apply sub_le_iff_le_add.mp
  apply le_csInf (wordCosts_nonempty i g)
  rintro _ ⟨u, hu, rfl⟩
  rw [sub_le_iff_le_add, add_comm]
  apply sub_le_iff_le_add.mp
  apply le_csInf (wordCosts_nonempty i h)
  rintro _ ⟨v, hv, rfl⟩
  have h := ell_le_wordCost i (g := g * h) (w := u ++ v) (by simp [hu, hv])
  rw [wordCost_append] at h
  linarith

theorem ell_inv (i : ℕ) (g : S3) : ell i g⁻¹ = ell i g := by
  have h (x : S3) : ell i x⁻¹ ≤ ell i x := by
    apply le_csInf (wordCosts_nonempty i x)
    rintro _ ⟨w, hw, rfl⟩
    simpa only [wordCost_reverse] using ell_le_wordCost i (g := x⁻¹) (w := w.reverse) (by simp [hw])
  exact le_antisymm (h g) (by simpa using h g⁻¹)

theorem epsilon_le_ell_of_ne_one (i : ℕ) {g : S3} (hg : g ≠ 1) : epsilon i ≤ ell i g := by
  apply le_csInf (wordCosts_nonempty i g)
  rintro _ ⟨w, hw, rfl⟩
  apply epsilon_le_wordCost_of_nonempty
  intro h
  subst w
  exact hg hw.symm

theorem ell_le_three_delta (i : ℕ) (g : S3) : ell i g ≤ 3 * delta i := by
  obtain ⟨w, hw, hLength⟩ := exists_short_word g
  exact (ell_le_wordCost i hw).trans ((wordCost_le_length_mul i w).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hLength) (delta_pos i).le))

theorem ell_a (i : ℕ) : ell i a = epsilon i := by
  apply le_antisymm _ (epsilon_le_ell_of_ne_one i a_ne_one)
  simpa [generator, letterWeight] using ell_le_wordCost i (w := [false]) (by simp [generator])

theorem delta_le_ell_of_ne_one_ne_a (i : ℕ) {g : S3} (h1 : g ≠ 1) (ha : g ≠ a) :
    delta i ≤ ell i g := by
  apply le_csInf (wordCosts_nonempty i g)
  rintro _ ⟨w, hw, rfl⟩
  apply delta_le_wordCost_of_true_mem
  by_contra h
  rcases evalWord_eq_one_or_a_of_true_not_mem h with h | h
  · exact h1 (hw.symm.trans h)
  · exact ha (hw.symm.trans h)

theorem ell_b (i : ℕ) : ell i b = delta i := by
  apply le_antisymm _ (delta_le_ell_of_ne_one_ne_a i b_ne_one b_ne_a)
  simpa [generator, letterWeight] using ell_le_wordCost i (w := [true]) (by simp [generator])

theorem delta_le_ell_conjugate (i : ℕ) : delta i ≤ ell i (b⁻¹ * a * b) :=
  delta_le_ell_of_ne_one_ne_a i conjugate_ne_one conjugate_ne_a

end

end Papers.ComplexityPolishSubgroups20261115.S3VariationExample
