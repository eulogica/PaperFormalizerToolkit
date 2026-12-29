module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! A variance bound for functions on a finite power with bounded differences, and a point at which
finitely many such functions are almost constant along finitely many translates. -/

public section

namespace Papers.NiemiecUniversalGroups260925151v1

open Finset

/-- A real function on the m-th power of a finite nonempty set that
[changes by at most b when one coordinate is changed](hyp:_hg) [has mean square deviation from some
constant at most m times the square of b](goal). -/
theorem exists_sum_sq_le {S : Type*} [Fintype S] [Nonempty S] {b : ℝ} :
    ∀ (m : ℕ) (g : (Fin m → S) → ℝ)
      (_hg : ∀ s s' j, (∀ i, i ≠ j → s i = s' i) → |g s - g s'| ≤ b),
      ∃ e : ℝ, ∑ s, (g s - e) ^ 2 ≤ m * b ^ 2 * (Fintype.card S : ℝ) ^ m
  | 0, g, _ => ⟨g default, by simp [Subsingleton.elim _ (default : Fin 0 → S)]⟩
  | m + 1, g, hg => by
    classical
    let c : ℝ := Fintype.card S
    have hc : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
    let G (x : S) (y : Fin m → S) : ℝ := g (Fin.cons x y)
    let h (y : Fin m → S) : ℝ := (∑ x, G x y) / c
    have hsum (y : Fin m → S) : ∑ x, G x y = c * h y := by
      simp only [h]
      field_simp
    have hcard (r : ℝ) : ∑ _x : S, r = c * r := by simp [c]
    have hG1 (x x' : S) (y : Fin m → S) : |G x y - G x' y| ≤ b := by
      refine hg _ _ 0 fun i hi ↦ ?_
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
      simp
    have hG2 (x : S) (y y' : Fin m → S) (j) (hj : ∀ i, i ≠ j → y i = y' i) :
        |G x y - G x y'| ≤ b := by
      refine hg _ _ j.succ fun i hi ↦ ?_
      induction i using Fin.cases with
      | zero => simp
      | succ i => simpa using hj i fun h ↦ hi (congrArg _ h)
    have hh (y y' : Fin m → S) (j) (hj : ∀ i, i ≠ j → y i = y' i) : |h y - h y'| ≤ b := by
      have h1 : c * |h y - h y'| ≤ c * b := by
        calc c * |h y - h y'| = |∑ x, (G x y - G x y')| := by
              rw [sum_sub_distrib, hsum, hsum, ← mul_sub, abs_mul, abs_of_pos hc]
          _ ≤ ∑ x, |G x y - G x y'| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _x : S, b := sum_le_sum fun x _ ↦ hG2 x y y' j hj
          _ = c * b := hcard b
      exact le_of_mul_le_mul_left h1 hc
    have hdev (x : S) (y : Fin m → S) : |G x y - h y| ≤ b := by
      have h1 : c * |G x y - h y| ≤ c * b := by
        calc c * |G x y - h y| = |∑ x', (G x y - G x' y)| := by
              rw [sum_sub_distrib, hsum, hcard, ← mul_sub, abs_mul, abs_of_pos hc]
          _ ≤ ∑ x', |G x y - G x' y| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _x : S, b := sum_le_sum fun x' _ ↦ hG1 x x' y
          _ = c * b := hcard b
      exact le_of_mul_le_mul_left h1 hc
    obtain ⟨e, he⟩ := exists_sum_sq_le m h hh
    refine ⟨e, ?_⟩
    have hfib (y : Fin m → S) : ∑ x, (G x y - e) ^ 2 ≤ c * b ^ 2 + c * (h y - e) ^ 2 := by
      have h1 (x : S) : (G x y - e) ^ 2 =
          (G x y - h y) ^ 2 + 2 * (h y - e) * (G x y - h y) + (h y - e) ^ 2 := by ring
      have h2 : ∑ x, (G x y - h y) = 0 := by rw [sum_sub_distrib, hsum, hcard, sub_self]
      calc ∑ x, (G x y - e) ^ 2 = ∑ x, (G x y - h y) ^ 2 + c * (h y - e) ^ 2 := by
            rw [sum_congr rfl fun x _ ↦ h1 x, sum_add_distrib, sum_add_distrib, ← mul_sum, h2,
              mul_zero, add_zero, hcard]
        _ ≤ ∑ _x : S, b ^ 2 + c * (h y - e) ^ 2 := by
            refine add_le_add_left (sum_le_sum fun x _ ↦ ?_) _
            exact sq_le_sq' (abs_le.mp (hdev x y)).1 (abs_le.mp (hdev x y)).2
        _ = c * b ^ 2 + c * (h y - e) ^ 2 := by rw [hcard]
    have hprod : ∑ s, (g s - e) ^ 2 = ∑ y, ∑ x, (G x y - e) ^ 2 := by
      rw [sum_comm, ← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Fin.consEquiv fun _ ↦ S) _ _ fun _ ↦ rfl).symm
    calc ∑ s, (g s - e) ^ 2 = ∑ y, ∑ x, (G x y - e) ^ 2 := hprod
      _ ≤ ∑ y, (c * b ^ 2 + c * (h y - e) ^ 2) := sum_le_sum fun y _ ↦ hfib y
      _ = c ^ m * (c * b ^ 2) + c * ∑ y, (h y - e) ^ 2 := by
          rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Fintype.card_pi,
            prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, ← mul_sum]
      _ ≤ c ^ m * (c * b ^ 2) + c * (m * b ^ 2 * c ^ m) := by gcongr
      _ = ((m + 1 : ℕ) : ℝ) * b ^ 2 * c ^ (m + 1) := by
          push_cast
          ring

/-- Let finitely many real functions on the m-th power of a finite group
[change by at most b when one coordinate is changed](hyp:hg). If
[m times the square of b, multiplied by the numbers of functions and of translates, is less than
the square of τ](hyp:hτ), then [some point and some constants satisfy that every function is within
τ of its constant at all the given diagonal translates of the point](goal). -/
theorem exists_concentrated_point {S : Type*} [Finite S] [AddGroup S] {m : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] {b τ : ℝ} (hτ0 : 0 < τ) (g : ι → (Fin m → S) → ℝ)
    (hg : ∀ i s s' j, (∀ i, i ≠ j → s i = s' i) → |g i s - g i s'| ≤ b) (d : κ → S)
    (hτ : Fintype.card ι * Fintype.card κ * (m * b ^ 2) < τ ^ 2) :
    ∃ (s : Fin m → S) (e : ι → ℝ), ∀ i j, |g i (fun q ↦ s q + d j) - e i| ≤ τ := by
  classical
  have := Fintype.ofFinite S
  choose e he using fun i ↦ exists_sum_sq_le m (g i) (hg i)
  let c : ℝ := (Fintype.card S : ℝ) ^ m
  have hc : 0 < c := by
    have : 0 < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have h1 : ∑ s : Fin m → S, ∑ i, ∑ j, (g i (fun q ↦ s q + d j) - e i) ^ 2 <
      ∑ _s : Fin m → S, τ ^ 2 := by
    calc ∑ s : Fin m → S, ∑ i, ∑ j, (g i (fun q ↦ s q + d j) - e i) ^ 2
        = ∑ i, ∑ j, ∑ s : Fin m → S, (g i (fun q ↦ s q + d j) - e i) ^ 2 := by
          rw [sum_comm]
          exact sum_congr rfl fun i _ ↦ sum_comm
      _ = ∑ i, ∑ _j : κ, ∑ s : Fin m → S, (g i s - e i) ^ 2 := by
          refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
          exact Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin m ↦ Equiv.addRight (d j))
            _ _ fun _ ↦ rfl
      _ ≤ ∑ _i : ι, ∑ _j : κ, m * b ^ 2 * c := by
          gcongr with i _ j _
          exact he i
      _ = Fintype.card ι * Fintype.card κ * (m * b ^ 2) * c := by
          simp only [sum_const, card_univ, nsmul_eq_mul]
          ring
      _ < τ ^ 2 * c := by gcongr
      _ = ∑ _s : Fin m → S, τ ^ 2 := by
          simp [c, mul_comm]
  obtain ⟨s, -, hs⟩ := exists_lt_of_sum_lt h1
  refine ⟨s, e, fun i j ↦ abs_le_of_sq_le_sq ?_ hτ0.le⟩
  calc (g i (fun q ↦ s q + d j) - e i) ^ 2
      ≤ ∑ j, (g i (fun q ↦ s q + d j) - e i) ^ 2 :=
        single_le_sum (f := fun j ↦ (g i (fun q ↦ s q + d j) - e i) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (mem_univ j)
    _ ≤ ∑ i, ∑ j, (g i (fun q ↦ s q + d j) - e i) ^ 2 :=
        single_le_sum (f := fun i ↦ ∑ j, (g i (fun q ↦ s q + d j) - e i) ^ 2)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ i)
    _ ≤ τ ^ 2 := hs.le

end Papers.NiemiecUniversalGroups260925151v1
