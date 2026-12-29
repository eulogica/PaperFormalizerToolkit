module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Induction of unitary representations from the free group of infinite rank to that of rank two

Let ρ be a unitary representation on H of the free group on generators x₀, x₁, …. On ℓ²(ℤ, H) let S
be the bilateral shift, and let D be the diagonal operator with entries 1 at n < 0, −1 at 0 and
ρ(xₙ₋₁) at n > 0. The unitary operators S and D give a representation Φ(ρ) of the free group on two
generators. Every bounded operator that intertwines Φ(ρ) with Φ(ρ') is the diagonal operator of one
operator that intertwines ρ with ρ'. Hence Φ preserves irreducibility, and Φ(ρ) and Φ(ρ') are
unitarily equivalent if and only if ρ and ρ' are.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.FreeGroupInduction

open scoped ENNReal InnerProductSpace

universe u v w

variable {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-! ### Diagonal operators and shifts -/

/-- [The isometry f ↦ (n ↦ Dₙ f(e n))](goal) for [a bijection e of the index set](hyp:e) and [a
family of unitary operators](hyp:D). -/
noncomputable def blockIsometry {ι : Type w} (e : ι ≃ ι) (D : ι → H ≃ₗᵢ[ℂ] K) :
    lp (fun _ : ι ↦ H) 2 →ₗᵢ[ℂ] lp (fun _ : ι ↦ K) 2 where
  toFun f := ⟨fun n ↦ D n (f (e n)), by
    refine memℓp_gen ?_
    simp only [LinearIsometryEquiv.norm_map]
    exact e.summable_iff.mpr ((lp.memℓp f).summable (by norm_num))⟩
  map_add' f g := lp.ext (funext fun n ↦ (D n).map_add _ _)
  map_smul' c f := lp.ext (funext fun n ↦ (D n).map_smul c _)
  norm_map' f := by
    change ‖(⟨_, _⟩ : lp (fun _ : ι ↦ K) 2)‖ = _
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1
    simp only [LinearIsometryEquiv.norm_map]
    exact e.tsum_eq fun x ↦ ‖f x‖ ^ (2 : ℝ≥0∞).toReal

theorem blockIsometry_apply {ι : Type w} (e : ι ≃ ι) (D : ι → H ≃ₗᵢ[ℂ] K)
    (f : lp (fun _ : ι ↦ H) 2) (n : ι) : blockIsometry e D f n = D n (f (e n)) := rfl

/-- [The unitary operator f ↦ (n ↦ Dₙ f(e n))](goal) for [a bijection e of the index set](hyp:e)
and [a family of unitary operators](hyp:D). -/
noncomputable def blockUnitary {ι : Type w} (e : ι ≃ ι) (D : ι → H ≃ₗᵢ[ℂ] K) :
    lp (fun _ : ι ↦ H) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι ↦ K) 2 :=
  LinearIsometryEquiv.ofSurjective (blockIsometry e D) fun f ↦
    ⟨blockIsometry e.symm (fun n ↦ (D (e.symm n)).symm) f, lp.ext <| funext fun n ↦ by
      rw [blockIsometry_apply, blockIsometry_apply, e.symm_apply_apply,
        LinearIsometryEquiv.apply_symm_apply]⟩

theorem blockUnitary_apply {ι : Type w} (e : ι ≃ ι) (D : ι → H ≃ₗᵢ[ℂ] K)
    (f : lp (fun _ : ι ↦ H) 2) (n : ι) : blockUnitary e D f n = D n (f (e n)) := rfl

theorem blockUnitary_symm_apply {ι : Type w} (e : ι ≃ ι) (D : ι → H ≃ₗᵢ[ℂ] K)
    (f : lp (fun _ : ι ↦ K) 2) (n : ι) :
    (blockUnitary e D).symm f n = (D (e.symm n)).symm (f (e.symm n)) := by
  obtain ⟨g, rfl⟩ := (blockUnitary e D).surjective f
  rw [LinearIsometryEquiv.symm_apply_apply, blockUnitary_apply, e.apply_symm_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-- [The bilateral shift](goal) on ℓ²(ℤ, H). -/
noncomputable def shift (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    lp (fun _ : ℤ ↦ H) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ H) 2 :=
  blockUnitary (Equiv.subRight 1) fun _ ↦ LinearIsometryEquiv.refl ℂ H

theorem shift_apply (f : lp (fun _ : ℤ ↦ H) 2) (n : ℤ) : shift H f n = f (n - 1) := rfl

/-- [The entries 1 at n < 0, −1 at 0 and u(n − 1) at n > 0](goal) for [a sequence of unitary
operators](hyp:u). -/
noncomputable def diagonalEntry (u : ℕ → H ≃ₗᵢ[ℂ] H) : ℤ → H ≃ₗᵢ[ℂ] H
  | Int.ofNat 0 => LinearIsometryEquiv.neg ℂ
  | Int.ofNat (k + 1) => u k
  | Int.negSucc _ => LinearIsometryEquiv.refl ℂ H

theorem diagonalEntry_of_neg (u : ℕ → H ≃ₗᵢ[ℂ] H) {n : ℤ} (hn : n < 0) (x : H) :
    diagonalEntry u n x = x := by
  obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero hn
  rfl

theorem diagonalEntry_zero (u : ℕ → H ≃ₗᵢ[ℂ] H) (x : H) : diagonalEntry u 0 x = -x := rfl

theorem diagonalEntry_succ (u : ℕ → H ≃ₗᵢ[ℂ] H) (k : ℕ) (x : H) :
    diagonalEntry u (k + 1 : ℕ) x = u k x := rfl

/-- [The diagonal operator with the entries 1, −1 and u(n − 1)](goal) for [a sequence of unitary
operators](hyp:u). -/
noncomputable def diagonal (u : ℕ → H ≃ₗᵢ[ℂ] H) :
    lp (fun _ : ℤ ↦ H) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ H) 2 :=
  blockUnitary (Equiv.refl ℤ) (diagonalEntry u)

theorem diagonal_apply (u : ℕ → H ≃ₗᵢ[ℂ] H) (f : lp (fun _ : ℤ ↦ H) 2) (n : ℤ) :
    diagonal u f n = diagonalEntry u n (f n) := rfl

theorem shift_single (n : ℤ) (x : H) :
    shift H (lp.single 2 n x) = lp.single 2 (n + 1) x := by
  ext m
  rw [shift_apply]
  by_cases h : m = n + 1
  · subst h
    rw [add_sub_cancel_right, lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ fun h1 ↦ h (by omega)]

theorem diagonal_single (u : ℕ → H ≃ₗᵢ[ℂ] H) (n : ℤ) (x : H) :
    diagonal u (lp.single 2 n x) = lp.single 2 n (diagonalEntry u n x) := by
  ext m
  rw [diagonal_apply]
  by_cases h : m = n
  · subst h
    rw [lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, map_zero]

/-! ### Intertwiners are diagonal -/

/-- [The entry at (0, 0)](goal) of [an operator on ℓ²(ℤ, H)](hyp:T). -/
noncomputable def zeroEntry (T : lp (fun _ : ℤ ↦ H) 2 →L[ℂ] lp (fun _ : ℤ ↦ K) 2) : H →L[ℂ] K :=
  (lp.evalCLM ℂ (fun _ : ℤ ↦ K) 2 0).comp (T.comp (lp.singleContinuousLinearMap ℂ
    (fun _ : ℤ ↦ H) 2 0))

theorem zeroEntry_apply (T : lp (fun _ : ℤ ↦ H) 2 →L[ℂ] lp (fun _ : ℤ ↦ K) 2) (x : H) :
    zeroEntry T x = T (lp.single 2 0 x) 0 := rfl

section Intertwiner

variable {T : lp (fun _ : ℤ ↦ H) 2 →L[ℂ] lp (fun _ : ℤ ↦ K) 2}

theorem entry_add (hS : ∀ f, T (shift H f) = shift K (T f)) (m n k : ℤ) (x : H) :
    T (lp.single 2 (n + k) x) (m + k) = T (lp.single 2 n x) m := by
  have h1 (m n : ℤ) : T (lp.single 2 (n + 1) x) (m + 1) = T (lp.single 2 n x) m := by
    rw [← shift_single, hS, shift_apply, add_sub_cancel_right]
  induction k with
  | zero => rw [add_zero, add_zero]
  | succ k ih => rw [← add_assoc, ← add_assoc, h1, ih]
  | pred k ih => rw [← ih, ← h1, add_assoc, add_assoc, sub_add_cancel]

/-- An operator that [commutes with the shifts](hyp:hS) and [intertwines the diagonal
operators](hyp:hD) [is diagonal, with the same entry everywhere](goal). -/
theorem apply_eq_zeroEntry {u : ℕ → H ≃ₗᵢ[ℂ] H} {u' : ℕ → K ≃ₗᵢ[ℂ] K}
    (hS : ∀ f, T (shift H f) = shift K (T f))
    (hD : ∀ f, T (diagonal u f) = diagonal u' (T f)) (f : lp (fun _ : ℤ ↦ H) 2) (n : ℤ) :
    T f n = zeroEntry T (f n) := by
  have h1 (m n : ℤ) (x : H) : T (lp.single 2 n (diagonalEntry u n x)) m =
      diagonalEntry u' m (T (lp.single 2 n x) m) := by
    rw [← diagonal_single, hD, diagonal_apply]
  have hself {y : K} (h : -y = y) : y = 0 := by
    have h2 : (2 : ℂ) • y = 0 := by
      rw [two_smul]
      nth_rw 1 [← h]
      exact neg_add_cancel y
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have h2 (m n : ℤ) (hmn : m ≠ n) (x : H) : T (lp.single 2 n x) m = 0 := by
    rcases lt_or_gt_of_ne hmn with h | h
    · have h3 := h1 (m - n) 0 x
      rw [diagonalEntry_zero, diagonalEntry_of_neg _ (by omega), lp.single_neg, map_neg,
        lp.coeFn_neg, Pi.neg_apply] at h3
      have h4 := entry_add hS (m - n) 0 n x
      rw [sub_add_cancel, zero_add] at h4
      rw [h4]
      exact hself h3
    · have h3 := h1 0 (n - m) x
      rw [diagonalEntry_zero, diagonalEntry_of_neg _ (by omega)] at h3
      have h4 := entry_add hS 0 (n - m) m x
      rw [sub_add_cancel, zero_add] at h4
      rw [h4]
      exact hself h3.symm
  have h3 : HasSum (fun k ↦ T (lp.single 2 k (f k)) n) (T f n) :=
    ((lp.hasSum_single (p := 2) (by norm_num) f).mapL T).mapL (lp.evalCLM ℂ (fun _ : ℤ ↦ K) 2 n)
  rw [← h3.tsum_eq, tsum_eq_single n fun k hk ↦ h2 n k hk.symm (f k), zeroEntry_apply]
  have h4 := entry_add hS 0 0 n (f n)
  rwa [zero_add] at h4

/-- [The entry of an intertwiner](hyp:hS,hD) [intertwines the diagonal entries](goal). -/
theorem zeroEntry_diagonalEntry {u : ℕ → H ≃ₗᵢ[ℂ] H} {u' : ℕ → K ≃ₗᵢ[ℂ] K}
    (hS : ∀ f, T (shift H f) = shift K (T f))
    (hD : ∀ f, T (diagonal u f) = diagonal u' (T f)) (n : ℤ) (x : H) :
    zeroEntry T (diagonalEntry u n x) = diagonalEntry u' n (zeroEntry T x) := by
  have h1 := congrArg (fun g : lp (fun _ : ℤ ↦ K) 2 ↦ g n) (hD (lp.single 2 n x))
  simp only [diagonal_single, diagonal_apply] at h1
  rwa [apply_eq_zeroEntry hS hD, apply_eq_zeroEntry hS hD, lp.single_apply_self,
    lp.single_apply_self] at h1

end Intertwiner

end Toolkit.Foundations.Operator.FreeGroupInduction
