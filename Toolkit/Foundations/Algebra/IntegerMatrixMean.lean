module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# SL₂(ℤ) is residually finite and has no invariant mean

Reduction modulo a large number separates the elements of a finite set of integer matrices. The
group SL₂(ℤ) acts on the plane, and the two unipotent matrices a and b with off-diagonal entry 3
play ping-pong with the sets |x| ≤ |y| and |x| > |y|. So there is no finitely additive probability
measure on the subsets of SL₂(ℤ) which is invariant under the left translations by a and b. -/

@[expose] public section

namespace Toolkit.Foundations.Algebra

open Matrix

local notation "SL₂" => SpecialLinearGroup (Fin 2) ℤ

/-- [The upper unipotent matrix with entry 3](goal). -/
def upperThree : SL₂ := ⟨!![1, 3; 0, 1], by simp [det_fin_two]⟩

/-- [The lower unipotent matrix with entry 3](goal). -/
def lowerThree : SL₂ := ⟨!![1, 0; 3, 1], by simp [det_fin_two]⟩

lemma upperThree_mul_zero (γ : SL₂) : (upperThree * γ) 0 0 = γ 0 0 + 3 * γ 1 0 := by
  change (upperThree.val * γ.val) 0 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp [upperThree]

lemma upperThree_mul_one (γ : SL₂) : (upperThree * γ) 1 0 = γ 1 0 := by
  change (upperThree.val * γ.val) 1 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp [upperThree]

lemma lowerThree_mul_zero (γ : SL₂) : (lowerThree * γ) 0 0 = γ 0 0 := by
  change (lowerThree.val * γ.val) 0 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp [lowerThree]

lemma lowerThree_mul_one (γ : SL₂) : (lowerThree * γ) 1 0 = 3 * γ 0 0 + γ 1 0 := by
  change (lowerThree.val * γ.val) 1 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp [lowerThree]

lemma firstColumn_ne_zero (γ : SL₂) : γ 0 0 ≠ 0 ∨ γ 1 0 ≠ 0 := by
  by_contra! h
  have h1 := γ.det_coe
  rw [det_fin_two, h.1, h.2, zero_mul, mul_zero, sub_zero] at h1
  exact zero_ne_one h1

/-- **SL₂(ℤ) has no invariant mean**: there is no [finitely additive probability
measure](hyp:h1,hnn,hadd) on the subsets of SL₂(ℤ) which is [invariant under the left translations
by the two unipotent matrices](hyp:ha,hb). -/
theorem false_of_invariant_mean (μ : Set SL₂ → ℝ) (h1 : μ Set.univ = 1) (hnn : ∀ S, 0 ≤ μ S)
    (hadd : ∀ S T, Disjoint S T → μ (S ∪ T) = μ S + μ T)
    (ha : ∀ S, μ {γ | upperThree * γ ∈ S} = μ S) (hb : ∀ S, μ {γ | lowerThree * γ ∈ S} = μ S) :
    False := by
  have hmono {S T : Set SL₂} (h : S ⊆ T) : μ S ≤ μ T := by
    have h2 := hadd S (T \ S) Set.disjoint_sdiff_right
    rw [Set.union_sdiff_cancel h] at h2
    linarith [hnn (T \ S)]
  -- Two disjoint translates of a set inside its complement.
  have hkey (g : SL₂) (hg : ∀ S, μ {γ | g * γ ∈ S} = μ S) (W : Set SL₂)
      (hW1 : ∀ γ ∈ W, g * γ ∉ W) (hW2 : ∀ γ ∈ W, g * (g * γ) ∉ W) : 2 * μ W ≤ μ Wᶜ := by
    let W1 : Set SL₂ := {γ | g⁻¹ * γ ∈ W}
    let W2 : Set SL₂ := {γ | g⁻¹ * (g⁻¹ * γ) ∈ W}
    have h2 : μ W1 = μ W := by
      rw [← hg W1]
      simp [W1]
    have h3 : μ W2 = μ W := by
      rw [← h2, ← hg W2]
      simp [W1, W2]
    have h4 : Disjoint W1 W2 := by
      refine Set.disjoint_left.mpr fun γ hγ hγ' ↦ hW1 _ hγ' ?_
      rwa [mul_inv_cancel_left]
    have h5 : W1 ∪ W2 ⊆ Wᶜ := by
      rintro γ (hγ | hγ) hγ'
      · refine hW1 _ hγ ?_
        rwa [mul_inv_cancel_left]
      · refine hW2 _ hγ ?_
        rwa [mul_inv_cancel_left, mul_inv_cancel_left]
    have h6 := hmono h5
    rw [hadd _ _ h4, h2, h3] at h6
    linarith
  let W : Set SL₂ := {γ | |γ 0 0| ≤ |γ 1 0|}
  have h2 : 2 * μ W ≤ μ Wᶜ := by
    have h3 (γ : SL₂) (hγ : γ ∈ W) (k : ℤ) (hk : 3 ≤ k) : ¬|γ 0 0 + k * γ 1 0| ≤ |γ 1 0| := by
      have h4 : |γ 0 0| ≤ |γ 1 0| := hγ
      have h5 : 0 < |γ 1 0| := by
        refine lt_of_le_of_ne (abs_nonneg _) fun h ↦ ?_
        rw [← h] at h4
        rcases firstColumn_ne_zero γ with h6 | h6
        · exact h6 (abs_nonpos_iff.mp h4)
        · exact h6 (abs_eq_zero.mp h.symm)
      have h6 : |k * γ 1 0| ≤ |γ 0 0 + k * γ 1 0| + |γ 0 0| := by
        have h7 := abs_sub (γ 0 0 + k * γ 1 0) (γ 0 0)
        rwa [add_sub_cancel_left] at h7
      rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ k)] at h6
      nlinarith
    refine hkey upperThree ha W (fun γ hγ h ↦ ?_) fun γ hγ h ↦ ?_
    · change |(upperThree * γ) 0 0| ≤ |(upperThree * γ) 1 0| at h
      rw [upperThree_mul_zero, upperThree_mul_one] at h
      exact h3 γ hγ 3 le_rfl h
    · change |(upperThree * (upperThree * γ)) 0 0| ≤ |(upperThree * (upperThree * γ)) 1 0| at h
      rw [upperThree_mul_zero, upperThree_mul_one, upperThree_mul_zero, upperThree_mul_one,
        upperThree_mul_one, add_assoc, ← add_mul] at h
      exact h3 γ hγ (3 + 3) (by norm_num) h
  have h3 : 2 * μ Wᶜ ≤ μ Wᶜᶜ := by
    have h4 (γ : SL₂) (hγ : γ ∈ Wᶜ) (k : ℤ) (hk : 3 ≤ k) : |γ 0 0| ≤ |k * γ 0 0 + γ 1 0| := by
      have h4 : |γ 1 0| < |γ 0 0| := not_le.mp hγ
      have h6 : |k * γ 0 0| ≤ |k * γ 0 0 + γ 1 0| + |γ 1 0| := by
        have h7 := abs_sub (k * γ 0 0 + γ 1 0) (γ 1 0)
        rwa [add_sub_cancel_right] at h7
      rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ k)] at h6
      nlinarith [abs_nonneg (γ 0 0)]
    refine hkey lowerThree hb Wᶜ (fun γ hγ h ↦ h ?_) fun γ hγ h ↦ h ?_
    · change |(lowerThree * γ) 0 0| ≤ |(lowerThree * γ) 1 0|
      rw [lowerThree_mul_zero, lowerThree_mul_one]
      exact h4 γ hγ 3 le_rfl
    · change |(lowerThree * (lowerThree * γ)) 0 0| ≤ |(lowerThree * (lowerThree * γ)) 1 0|
      rw [lowerThree_mul_zero, lowerThree_mul_one, lowerThree_mul_zero, lowerThree_mul_one,
        ← add_assoc, ← add_mul]
      exact h4 γ hγ (3 + 3) (by norm_num)
  rw [compl_compl] at h3
  have h4 := hadd W Wᶜ disjoint_compl_right
  rw [Set.union_compl_self, h1] at h4
  linarith [hnn W, hnn Wᶜ]

/-- **Integer matrices are residually finite**: [reduction modulo a suitable number is
injective](goal) on [a finite set of integer matrices with determinant one](hyp:E). -/
theorem exists_injOn_reduction {n : ℕ} (E : Finset (SpecialLinearGroup (Fin n) ℤ)) :
    ∃ N : ℕ, 0 < N ∧
      Set.InjOn (SpecialLinearGroup.map (n := Fin n) (Int.castRingHom (ZMod N))) E := by
  let c : ℕ := ∑ γ ∈ E, ∑ i, ∑ j, (γ i j).natAbs
  have hc (γ) (hγ : γ ∈ E) (i j : Fin n) : (γ i j).natAbs ≤ c :=
    (Finset.single_le_sum (f := fun j ↦ (γ i j).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)).trans ((Finset.single_le_sum (f := fun i ↦ ∑ j, (γ i j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
          (Finset.single_le_sum (f := fun γ : SpecialLinearGroup (Fin n) ℤ ↦
            ∑ i, ∑ j, (γ i j).natAbs) (fun _ _ ↦ Nat.zero_le _) hγ))
  refine ⟨2 * c + 1, by omega, fun γ hγ δ hδ h ↦ SpecialLinearGroup.ext _ _ fun i j ↦ ?_⟩
  have h1 : ((γ i j : ℤ) : ZMod (2 * c + 1)) = (δ i j : ℤ) :=
    congrFun (congrFun (congrArg Subtype.val h) i) j
  have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1
  have h3 := hc γ hγ i j
  have h4 := hc δ hδ i j
  obtain ⟨k, hk⟩ := h2
  push_cast at hk
  have h5 : k = 0 := by
    by_contra h5
    have h6 : 1 ≤ |k| := Int.one_le_abs h5
    have h7 : |δ i j - γ i j| = (2 * c + 1) * |k| := by
      rw [hk, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * c + 1)]
    have h8 : |δ i j - γ i j| ≤ 2 * c := by
      rw [abs_le]
      omega
    nlinarith
  rw [h5, mul_zero] at hk
  omega

end Toolkit.Foundations.Algebra
