module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.DavisJohnsonStages
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OstrovskiiRowSystem
public import Mathlib.Logic.Denumerable

/-!
# The row system of a space that is not quasi-reflexive

The differences of the vectors chosen in the stages of the Davis–Johnson construction are arranged
in rows. Their linear combinations satisfy uniform estimates for the coordinates and for the
truncations. This yields a row system in a closed subspace of every Banach space whose canonical
image has infinite codimension in the bidual. The result is the theorem of Davis and Johnson on
basic sequences in such spaces, in the form used for Ostrovskii's theorem.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.DavisJohnson

open Set Topology Filter

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

section Coordinates

variable {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Uniform estimates for the coefficients of linear combinations give coordinate functionals. -/
theorem exists_coordinates (z : ι → X) (B : ι → ℝ)
    (h : ∀ (c : ι →₀ ℝ) (p : ι), |c p| ≤ B p * ‖Finsupp.linearCombination ℝ z c‖) :
    ∃ φ : ι → StrongDual ℝ X, (∀ p c, φ p (Finsupp.linearCombination ℝ z c) = c p) ∧
      ∀ p, ‖φ p‖ ≤ |B p| := by
  have hli : LinearIndependent ℝ z := by
    rw [linearIndependent_iff]
    intro c hc
    ext p
    have h1 := h c p
    rw [hc, norm_zero, mul_zero] at h1
    exact abs_nonpos_iff.mp h1
  have hex (p : ι) : ∃ φ : StrongDual ℝ X,
      (∀ c, φ (Finsupp.linearCombination ℝ z c) = c p) ∧ ‖φ‖ ≤ |B p| := by
    let g : Submodule.span ℝ (range z) →ₗ[ℝ] ℝ := (Finsupp.lapply p).comp hli.repr
    have hg (x : Submodule.span ℝ (range z)) : ‖g x‖ ≤ |B p| * ‖x‖ := by
      have h1 := h (hli.repr x) p
      rw [hli.linearCombination_repr] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
    obtain ⟨φ, hφ, hn⟩ := exists_extension_norm_eq (Submodule.span ℝ (range z))
      (g.mkContinuous |B p| hg)
    refine ⟨φ, fun c ↦ ?_, hn.trans_le (g.mkContinuous_norm_le (abs_nonneg _) hg)⟩
    have hmem : Finsupp.linearCombination ℝ z c ∈ Submodule.span ℝ (range z) :=
      Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, rfl⟩
    have h1 := hφ ⟨_, hmem⟩
    refine h1.trans ?_
    change (hli.repr ⟨_, hmem⟩) p = c p
    rw [hli.repr_eq rfl]
  choose φ hφ hn using hex
  exact ⟨φ, hφ, hn⟩

end Coordinates

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "J" => NormedSpace.inclusionInDoubleDual ℝ X

theorem norm_J (x : X) : ‖J x‖ = ‖x‖ := (NormedSpace.inclusionInDoubleDualLi (E := X) ℝ).norm_map x

/-- The vectors of the rows. -/
def rowVec (s : ℕ → Stage X) (j : ℕ) : ℕ → X
  | 0 => (s j).σ j
  | k + 1 => (s (j + k + 1)).σ j - (s (j + k)).σ j

/-- The triangular blocks of indices. -/
def tri (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range N ×ˢ Finset.range N).filter fun p ↦ p.1 + p.2 < N

theorem mem_tri {N : ℕ} {p : ℕ × ℕ} : p ∈ tri N ↔ p.1 + p.2 < N := by
  simp only [tri, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- The linear combination of the rows. -/
noncomputable def comb (s : ℕ → Stage X) : (ℕ × ℕ →₀ ℝ) →ₗ[ℝ] X :=
  Finsupp.linearCombination ℝ fun p : ℕ × ℕ ↦ rowVec s p.1 p.2

/-- The truncation of a linear combination to a triangular block. -/
noncomputable def trunc (s : ℕ → Stage X) (N : ℕ) (c : ℕ × ℕ →₀ ℝ) : X :=
  ∑ p ∈ tri N, c p • rowVec s p.1 p.2

/-- The truncation corrected by the bidual vectors. -/
noncomputable def corrected (s : ℕ → Stage X) (N : ℕ) (c : ℕ × ℕ →₀ ℝ) :
    StrongDual ℝ (StrongDual ℝ X) :=
  J (trunc s (N + 1) c) -
    ∑ j ∈ Finset.range (N + 1), c (j, N + 1 - j) • (J ((s N).σ j) - (s j).F)

section Linear

variable (s : ℕ → Stage X)

theorem trunc_add (N : ℕ) (c d : ℕ × ℕ →₀ ℝ) : trunc s N (c + d) = trunc s N c + trunc s N d := by
  simp only [trunc, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]

theorem corrected_add (N : ℕ) (c d : ℕ × ℕ →₀ ℝ) :
    corrected s N (c + d) = corrected s N c + corrected s N d := by
  simp only [corrected, trunc_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib, map_add]
  abel

theorem trunc_single (N : ℕ) (p : ℕ × ℕ) (r : ℝ) :
    trunc s N (Finsupp.single p r) = if p.1 + p.2 < N then r • rowVec s p.1 p.2 else 0 := by
  classical
  have h : trunc s N (Finsupp.single p r) =
      ∑ q ∈ tri N, if q = p then r • rowVec s p.1 p.2 else 0 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q = p
    · rw [if_pos hq, hq, Finsupp.single_eq_same]
    · rw [if_neg hq, Finsupp.single_eq_of_ne hq, zero_smul]
  rw [h, Finset.sum_ite_eq']
  simp only [mem_tri]

theorem corrected_single_of_ne (N : ℕ) (p : ℕ × ℕ) (r : ℝ) (h : p.1 + p.2 ≠ N + 1 ∨ N < p.1) :
    corrected s N (Finsupp.single p r) = J (trunc s (N + 1) (Finsupp.single p r)) := by
  rw [corrected, Finset.sum_eq_zero, sub_zero]
  intro j hj
  have hjN := Finset.mem_range.mp hj
  have hne : (j, N + 1 - j) ≠ p := by
    rintro rfl
    simp only at h
    omega
  rw [Finsupp.single_eq_of_ne hne, zero_smul]

theorem corrected_single_of_eq (N : ℕ) (p : ℕ × ℕ) (r : ℝ) (h : p.1 + p.2 = N + 1)
    (hN : p.1 ≤ N) :
    corrected s N (Finsupp.single p r) = -(r • (J ((s N).σ p.1) - (s p.1).F)) := by
  rw [corrected, trunc_single, if_neg (by omega), map_zero, zero_sub,
    Finset.sum_eq_single p.1]
  · have hp : (p.1, N + 1 - p.1) = p := Prod.ext rfl (by simp only; omega)
    rw [hp, Finsupp.single_eq_same]
  · intro j _ hj
    have hne : (j, N + 1 - j) ≠ p := fun h' ↦ hj (congrArg Prod.fst h')
    rw [Finsupp.single_eq_of_ne hne, zero_smul]
  · intro h'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hN)) h'

end Linear

section Estimates

variable {s : ℕ → Stage X} (hs : ∀ N, Good N s)

include hs

theorem subset_of_le {N M : ℕ} (h : N ≤ M) : (s N).A ⊆ (s M).A := by
  rcases h.eq_or_lt with rfl | h
  · exact Finset.Subset.refl _
  · exact (hs M).subset N h

/-- Exactness of the later stages on the functionals of an earlier stage. -/
theorem exact_of_le {N M j : ℕ} (hNM : N ≤ M) (hj : j ≤ M) {f : StrongDual ℝ X}
    (hf : f ∈ (s N).A ∨ f = (s N).e) : f ((s M).σ j) = (s j).F f := by
  apply (hs M).exact j hj
  rcases hNM.eq_or_lt with rfl | h
  · exact hf
  · rcases hf with hf | rfl
    · exact Or.inl ((hs M).subset N h hf)
    · exact Or.inl ((hs M).mem N h)

theorem F_eq_zero_of_le {N j : ℕ} (h : N ≤ j) {f : StrongDual ℝ X} (hf : f ∈ (s N).A) :
    (s j).F f = 0 := (hs j).F_A f (subset_of_le hs h hf)

/-- On the functionals of the next stage, a linear combination agrees with its corrected
truncation. -/
theorem apply_comb (N : ℕ) {f : StrongDual ℝ X} (hf : f ∈ (s (N + 1)).A) (c : ℕ × ℕ →₀ ℝ) :
    corrected s N c f = f (comb s c) := by
  induction c using Finsupp.induction_linear with
  | zero =>
    have h : corrected s N 0 = 0 := by
      simp [corrected, trunc]
    rw [h, map_zero, map_zero]
    rfl
  | add c d hc hd =>
    rw [corrected_add, map_add, map_add, ← hc, ← hd]
    rfl
  | single p r =>
    obtain ⟨j, k⟩ := p
    have hcomb : comb s (Finsupp.single (j, k) r) = r • rowVec s j k :=
      Finsupp.linearCombination_single ℝ r (j, k)
    rw [hcomb, map_smul]
    by_cases h1 : j + k < N + 1
    · rw [corrected_single_of_ne s N (j, k) r (Or.inl (ne_of_lt h1)), trunc_single, if_pos h1,
        NormedSpace.dual_def, map_smul]
    · by_cases h2 : j ≤ N ∧ j + k = N + 1
      · obtain ⟨hjN, hjk⟩ := h2
        obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        have hN : j + k = N := by omega
        rw [corrected_single_of_eq s N (j, k + 1) r hjk hjN]
        change -(r * (f ((s N).σ j) - (s j).F f)) = r * f (rowVec s j (k + 1))
        have h3 : f (rowVec s j (k + 1)) = (s j).F f - f ((s N).σ j) := by
          change f ((s (j + k + 1)).σ j - (s (j + k)).σ j) = _
          rw [hN, map_sub, exact_of_le hs le_rfl (by omega) (Or.inl hf)]
        rw [h3]
        ring
      · rw [corrected_single_of_ne s N (j, k) r (by simp only; omega), trunc_single,
          if_neg (by simpa using h1), map_zero]
        have h3 : f (rowVec s j k) = 0 := by
          cases k with
          | zero =>
            change f ((s j).σ j) = 0
            have hj : N + 1 ≤ j := by omega
            rw [exact_of_le hs hj le_rfl (Or.inl hf), F_eq_zero_of_le hs hj hf]
          | succ k =>
            change f ((s (j + k + 1)).σ j - (s (j + k)).σ j) = 0
            rw [map_sub, exact_of_le hs (by omega) (by omega) (Or.inl hf),
              exact_of_le hs (by omega) (by omega) (Or.inl hf), sub_self]
        rw [h3, smul_zero]
        rfl

omit hs in
theorem corrected_mem_span (N : ℕ) (c : ℕ × ℕ →₀ ℝ) :
    corrected s N c ∈ Submodule.span ℝ (stageVectors s (N + 1)) := by
  have hσ (m j : ℕ) (hm : m < N + 1) (hj : j ≤ m) :
      J ((s m).σ j) ∈ Submodule.span ℝ (stageVectors s (N + 1)) :=
    Submodule.subset_span ⟨m, hm, Or.inr ⟨j, hj, rfl⟩⟩
  refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
    (Submodule.sub_mem _ ?_ ?_))
  · rw [trunc, map_sum]
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hp' := mem_tri.mp hp
    obtain ⟨j, k⟩ := p
    simp only at hp'
    cases k with
    | zero => exact hσ j j hp' le_rfl
    | succ k =>
      change J ((s (j + k + 1)).σ j - (s (j + k)).σ j) ∈ _
      rw [map_sub]
      exact Submodule.sub_mem _ (hσ _ _ (by omega) (by omega)) (hσ _ _ (by omega) (by omega))
  · exact hσ N j (Nat.lt_succ_self N) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  · exact Submodule.subset_span ⟨j, Finset.mem_range.mp hj, Or.inl rfl⟩

theorem norm_corrected_le (N : ℕ) (c : ℕ × ℕ →₀ ℝ) :
    ‖corrected s N c‖ ≤ 2 * ‖comb s c‖ := by
  refine (hs (N + 1)).norming _ (corrected_mem_span N c) _ (norm_nonneg _) fun f hf ↦ ?_
  rw [apply_comb hs N hf, mul_comm]
  exact f.le_opNorm _

theorem norm_trunc_le (N : ℕ) (c : ℕ × ℕ →₀ ℝ) : ‖trunc s N c‖ ≤ 22 * ‖comb s c‖ := by
  cases N with
  | zero =>
    have h : trunc s 0 c = 0 := Finset.sum_eq_zero fun p hp ↦ absurd (mem_tri.mp hp) (by omega)
    rw [h, norm_zero]
    positivity
  | succ N =>
    have h1 := (hs N).select (fun j ↦ c (j, N + 1 - j))
      (∑ j ∈ Finset.range (N + 1), c (j, N + 1 - j) • (s N).σ j - trunc s (N + 1) c)
    have h2 : ∑ j ∈ Finset.range (N + 1), c (j, N + 1 - j) • (s j).F -
        J (∑ j ∈ Finset.range (N + 1), c (j, N + 1 - j) • (s N).σ j - trunc s (N + 1) c) =
        corrected s N c := by
      rw [corrected, map_sub, map_sum]
      simp only [smul_sub, Finset.sum_sub_distrib, map_smul]
      abel
    rw [h2] at h1
    have h3 : J (trunc s (N + 1) c) = corrected s N c +
        ∑ j ∈ Finset.range (N + 1), c (j, N + 1 - j) • (J ((s N).σ j) - (s j).F) := by
      rw [corrected, sub_add_cancel]
    have h4 := norm_add_le (corrected s N c)
      (∑ j ∈ Finset.range (N + 1), c (j, N + 1 - j) • (J ((s N).σ j) - (s j).F))
    rw [← h3, norm_J] at h4
    have h5 := norm_corrected_le hs N c
    linarith

theorem G_apply_F (i j : ℕ) : (s i).G (s j).F = if i = j then 1 else 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg h.ne]
    exact (hs j).lt_G i h
  · rw [if_pos rfl]
    exact (hs i).G_F
  · rw [if_neg h.ne']
    exact (hs i).G_lt j h

theorem abs_coeff_succ_le (j k : ℕ) (c : ℕ × ℕ →₀ ℝ) :
    |c (j, k + 1)| ≤ 2 * ‖(s j).G‖ * ‖comb s c‖ := by
  have h1 : (s j).G (corrected s (j + k) c) = c (j, k + 1) := by
    rw [corrected, map_sub, (hs j).G_J, zero_sub, map_sum, Finset.sum_eq_single j]
    · rw [map_smul, map_sub, (hs j).G_J, G_apply_F hs, if_pos rfl]
      have h2 : j + k + 1 - j = k + 1 := by omega
      rw [h2, smul_eq_mul]
      ring
    · intro i _ hij
      rw [map_smul, map_sub, (hs j).G_J, G_apply_F hs, if_neg (Ne.symm hij), sub_zero, smul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [← h1]
  refine ((s j).G.le_opNorm _).trans ?_
  have h2 := mul_le_mul_of_nonneg_left (norm_corrected_le hs (j + k) c) (norm_nonneg (s j).G)
  linarith

omit hs in
theorem trunc_succ_sub (j : ℕ) (c : ℕ × ℕ →₀ ℝ) : trunc s (j + 1) c - trunc s j c =
    ∑ i ∈ Finset.range (j + 1), c (i, j - i) • rowVec s i (j - i) := by
  classical
  have hsub : tri j ⊆ tri (j + 1) := fun p hp ↦ mem_tri.mpr ((mem_tri.mp hp).trans (by omega))
  rw [trunc, trunc, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine Finset.sum_bij' (fun p _ ↦ p.1) (fun i _ ↦ (i, j - i)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have h := mem_tri.mp (Finset.mem_sdiff.mp hp).1
    exact Finset.mem_range.mpr (by omega)
  · intro i hi
    have h := Finset.mem_range.mp hi
    rw [Finset.mem_sdiff, mem_tri, mem_tri]
    simp only
    omega
  · intro p hp
    have h1 := mem_tri.mp (Finset.mem_sdiff.mp hp).1
    have h2 : ¬ p.1 + p.2 < j := fun h ↦ (Finset.mem_sdiff.mp hp).2 (mem_tri.mpr h)
    exact Prod.ext rfl (by simp only; omega)
  · intro i _
    rfl
  · intro p hp
    have h1 := mem_tri.mp (Finset.mem_sdiff.mp hp).1
    have h2 : ¬ p.1 + p.2 < j := fun h ↦ (Finset.mem_sdiff.mp hp).2 (mem_tri.mpr h)
    have h3 : j - p.1 = p.2 := by omega
    rw [h3]

theorem exists_abs_coeff_zero_le (j : ℕ) :
    ∃ B : ℝ, ∀ c : ℕ × ℕ →₀ ℝ, |c (j, 0)| ≤ B * ‖comb s c‖ := by
  let K : ℝ := ∑ i ∈ Finset.range j, 2 * ‖(s i).G‖ * ‖(s j).e (rowVec s i (j - i))‖
  refine ⟨‖(s j).e‖ * 44 + K, fun c ↦ ?_⟩
  have h1 := congrArg (s j).e (trunc_succ_sub (s := s) j c)
  have he : (s j).e (rowVec s j (j - j)) = 1 := by
    rw [Nat.sub_self]
    change (s j).e ((s j).σ j) = 1
    rw [exact_of_le hs le_rfl le_rfl (Or.inr rfl)]
    exact (hs j).F_e
  rw [Finset.sum_range_succ, map_add, map_smul, he, smul_eq_mul, mul_one, Nat.sub_self,
    map_sum] at h1
  have h2 : c (j, 0) = (s j).e (trunc s (j + 1) c - trunc s j c) -
      ∑ i ∈ Finset.range j, (s j).e (c (i, j - i) • rowVec s i (j - i)) := by
    rw [h1, add_sub_cancel_left]
  have h3 : |(s j).e (trunc s (j + 1) c - trunc s j c)| ≤ ‖(s j).e‖ * 44 * ‖comb s c‖ := by
    refine ((s j).e.le_opNorm _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h4 := norm_sub_le (trunc s (j + 1) c) (trunc s j c)
    have h5 := norm_trunc_le hs (j + 1) c
    have h6 := norm_trunc_le hs j c
    linarith
  have h4 : |∑ i ∈ Finset.range j, (s j).e (c (i, j - i) • rowVec s i (j - i))| ≤
      K * ‖comb s c‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hij := Finset.mem_range.mp hi
    obtain ⟨k, hk⟩ : ∃ k, j - i = k + 1 := ⟨j - i - 1, by omega⟩
    rw [map_smul, smul_eq_mul, abs_mul, hk]
    have h5 := mul_le_mul_of_nonneg_right (abs_coeff_succ_le hs i k c)
      (abs_nonneg ((s j).e (rowVec s i (k + 1))))
    rw [← Real.norm_eq_abs ((s j).e (rowVec s i (k + 1)))] at h5 ⊢
    linarith
  rw [h2, add_mul]
  exact (abs_sub _ _).trans (add_le_add h3 h4)

theorem exists_abs_coeff_le :
    ∃ B : ℕ → ℝ, ∀ (c : ℕ × ℕ →₀ ℝ) (p : ℕ × ℕ), |c p| ≤ B p.1 * ‖comb s c‖ := by
  choose B hB using exists_abs_coeff_zero_le hs
  refine ⟨fun j ↦ max (B j) (2 * ‖(s j).G‖), fun c p ↦ ?_⟩
  obtain ⟨j, k⟩ := p
  cases k with
  | zero =>
    exact (hB j c).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  | succ k =>
    exact (abs_coeff_succ_le hs j k c).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

theorem norm_σ_le {N j : ℕ} (hj : j ≤ N) : ‖(s N).σ j‖ ≤ 11 := by
  classical
  have hsum (g : ℕ → StrongDual ℝ (StrongDual ℝ X)) :
      ∑ i ∈ Finset.range (N + 1), (if i = j then (1 : ℝ) else 0) • g i = g j := by
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl, one_smul]
    · intro i _ hij
      rw [if_neg hij, zero_smul]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) h
  have h1 := (hs N).select (fun i ↦ if i = j then 1 else 0) 0
  rw [hsum, hsum, map_zero, sub_zero] at h1
  have h2 := norm_add_le (J ((s N).σ j) - (s j).F) (s j).F
  rw [sub_add_cancel, norm_J] at h2
  have h3 := (hs j).norm_F
  linarith

omit hs in
theorem sum_rowVec (j N : ℕ) : ∑ k ∈ Finset.range (N + 1), rowVec s j k = (s (j + N)).σ j := by
  induction N with
  | zero => rw [Finset.sum_range_one]; rfl
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    change _ + ((s (j + N + 1)).σ j - (s (j + N)).σ j) = _
    rw [add_sub_cancel]
    rfl

theorem norm_sum_rowVec_le (j N : ℕ) : ‖∑ k ∈ Finset.range N, rowVec s j k‖ ≤ 11 := by
  cases N with
  | zero => rw [Finset.sum_range_zero, norm_zero]; norm_num
  | succ N =>
    rw [sum_rowVec]
    exact norm_σ_le hs (Nat.le_add_right j N)

end Estimates

/-- A Banach space whose canonical image has infinite codimension in the bidual has a closed
subspace with a row system over the finite sequences. -/
theorem exists_rowSystem [CompleteSpace X] (hX : ¬ FiniteDimensional ℝ
      (StrongDual ℝ (StrongDual ℝ X) ⧸ LinearMap.range (J).toLinearMap)) :
    ∃ Z : Submodule ℝ X, IsClosed (Z : Set X) ∧ Nonempty (RowSystem (List ℕ) Z) := by
  classical
  obtain ⟨s, hs⟩ := exists_stages hX
  obtain ⟨B, hB⟩ := exists_abs_coeff_le hs
  obtain ⟨φ, hφ, hφn⟩ := exists_coordinates (fun p : ℕ × ℕ ↦ rowVec s p.1 p.2) (fun p ↦ B p.1) hB
  let S : Submodule ℝ X := Submodule.span ℝ (range fun p : ℕ × ℕ ↦ rowVec s p.1 p.2)
  let Z : Submodule ℝ X := S.topologicalClosure
  have hvec (j k : ℕ) : rowVec s j k ∈ Z :=
    S.le_topologicalClosure (Submodule.subset_span ⟨(j, k), rfl⟩)
  have hrow (j k : ℕ) : comb s (Finsupp.single (j, k) 1) = rowVec s j k := by
    rw [comb, Finsupp.linearCombination_single, one_smul]
  have hφvec (p q : ℕ × ℕ) : φ p (rowVec s q.1 q.2) = Finsupp.single q (1 : ℝ) p := by
    rw [← hrow]
    exact hφ p _
  let P (N : ℕ) (x : X) : X := ∑ p ∈ tri N, φ p x • rowVec s p.1 p.2
  have hPcont (N : ℕ) : Continuous (P N) :=
    continuous_finsetSum _ fun p _ ↦ (φ p).continuous.smul continuous_const
  have hPcomb (N : ℕ) (c : ℕ × ℕ →₀ ℝ) : P N (comb s c) = trunc s N c :=
    Finset.sum_congr rfl fun p _ ↦ by rw [show φ p (comb s c) = c p from hφ p c]
  have hS {x : X} (hx : x ∈ S) : ∃ c, comb s c = x :=
    Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  have hPle (N : ℕ) (x : X) (hx : x ∈ Z) : ‖P N x‖ ≤ 22 * ‖x‖ := by
    have hcl : IsClosed {x : X | ‖P N x‖ ≤ 22 * ‖x‖} :=
      isClosed_le (hPcont N).norm (continuous_const.mul continuous_norm)
    have hsub : (S : Set X) ⊆ {x : X | ‖P N x‖ ≤ 22 * ‖x‖} := by
      intro y hy
      obtain ⟨c, rfl⟩ := hS hy
      change ‖P N (comb s c)‖ ≤ _
      rw [hPcomb]
      exact norm_trunc_le hs N c
    exact closure_minimal hsub hcl hx
  have hPsub (N : ℕ) (x y : X) : P N (x - y) = P N x - P N y := by
    simp only [P, map_sub, sub_smul, Finset.sum_sub_distrib]
  have hPlim (x : X) (hx : x ∈ Z) : Tendsto (fun N ↦ P N x) atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (show x ∈ closure (S : Set X) from hx)
      (ε / 24) (by positivity)
    obtain ⟨c, rfl⟩ := hS hy
    obtain ⟨N₀, hN₀⟩ : ∃ N₀, ∀ p ∈ c.support, p.1 + p.2 < N₀ :=
      ⟨c.support.sup (fun p ↦ p.1 + p.2) + 1, fun p hp ↦
        Nat.lt_succ_of_le (Finset.le_sup (f := fun p : ℕ × ℕ ↦ p.1 + p.2) hp)⟩
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have h1 : P N (comb s c) = comb s c := by
      rw [hPcomb, comb, Finsupp.linearCombination_apply, Finsupp.sum]
      refine (Finset.sum_subset (fun p hp ↦ mem_tri.mpr ((hN₀ p hp).trans_le hN))
        fun p _ hp ↦ ?_).symm
      rw [Finsupp.notMem_support_iff.mp hp, zero_smul]
    have h2 : P N x - x = P N (x - comb s c) - (x - comb s c) := by
      rw [hPsub, h1]
      abel
    have h3 := hPle N (x - comb s c) (Z.sub_mem hx (S.le_topologicalClosure hy))
    rw [dist_eq_norm] at hxy ⊢
    rw [h2]
    have h4 := norm_sub_le (P N (x - comb s c)) (x - comb s c)
    linarith
  let e : List ℕ ≃ ℕ := Denumerable.eqv (List ℕ)
  let ι : ℕ × ℕ ↪ List ℕ × ℕ := ⟨fun p ↦ (e.symm p.1, p.2), fun p q h ↦ by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (e.symm.injective h1) h2⟩
  have hproj (N : ℕ) (x : Z) : ((∑ p ∈ (tri N).map ι,
      ((φ (e p.1, p.2)).comp Z.subtypeL) x • (⟨rowVec s (e p.1) p.2, hvec _ _⟩ : Z) : Z) : X) =
      P N x := by
    rw [Finset.sum_map, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change φ (e (e.symm p.1), p.2) (x : X) • rowVec s (e (e.symm p.1)) p.2 = _
    rw [e.apply_symm_apply]
  refine ⟨Z, S.isClosed_topologicalClosure, ⟨{
    vec := fun u k ↦ ⟨rowVec s (e u) k, hvec _ _⟩
    coord := fun u k ↦ (φ (e u, k)).comp Z.subtypeL
    coord_self := fun u k ↦ ?_
    coord_of_ne := fun u k v m h ↦ ?_
    rowBound := 11
    norm_rowSum_le := fun u N ↦ ?_
    coordBound := fun u ↦ |B (e u)|
    norm_coord_le := fun u k ↦ ?_
    block := fun N ↦ (tri N).map ι
    rowLength := fun u N ↦ N - e u
    mem_block := fun N u k ↦ ?_
    projBound := 22
    norm_proj_le := fun N x ↦ ?_
    tendsto_proj := fun x ↦ ?_ }⟩⟩
  · change φ (e u, k) (rowVec s (e u) k) = 1
    rw [hφvec (e u, k) (e u, k), Finsupp.single_eq_same]
  · change φ (e u, k) (rowVec s (e v) m) = 0
    refine (hφvec (e u, k) (e v, m)).trans (Finsupp.single_eq_of_ne fun h' ↦ h ?_)
    have h1 : e u = e v := congrArg Prod.fst h'
    have h2 : k = m := congrArg Prod.snd h'
    rw [e.injective h1, h2]
  · have h1 : ((∑ m ∈ Finset.range N, (⟨rowVec s (e u) m, hvec _ _⟩ : Z) : Z) : X) =
        ∑ m ∈ Finset.range N, rowVec s (e u) m := Submodule.coe_sum _ _ _
    change ‖((∑ m ∈ Finset.range N, (⟨rowVec s (e u) m, hvec _ _⟩ : Z) : Z) : X)‖ ≤ 11
    rw [h1]
    exact norm_sum_rowVec_le hs (e u) N
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x ↦ ?_
    exact (φ (e u, k)).le_of_opNorm_le (hφn (e u, k)) (x : X)
  · rw [Finset.mem_map]
    constructor
    · rintro ⟨p, hp, hpe⟩
      have h1 : e.symm p.1 = u := congrArg Prod.fst hpe
      have h2 : p.2 = k := congrArg Prod.snd hpe
      have h3 := mem_tri.mp hp
      have h4 : e u = p.1 := by rw [← h1, e.apply_symm_apply]
      omega
    · intro hk
      refine ⟨(e u, k), mem_tri.mpr (by simp only; omega), ?_⟩
      exact Prod.ext (e.symm_apply_apply u) rfl
  · change ‖((∑ p ∈ (tri N).map ι,
      ((φ (e p.1, p.2)).comp Z.subtypeL) x • (⟨rowVec s (e p.1) p.2, hvec _ _⟩ : Z) : Z) : X)‖ ≤ _
    rw [hproj]
    exact hPle N x x.property
  · rw [tendsto_subtype_rng]
    refine (hPlim x x.property).congr fun N ↦ ?_
    exact (hproj N x).symm

end Papers.ComplexityPolishSubgroups20261115.DavisJohnson

#print axioms Papers.ComplexityPolishSubgroups20261115.DavisJohnson.exists_rowSystem
