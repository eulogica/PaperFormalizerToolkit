module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.GroupTheory.OrderOfElement

/-!
# A mixing sequence in a locally finite group

Let Λ be a countable locally finite group. There is a sequence g₀, g₁, … in Λ with the following
property. Let Λ act by linear isometries on a normed space, and let B₀, B₁, … be a bounded sequence
of vectors such that B_k is the mean of B_{k+1} and g_k B_{k+1} for all k. Then a subsequence of the
B_k that starts at places that do not depend on the action converges to a vector fixed by Λ, if the
space is complete.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.UnitaryCocycles

open Filter Topology

universe u v

variable {G : Type u} [Group G]

section Means

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E] (α : G →* (E →ₗ[ℂ] E))

/-- [The iterated mean](goal) along [a list of group elements](hyp:α): the empty list gives B, and
h, L gives the mean of M and hM, where M belongs to L. -/
noncomputable def listMean (B : E) : List G → E
  | [] => B
  | h :: L => (2⁻¹ : ℂ) • (listMean B L + α h (listMean B L))

theorem listMean_append (B : E) (L L' : List G) :
    listMean α B (L ++ L') = listMean α (listMean α B L') L := by
  induction L with
  | nil => rfl
  | cons h L ih => simp only [List.cons_append, listMean, ih]

variable {α} (hα : ∀ g B, ‖α g B‖ = ‖B‖)

theorem norm_half_add_le {x y : E} {c : ℝ} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) :
    ‖(2⁻¹ : ℂ) • (x + y)‖ ≤ c := by
  rw [norm_smul, norm_inv, Complex.norm_ofNat]
  have h1 := norm_add_le x y
  linarith

include hα in
theorem norm_listMean_le (B : E) (L : List G) : ‖listMean α B L‖ ≤ ‖B‖ := by
  induction L with
  | nil => exact le_rfl
  | cons h L ih => exact norm_half_add_le ih ((hα h _).trans_le ih)

/-- [A mean of vectors moved little by a finite subgroup F](hyp:hB), along [elements of F](hyp:hL),
[stays near the vector](goal). -/
theorem norm_listMean_sub_le {F : Subgroup G} {B : E} {η : ℝ} (hB : ∀ h ∈ F, ‖α h B - B‖ ≤ η)
    {L : List G} (hL : ∀ h ∈ L, h ∈ F) : ‖listMean α B L - B‖ ≤ η := by
  have h1 : ∀ h ∈ F, ‖α h (listMean α B L) - B‖ ≤ η := by
    induction L with
    | nil => exact hB
    | cons k L ih =>
      have h2 := ih fun h hh ↦ hL h (List.mem_cons_of_mem k hh)
      intro h hh
      have h3 : α h (listMean α B (k :: L)) - B = (2⁻¹ : ℂ) •
          ((α h (listMean α B L) - B) + (α (h * k) (listMean α B L) - B)) := by
        simp only [listMean, map_smul, map_add, map_mul, Module.End.mul_apply]
        module
      rw [h3]
      exact norm_half_add_le (h2 h hh) (h2 _ (mul_mem hh (hL k List.mem_cons_self)))
  have h2 := h1 1 (one_mem F)
  rwa [map_one, Module.End.one_apply] at h2

include hα in
/-- [The iterated mean along L dominates a multiple of the sum of the vectors hB for h in
L](goal). -/
theorem norm_listMean_sub_sum_le (B : E) (L : List G) :
    ‖listMean α B L - ((2⁻¹ : ℂ) ^ L.length) • (B + (L.map fun h ↦ α h B).sum)‖ ≤
      (1 - (2⁻¹ : ℝ) ^ L.length * (L.length + 1)) * ‖B‖ := by
  have hsum (L : List G) : ‖(L.map fun h ↦ α h B).sum‖ ≤ L.length * ‖B‖ := by
    induction L with
    | nil => simp
    | cons h L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      refine (norm_add_le _ _).trans ?_
      rw [hα]
      linarith
  induction L with
  | nil => simp [listMean]
  | cons h L ih =>
    set X := listMean α B L
    set Z := (L.map fun h ↦ α h B).sum with hZ
    set n := L.length with hn
    set D := X - ((2⁻¹ : ℂ) ^ n) • (B + Z) with hD
    have h1 : listMean α B (h :: L) - ((2⁻¹ : ℂ) ^ (h :: L).length) •
        (B + ((h :: L).map fun h ↦ α h B).sum) =
          (2⁻¹ : ℂ) • (D + α h D) + ((2⁻¹ : ℂ) ^ (n + 1)) • α h Z := by
      simp only [List.length_cons, List.map_cons, List.sum_cons, listMean, ← hZ, ← hn]
      change (2⁻¹ : ℂ) • (X + α h X) - _ = _
      rw [hD, map_sub, map_smul, map_add, pow_succ]
      module
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have h2 := norm_half_add_le ih ((hα h D).trans_le ih)
    have h3 : ‖((2⁻¹ : ℂ) ^ (n + 1)) • α h Z‖ ≤ (2⁻¹ : ℝ) ^ (n + 1) * (n * ‖B‖) := by
      rw [norm_smul, norm_pow, norm_inv, Complex.norm_ofNat, hα]
      exact mul_le_mul_of_nonneg_left (hsum L) (by positivity)
    refine (add_le_add h2 h3).trans (le_of_eq ?_)
    rw [List.length_cons, ← hn]
    push_cast
    ring

end Means

/-- For [a finite subgroup F](hyp:F) and [a positive ε](hyp:hε) there is [a list of elements of F
such that each iterated mean along the list is moved by F by at most ε times the norm of the given
vector](goal). -/
theorem exists_list_mixing (F : Subgroup G) [Finite F] {ε : ℝ} (hε : 0 < ε) :
    ∃ L : List G, L ≠ [] ∧ (∀ h ∈ L, h ∈ F) ∧ ∀ (E : Type v) [NormedAddCommGroup E]
      [NormedSpace ℂ E] (α : G →* (E →ₗ[ℂ] E)), (∀ g B, ‖α g B‖ = ‖B‖) → ∀ (B : E), ∀ h ∈ F,
        ‖α h (listMean α B L) - listMean α B L‖ ≤ ε * ‖B‖ := by
  classical
  have := Fintype.ofFinite F
  let L₀ : List G := (Finset.univ : Finset F).toList.map Subtype.val
  have hL₀ : ∀ h ∈ L₀, h ∈ F := fun h hh ↦ by
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hh
    exact k.property
  let m := L₀.length
  have hm : 0 < m := by
    simp only [m, L₀, List.length_map, Finset.length_toList]
    exact Finset.card_pos.mpr ⟨1, Finset.mem_univ _⟩
  let r : ℝ := 1 - (2⁻¹ : ℝ) ^ m * m
  have hr : r = 1 - (2⁻¹ : ℝ) ^ m * m := rfl
  have hr0 : 0 ≤ r := by
    have h1 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
    have h2 : (2⁻¹ : ℝ) ^ m * m ≤ (2⁻¹ : ℝ) ^ m * 2 ^ m := by gcongr
    rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow] at h2
    linarith
  have hr1 : r < 1 := by
    have h1 : 0 < (2⁻¹ : ℝ) ^ m * m := by positivity
    linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by positivity) hr1
  let W (n : ℕ) : List G := (List.replicate n L₀).flatten
  have hW (n : ℕ) : W (n + 1) = L₀ ++ W n := by
    simp only [W, List.replicate_succ, List.flatten_cons]
  have hWF (n : ℕ) : ∀ h ∈ W n, h ∈ F := fun h hh ↦ by
    obtain ⟨l, hl, hl'⟩ := List.mem_flatten.mp hh
    exact hL₀ h (List.eq_of_mem_replicate hl ▸ hl')
  refine ⟨W (N + 1), ?_, hWF _, fun E _ _ α hα B h hh ↦ ?_⟩
  · rw [hW]
    intro h1
    have h2 : L₀ = [] := (List.append_eq_nil_iff.mp h1).1
    exact hm.ne' (List.length_eq_zero_iff.mpr h2)
  -- the mean over the subgroup
  let S (B : E) : E := ∑ k : F, α k B
  have hS (B : E) : (L₀.map fun h ↦ α h B).sum = S B := by
    simp only [L₀, List.map_map, S]
    exact Finset.sum_map_toList _ _
  have hSα (B : E) {h : G} (hh : h ∈ F) : S (α h B) = S B := by
    refine Fintype.sum_equiv (Equiv.mulRight ⟨h, hh⟩) _ _ fun k ↦ ?_
    change α k (α h B) = α (k * h) B
    rw [map_mul, Module.End.mul_apply]
  have hαS (B : E) {h : G} (hh : h ∈ F) : α h (S B) = S B := by
    simp only [S, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft ⟨h, hh⟩) _ _ fun k ↦ ?_
    change α h (α k B) = α (h * k) B
    rw [map_mul, Module.End.mul_apply]
  have hSL (B : E) {L : List G} (hL : ∀ h ∈ L, h ∈ F) : S (listMean α B L) = S B := by
    induction L with
    | nil => rfl
    | cons k L ih =>
      have h1 := ih fun h hh ↦ hL h (List.mem_cons_of_mem k hh)
      have h2 : S (listMean α B (k :: L)) =
          (2⁻¹ : ℂ) • (S (listMean α B L) + S (α k (listMean α B L))) := by
        simp only [S, listMean, map_smul, map_add, Finset.smul_sum, Finset.sum_add_distrib,
          smul_add]
      rw [h2, hSα _ (hL k List.mem_cons_self), h1]
      module
  -- the iterated mean is a contraction on the vectors of mean zero
  have hcontr (B : E) (hB : S B = 0) : ‖listMean α B L₀‖ ≤ r * ‖B‖ := by
    have h1 := norm_listMean_sub_sum_le hα B L₀
    rw [hS, hB, add_zero] at h1
    have h2 : ‖((2⁻¹ : ℂ) ^ L₀.length) • B‖ = (2⁻¹ : ℝ) ^ m * ‖B‖ := by
      rw [norm_smul, norm_pow, norm_inv, Complex.norm_ofNat]
    have h3 := norm_le_norm_sub_add (listMean α B L₀) (((2⁻¹ : ℂ) ^ L₀.length) • B)
    rw [h2] at h3
    refine h3.trans ((add_le_add_left h1 _).trans (le_of_eq ?_))
    change (1 - (2⁻¹ : ℝ) ^ m * (m + 1)) * ‖B‖ + (2⁻¹ : ℝ) ^ m * ‖B‖ =
      (1 - (2⁻¹ : ℝ) ^ m * m) * ‖B‖
    ring
  have hpow (B : E) (hB : S B = 0) (n : ℕ) : ‖listMean α B (W n)‖ ≤ r ^ n * ‖B‖ := by
    induction n with
    | zero => simp [W, listMean]
    | succ n ih =>
      rw [hW, listMean_append]
      refine (hcontr _ (by rw [hSL B (hWF n), hB])).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih hr0
  have hadd (A B : E) (L : List G) :
      listMean α (A + B) L = listMean α A L + listMean α B L := by
    induction L with
    | nil => rfl
    | cons k L ih =>
      simp only [listMean, ih, map_add]
      module
  have hfix (B : E) (hB : ∀ h ∈ F, α h B = B) {L : List G} (hL : ∀ h ∈ L, h ∈ F) :
      listMean α B L = B := by
    induction L with
    | nil => rfl
    | cons k L ih =>
      rw [listMean, ih fun h hh ↦ hL h (List.mem_cons_of_mem k hh), hB k (hL k List.mem_cons_self)]
      module
  let c : ℂ := (Fintype.card F : ℂ)⁻¹
  have hc : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let P := c • S B
  have hP : ∀ h ∈ F, α h P = P := fun h hh ↦ by simp only [P, map_smul, hαS B hh]
  have hSP : S P = S B := by
    simp only [S]
    rw [Finset.sum_congr rfl fun (k : F) _ ↦ hP k k.property, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ]
    simp only [P, c]
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hPn : ‖P‖ ≤ ‖B‖ := by
    simp only [P, c]
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have h1 : ‖S B‖ ≤ Fintype.card F * ‖B‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp only [hα, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [inv_mul_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
    exact h1
  let D := B - P
  have hD : S D = 0 := by
    have h1 : S D = S B - S P := by simp only [S, D, map_sub, Finset.sum_sub_distrib]
    rw [h1, hSP, sub_self]
  have hBD : listMean α B (W (N + 1)) = P + listMean α D (W (N + 1)) := by
    have h1 : B = P + D := by simp only [D]; abel
    conv_lhs => rw [h1]
    rw [hadd, hfix P hP (hWF _)]
  have hDn : ‖listMean α D (W (N + 1))‖ ≤ ε / 4 * (2 * ‖B‖) := by
    refine (hpow D hD (N + 1)).trans ?_
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · rw [pow_succ]
      exact (mul_le_of_le_one_right (pow_nonneg hr0 N) hr1.le).trans hN.le
    · refine (norm_sub_le _ _).trans ?_
      linarith
  rw [hBD, map_add, hP h hh, add_sub_add_left_eq_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [hα]
  linarith

/-- [A mixing sequence](goal): [a sequence g₀, g₁, … in a group](hyp:g), with [places n₀ < n₁ <
…](hyp:n). If the group acts by linear isometries on a Banach space and B₀, B₁, … is a bounded
sequence such that B_k is the mean of B_{k+1} and g_k B_{k+1}, then the vectors B_{n_j} converge to
a vector fixed by the group. -/
def IsMixingSequence (g : ℕ → G) (n : ℕ → ℕ) : Prop :=
  StrictMono n ∧ ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (α : G →* (E →ₗ[ℂ] E)), (∀ g B, ‖α g B‖ = ‖B‖) → ∀ (B : ℕ → E) (C : ℝ), (∀ k, ‖B k‖ ≤ C) →
      (∀ k, B k = (2⁻¹ : ℂ) • (B (k + 1) + α (g k) (B (k + 1)))) →
        ∃ A, Tendsto (fun j ↦ B (n j)) atTop (𝓝 A) ∧ ∀ h, α h A = A

/-- **Existence of a mixing sequence**: [a countable group in which every finite set lies in a
finite subgroup](hyp:hG) [has a mixing sequence](goal). -/
theorem exists_mixing_sequence [Countable G]
    (hG : ∀ Q : Finset G, ∃ F : Subgroup G, Finite F ∧ ∀ g ∈ Q, g ∈ F) :
    ∃ (g : ℕ → G) (n : ℕ → ℕ), IsMixingSequence.{u, v} g n := by
  classical
  -- an increasing sequence of finite subgroups that covers the group
  obtain ⟨e, he⟩ := exists_surjective_nat G
  choose Φ hΦ hΦ' using hG
  let F₀ : ℕ → {F : Subgroup G // Finite F} := fun j ↦ Nat.rec ⟨⊥, inferInstance⟩
    (fun j F ↦ have := F.property
      ⟨Φ (insert (e j) (Set.toFinite (F.val : Set G)).toFinset), hΦ _⟩) j
  let F (j : ℕ) : Subgroup G := (F₀ j).val
  have hFfin (j : ℕ) : Finite (F j) := (F₀ j).property
  have hFs (j : ℕ) : F (j + 1) = Φ (insert (e j) (Set.toFinite (F j : Set G)).toFinset) := rfl
  have hFmono : Monotone F := monotone_nat_of_le_succ fun j x hx ↦ by
    rw [hFs]
    exact hΦ' _ x (Finset.mem_insert_of_mem ((Set.toFinite _).mem_toFinset.mpr hx))
  have hFe (j : ℕ) : e j ∈ F (j + 1) := by
    rw [hFs]
    exact hΦ' _ _ (Finset.mem_insert_self _ _)
  -- the lists and their concatenations
  choose L hL0 hLF hL using fun j ↦
    exists_list_mixing.{u, v} (F j) (show (0 : ℝ) < (1 / 2) ^ j by positivity)
  let W : ℕ → List G := fun j ↦ Nat.rec [] (fun j w ↦ w ++ L j) j
  have hW (j : ℕ) : W (j + 1) = W j ++ L j := rfl
  let n (j : ℕ) : ℕ := (W j).length
  have hn (j : ℕ) : n (j + 1) = n j + (L j).length := by simp only [n, hW, List.length_append]
  have hnm : StrictMono n := strictMono_nat_of_lt_succ fun j ↦ by
    rw [hn]
    exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr (hL0 j))
  have hprefix {i j : ℕ} (hij : i ≤ j) : W i <+: W j := by
    induction j, hij using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ j _ ih => exact ih.trans (hW j ▸ List.prefix_append _ _)
  let g (k : ℕ) : G := (W (k + 1)).getD k 1
  have hg (j t : ℕ) (ht : t < (L j).length) : g (n j + t) = (L j)[t] := by
    have h1 : n j + t < (W (j + 1)).length := by
      rw [hW, List.length_append]
      exact Nat.add_lt_add_left ht _
    have h2 : W (j + 1) <+: W (n j + t + 1) :=
      hprefix (Nat.succ_le_succ ((hnm.id_le j).trans (Nat.le_add_right _ _)))
    have h3 : n j + t < (W (n j + t + 1)).length := h1.trans_le h2.length_le
    simp only [g]
    rw [List.getD_eq_getElem _ _ h3, ← h2.getElem h1]
    simp only [hW]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
  refine ⟨g, n, hnm, fun E _ _ _ α hα B C hC hB ↦ ?_⟩
  -- the vectors at the places n_j are iterated means
  have hmean (j : ℕ) : B (n j) = listMean α (B (n (j + 1))) (L j) := by
    have h1 (s : ℕ) (hs : s ≤ (L j).length) :
        B (n j + s) = listMean α (B (n (j + 1))) ((L j).drop s) := by
      induction hs using Nat.decreasingInduction with
      | self => rw [List.drop_length, hn]; rfl
      | of_succ s hs ih =>
        rw [List.drop_eq_getElem_cons hs, listMean, ← hg j s hs, hB (n j + s)]
        rw [← ih]
        rfl
    exact h1 0 (Nat.zero_le _)
  have hinv (j : ℕ) : ∀ h ∈ F j, ‖α h (B (n j)) - B (n j)‖ ≤ (1 / 2) ^ j * C := fun h hh ↦ by
    rw [hmean]
    exact (hL j E α hα _ h hh).trans (mul_le_mul_of_nonneg_left (hC _) (by positivity))
  have hstep (j : ℕ) : dist (B (n j)) (B (n (j + 1))) ≤ C / 2 * (1 / 2) ^ j := by
    rw [dist_eq_norm]
    conv_lhs => rw [hmean j]
    refine (norm_listMean_sub_le (hinv (j + 1)) fun h hh ↦
      hFmono (Nat.le_succ j) (hLF j h hh)).trans (le_of_eq ?_)
    ring
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2) (C / 2) (by norm_num) hstep)
  refine ⟨A, hA, fun h ↦ ?_⟩
  obtain ⟨i, rfl⟩ := he h
  have hcont : Continuous (α (e i)) :=
    AddMonoidHomClass.continuous_of_bound (α (e i)) 1 fun B ↦ by rw [hα, one_mul]
  have h1 : Tendsto (fun j ↦ α (e i) (B (n j)) - B (n j)) atTop (𝓝 (α (e i) A - A)) :=
    ((hcont.tendsto A).comp hA).sub hA
  have h2 : Tendsto (fun j ↦ α (e i) (B (n j)) - B (n j)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (a := fun j ↦ (1 / 2 : ℝ) ^ j * C) ?_
    · filter_upwards [eventually_ge_atTop (i + 1)] with j hj
      exact hinv j _ (hFmono hj (hFe i))
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).mul_const C
  exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)

end Toolkit.Foundations.Operator.UnitaryCocycles
