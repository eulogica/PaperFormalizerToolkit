module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OstrovskiiRowSystem

/-!
# The derived sets of the tree subspace exhaust the dual

The subspace attached to a tree with root of type `a` has the whole dual as its weak-star derived
set of order `a + 1`.
-/

@[expose] public section

namespace WeakStarDerivative

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem subset_first (L : Set (WeakDual ℝ E)) : L ⊆ first L := by
  intro φ hφ
  obtain ⟨n, hn⟩ := exists_nat_ge ‖WeakDual.toStrongDual φ‖
  refine mem_iUnion.mpr ⟨n, subset_closure ⟨hφ, hn.trans ?_⟩⟩
  exact_mod_cast Nat.le_succ n

theorem first_transfinite_subset (L : Set (WeakDual ℝ E)) {a b : CountableOrdinal} (h : a < b) :
    first (transfinite L a) ⊆ transfinite L b := by
  have hb : b.val ≠ 0 := by
    have h1 : a.val < b.val := h
    exact (lt_of_le_of_lt zero_le h1).ne'
  rw [transfinite_eq L b, if_neg hb]
  exact subset_iUnion (fun c : {c : CountableOrdinal // c < b} ↦ first (transfinite L c.val)) ⟨a, h⟩

theorem transfinite_subset_of_le (L : Set (WeakDual ℝ E)) {a b : CountableOrdinal} (h : a ≤ b) :
    transfinite L a ⊆ transfinite L b := by
  rcases h.eq_or_lt with rfl | h
  · exact Subset.rfl
  · exact (subset_first _).trans (first_transfinite_subset L h)

theorem subset_transfinite (L : Set (WeakDual ℝ E)) (a : CountableOrdinal) :
    L ⊆ transfinite L a := by
  by_cases ha : a.val = 0
  · rw [transfinite_eq, if_pos ha]
  · have h0 : transfinite L
        Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.zero = L := by
      rw [transfinite_eq]
      exact if_pos rfl
    have hle : Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.zero ≤ a := by
      change (0 : Ordinal) ≤ a.val
      exact zero_le
    exact h0.symm.subset.trans (transfinite_subset_of_le L hle)

/-- A weak-star limit of a sequence in a set with a uniform norm bound lies in the first derived
set. -/
theorem mem_first_of_tendsto {L : Set (WeakDual ℝ E)} {f : ℕ → WeakDual ℝ E} {φ : WeakDual ℝ E}
    {r : ℝ} (hf : ∀ n, f n ∈ closure (L ∩ bounded r))
    (hlim : ∀ x, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds (φ x))) : φ ∈ first L := by
  obtain ⟨n, hn⟩ := exists_nat_ge r
  have h1 : Filter.Tendsto f Filter.atTop (nhds φ) :=
    tendsto_iff_forall_eval_tendsto_topDualPairing.mpr hlim
  have h2 := isClosed_closure.mem_of_tendsto h1 (Filter.Eventually.of_forall hf)
  refine mem_iUnion.mpr ⟨n, closure_mono (inter_subset_inter_right _ ?_) h2⟩
  intro ψ hψ
  refine le_trans hψ (hn.trans ?_)
  exact_mod_cast Nat.le_succ n

end WeakStarDerivative

namespace Papers.ComplexityPolishSubgroups20261115.OstrovskiiTree

open Set Filter Topology WeakStarDerivative

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [TopologicalSpace.SeparableSpace Z] (R : RowSystem (List ℕ) Z)

theorem coordW_zero_mem (a : CountableOrdinal) (o : Ordinal.{0}) :
    ∀ u : List ℕ, arrival (nodeType a u) = o → ∀ c : CountableOrdinal, o ≤ c.val →
      coordW R u 0 ∈ transfinite (treeSpan R a : Set (WeakDual ℝ Z)) c := by
  refine WellFoundedLT.induction (motive := fun o ↦ ∀ u : List ℕ, arrival (nodeType a u) = o →
    ∀ c : CountableOrdinal, o ≤ c.val →
      coordW R u 0 ∈ transfinite (treeSpan R a : Set (WeakDual ℝ Z)) c) o ?_
  intro o ih u hu c hoc
  cases h : nodeType a u with
  | none => exact subset_transfinite _ c (Submodule.subset_span (Or.inr ⟨u, 0, h, rfl⟩))
  | some b =>
    rw [h, arrival_some] at hu
    have hbc : b < c := by
      change b.val < c.val
      exact (lt_add_one b.val).trans_le (hu.le.trans hoc)
    obtain ⟨S, hS⟩ := exists_submodule_transfinite (treeSpan R a) b
    have hchild (n : ℕ) : coordW R u 0 + coordW R u (n + 1) ∈ S := by
      have hle : arrival (nodeType a (n :: u)) ≤ b.val := by
        rw [nodeType_cons_of_some h]
        exact arrival_childType_le b n
      have h1 : coordW R (n :: u) 0 ∈ S := by
        have h2 := ih _ (hle.trans_lt ((lt_add_one b.val).trans_eq hu)) (n :: u) rfl b hle
        rwa [← hS] at h2
      have h2 : edge R u n ∈ S := by
        have h3 : edge R u n ∈ transfinite (treeSpan R a : Set (WeakDual ℝ Z)) b :=
          subset_transfinite _ b (Submodule.subset_span (Or.inl ⟨u, b, n, h, rfl⟩))
        rwa [← hS] at h3
      have h3 := S.add_mem h2 (S.smul_mem ((2 : ℝ) ^ n) h1)
      rwa [edge, sub_add_cancel] at h3
    refine first_transfinite_subset _ hbc ?_
    refine mem_first_of_tendsto (r := R.coordBound u + R.coordBound u)
      (f := fun n ↦ coordW R u 0 + coordW R u (n + 1)) (fun n ↦ subset_closure ⟨?_, ?_⟩) ?_
    · rw [← hS]
      exact hchild n
    · exact (norm_add_le (R.coord u 0) (R.coord u (n + 1))).trans
        (add_le_add (R.norm_coord_le u 0) (R.norm_coord_le u (n + 1)))
    · intro z
      have h1 := ((R.tendsto_coord u z).comp (tendsto_add_atTop_nat 1)).const_add (R.coord u 0 z)
      rw [add_zero] at h1
      exact h1

/-- The derived set of order `a + 1` is the whole dual. -/
theorem transfinite_treeSpan_succ_eq_univ (a : CountableOrdinal) :
    transfinite (treeSpan R a : Set (WeakDual ℝ Z)) a.succ = univ := by
  classical
  obtain ⟨S, hS⟩ := exists_submodule_transfinite (treeSpan R a) a
  have hbase (g : WeakDual ℝ Z) (hg : g ∈ treeSpan R a) : g ∈ S := by
    have h1 : g ∈ transfinite (treeSpan R a : Set (WeakDual ℝ Z)) a := subset_transfinite _ a hg
    rwa [← hS] at h1
  have hzero (n : ℕ) (u : List ℕ) : coordW R (n :: u) 0 ∈ S := by
    have h1 := coordW_zero_mem R a _ (n :: u) rfl a (arrival_nodeType_cons_le a n u)
    rwa [← hS] at h1
  have hsum (u : List ℕ) (b : CountableOrdinal) (hu : nodeType a u = some b) (n : ℕ) :
      coordW R u 0 + coordW R u (n + 1) ∈ S := by
    have h2 := hbase _ (Submodule.subset_span (Or.inl ⟨u, b, n, hu, rfl⟩))
    have h3 := S.add_mem h2 (S.smul_mem ((2 : ℝ) ^ n) (hzero n u))
    rwa [edge, sub_add_cancel] at h3
  have hcoord (n : ℕ) (u : List ℕ) (k : ℕ) : coordW R (n :: u) k ∈ S := by
    cases h : nodeType a (n :: u) with
    | none => exact hbase _ (Submodule.subset_span (Or.inr ⟨_, k, h, rfl⟩))
    | some b =>
      cases k with
      | zero => exact hzero n u
      | succ k =>
        have h1 := S.sub_mem (hsum _ b h k) (hzero n u)
        rwa [add_sub_cancel_left] at h1
  have hroot (n : ℕ) : coordW R [] 0 + coordW R [] (n + 1) ∈ S := hsum [] a (nodeType_nil a) n
  rw [eq_univ_iff_forall]
  intro h
  have hlt : a < a.succ := by
    change a.val < a.succ.val
    rw [CountableOrdinal.succ_val]
    exact lt_add_one _
  refine first_transfinite_subset _ hlt ?_
  set M : ℝ := ‖WeakDual.toStrongDual h‖ with hM
  have hMnonneg : 0 ≤ M := norm_nonneg _
  have hhle (z : Z) : |h z| ≤ M * ‖z‖ := (WeakDual.toStrongDual h).le_opNorm z
  have hBnonneg : 0 ≤ R.coordBound [] := (norm_nonneg _).trans (R.norm_coord_le [] 0)
  let g (N : ℕ) : WeakDual ℝ Z := ∑ p ∈ R.block N, h (R.vec p.1 p.2) • coordW R p.1 p.2
  have hg (N : ℕ) (z : Z) :
      g N z = h (∑ p ∈ R.block N, R.coord p.1 p.2 z • R.vec p.1 p.2) := by
    have h1 : g N z = ∑ p ∈ R.block N, h (R.vec p.1 p.2) * R.coord p.1 p.2 z := by
      have h2 := congrArg (fun f : StrongDual ℝ Z ↦ f z)
        (map_sum WeakDual.toStrongDual (fun p : List ℕ × ℕ ↦ h (R.vec p.1 p.2) • coordW R p.1 p.2)
          (R.block N))
      refine h2.trans ?_
      rw [sum_apply]
      rfl
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hgnorm (N : ℕ) : ‖WeakDual.toStrongDual (g N)‖ ≤ M * |R.projBound| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    change |g N z| ≤ _
    rw [hg]
    refine (hhle _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((R.norm_proj_le N z).trans ?_) hMnonneg
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  have hkappa (N : ℕ) : ∃ κ : ℝ, |κ| ≤ 3 * (M * R.rowBound) ∧
      ∀ m, g N + κ • coordW R [] (m + 1) ∈ S := by
    have hC := R.rowBound_nonneg
    have hrow : ∃ κ : ℝ, |κ| ≤ 3 * (M * R.rowBound) ∧ ∀ m,
        ∑ k ∈ Finset.range (R.rowLength [] N), h (R.vec [] k) • coordW R [] k +
          κ • coordW R [] (m + 1) ∈ S := by
      cases hlen : R.rowLength [] N with
      | zero =>
        refine ⟨0, by rw [abs_zero]; positivity, fun m ↦ ?_⟩
        rw [Finset.range_zero, Finset.sum_empty, zero_smul, add_zero]
        exact S.zero_mem
      | succ L =>
        let κ : ℝ := h (R.vec [] 0) - ∑ k ∈ Finset.range L, h (R.vec [] (k + 1))
        refine ⟨κ, ?_, fun m ↦ ?_⟩
        · have h0 : |h (R.vec [] 0)| ≤ M * R.rowBound :=
            (hhle _).trans (mul_le_mul_of_nonneg_left (R.norm_vec_zero_le []) hMnonneg)
          have h1 : |h (∑ k ∈ Finset.range (L + 1), R.vec [] k)| ≤ M * R.rowBound :=
            (hhle _).trans (mul_le_mul_of_nonneg_left (R.norm_rowSum_le [] _) hMnonneg)
          rw [map_sum, Finset.sum_range_succ'] at h1
          have h2 : κ = 2 * h (R.vec [] 0) -
              (∑ k ∈ Finset.range L, h (R.vec [] (k + 1)) + h (R.vec [] 0)) := by
            change h (R.vec [] 0) - _ = _
            ring
          rw [h2]
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        · have h1 : ∑ k ∈ Finset.range (L + 1), h (R.vec [] k) • coordW R [] k +
              κ • coordW R [] (m + 1) =
              ∑ k ∈ Finset.range L,
                h (R.vec [] (k + 1)) • (coordW R [] 0 + coordW R [] (k + 1)) +
              κ • (coordW R [] 0 + coordW R [] (m + 1)) := by
            rw [Finset.sum_range_succ']
            simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
            change _ + (h (R.vec [] 0) - ∑ k ∈ Finset.range L, h (R.vec [] (k + 1))) • _ = _ +
              ((h (R.vec [] 0) - ∑ k ∈ Finset.range L, h (R.vec [] (k + 1))) • _ +
                (h (R.vec [] 0) - ∑ k ∈ Finset.range L, h (R.vec [] (k + 1))) • _)
            simp only [sub_smul]
            abel
          rw [h1]
          exact S.add_mem (S.sum_mem fun k _ ↦ S.smul_mem _ (hroot k)) (S.smul_mem _ (hroot m))
    obtain ⟨κ, hκ, hmem⟩ := hrow
    refine ⟨κ, hκ, fun m ↦ ?_⟩
    have hsplit : g N = ∑ k ∈ Finset.range (R.rowLength [] N), h (R.vec [] k) • coordW R [] k +
        ∑ p ∈ (R.block N).filter (fun p ↦ p.1 ≠ []), h (R.vec p.1 p.2) • coordW R p.1 p.2 := by
      change ∑ p ∈ R.block N, h (R.vec p.1 p.2) • coordW R p.1 p.2 = _
      rw [← Finset.sum_filter_add_sum_filter_not (R.block N) (fun p ↦ p.1 = [])]
      congr 1
      refine Finset.sum_bij' (fun p _ ↦ p.2) (fun k _ ↦ (([] : List ℕ), k)) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨u, k⟩ hp
        obtain ⟨hp, rfl⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_range.mpr ((R.mem_block N _ k).mp hp)
      · intro k hk
        exact Finset.mem_filter.mpr ⟨(R.mem_block N [] k).mpr (Finset.mem_range.mp hk), rfl⟩
      · rintro ⟨u, k⟩ hp
        obtain ⟨-, rfl⟩ := Finset.mem_filter.mp hp
        rfl
      · intro k _
        rfl
      · rintro ⟨u, k⟩ hp
        obtain ⟨-, rfl⟩ := Finset.mem_filter.mp hp
        rfl
    rw [hsplit, add_right_comm]
    refine S.add_mem (hmem m) (S.sum_mem fun p hp ↦ S.smul_mem _ ?_)
    obtain ⟨-, hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨n, u, hnu⟩ := List.exists_cons_of_ne_nil hp
    rw [hnu]
    exact hcoord n u p.2
  set r : ℝ := M * |R.projBound| + 3 * (M * R.rowBound) * R.coordBound [] with hr
  refine mem_first_of_tendsto (r := r) (f := g) (fun N ↦ ?_) fun z ↦ ?_
  · obtain ⟨κ, hκ, hmem⟩ := hkappa N
    have hlim : Tendsto (fun m ↦ g N + κ • coordW R [] (m + 1)) atTop (𝓝 (g N)) := by
      refine tendsto_iff_forall_eval_tendsto_topDualPairing.mpr fun z ↦ ?_
      have h1 := (((R.tendsto_coord [] z).comp (tendsto_add_atTop_nat 1)).const_mul κ).const_add
        (g N z)
      rw [mul_zero, add_zero] at h1
      exact h1
    refine mem_closure_of_tendsto hlim (Eventually.of_forall fun m ↦ ⟨?_, ?_⟩)
    · rw [← hS]
      exact hmem m
    · change ‖WeakDual.toStrongDual (g N) + κ • R.coord [] (m + 1)‖ ≤ r
      refine (norm_add_le _ _).trans (add_le_add (hgnorm N) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hκ (R.norm_coord_le [] _) (norm_nonneg _) ((abs_nonneg κ).trans hκ)
  · simp only [hg]
    exact ((WeakDual.toStrongDual h).continuous.tendsto z).comp (R.tendsto_proj z)

/-- A Banach space with a row system over the finite sequences has, for every countable ordinal,
a subspace of the dual whose derived sets first exhaust the dual at the next ordinal. -/
theorem exists_submodule_adjacent_stages (R : RowSystem (List ℕ) Z) (a : CountableOrdinal) :
    ∃ L : Submodule ℝ (WeakDual ℝ Z), transfinite (L : Set (WeakDual ℝ Z)) a ≠ univ ∧
      transfinite (L : Set (WeakDual ℝ Z)) a.succ = univ :=
  ⟨treeSpan R a, transfinite_treeSpan_ne_univ R a, transfinite_treeSpan_succ_eq_univ R a⟩

end Papers.ComplexityPolishSubgroups20261115.OstrovskiiTree

open Papers.ComplexityPolishSubgroups20261115.OstrovskiiTree in
#print axioms exists_submodule_adjacent_stages
