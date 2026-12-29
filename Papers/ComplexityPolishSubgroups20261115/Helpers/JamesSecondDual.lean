module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.JamesCyclicSums
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# James's space: the basis and the second dual

R. C. James, A non-reflexive Banach space isometric with its second conjugate space, Proc. Nat.
Acad. Sci. U.S.A. 37 (1951), 174–177. The unit vectors form a basis of James's space, the canonical
image of the space in its second dual has codimension one, and the space is isometric to its second
dual.

An element `Φ` of the second dual is determined by the sequence `z` of its values at the coordinate
functionals, since these span a dense subspace of the dual. The sequence `z` has a limit `L`, and
`(-L, z 1 - L, z 2 - L, …)` is the element of James's space that corresponds to `Φ`.
-/

public section

namespace Papers.ComplexityPolishSubgroups20261115.James

open Set Filter
open scoped Topology ENNReal

noncomputable section

/-! ### The norm -/

theorem cyclicBlock_norm_sq_eq_cyclicSum (p : Path) (x : C0Real) :
    ‖cyclicBlock p x‖ ^ 2 = cyclicSum ((List.ofFn p.indices).map x) := by
  rw [cyclicBlock_norm_sq, List.map_ofFn, List.ofFn_succ]
  refine Eq.trans ?_ (link_ofFn (fun i ↦ x (p.indices i)) (x (p.indices 0))).symm
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : p.next i.castSucc = i.succ := by
      apply Fin.ext
      simp only [Path.next, Fin.val_castSucc, Fin.val_succ]
      exact Nat.mod_eq_of_lt (by omega)
    rw [this]
  · have : p.next (Fin.last _) = 0 := by
      apply Fin.ext
      simp [Path.next]
    rw [this]

/-- [The norm of a point of James's space](hyp:x) [bounds the cyclic sums](goal). -/
theorem cyclicBound_sequence (x : JamesSpace) : CyclicBound (sequence x) (‖x‖ ^ 2) := by
  intro l hl
  match l, hl with
  | [], _ => exact sq_nonneg _
  | [a], _ => simp [cyclicSum, link]
  | a :: b :: r, hl =>
    let p : Path := ⟨r.length, (a :: b :: r).get, fun i j hij ↦ List.pairwise_iff_get.mp hl i j hij⟩
    have h1 : cyclicSum ((a :: b :: r).map (sequence x)) = ‖cyclicBlock p (sequence x)‖ ^ 2 := by
      rw [cyclicBlock_norm_sq_eq_cyclicSum]
      congr 2
      exact (List.ofFn_get _).symm
    rw [h1, james_norm_eq_blocks]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero (blocks x) p) 2

theorem norm_le_of_cyclicBound (x : JamesSpace) {M : ℝ} (hM : 0 ≤ M)
    (h : CyclicBound (sequence x) (M ^ 2)) : ‖x‖ ≤ M := by
  rw [james_norm_eq_blocks]
  refine lp.norm_le_of_forall_le hM fun p ↦ ?_
  refine le_of_sq_le_sq ?_ hM
  refine (cyclicBlock_norm_sq_eq_cyclicSum p (sequence x)).trans_le (h _ ?_)
  exact List.pairwise_ofFn.mpr fun i j hij ↦ p.increasing hij

theorem ext_sequence {x y : JamesSpace} (h : ∀ i, sequence x i = sequence y i) : x = y :=
  Subtype.ext (DFunLike.ext _ _ h)

/-- [A null sequence](hyp:h0) with [bounded cyclic sums](hyp:h) as a point of James's space. -/
@[expose] def ofSeq (z : ℕ+ → ℝ) (h0 : Tendsto z atTop (𝓝 0)) (h : ∃ M, CyclicBound z M) :
    JamesSpace :=
  ofClassicalSequence ⟨z, h0, by
    obtain ⟨M, hM⟩ := h
    refine ⟨Real.sqrt M, fun p ↦ Real.le_sqrt_of_sq_le ?_⟩
    refine (cyclicBlock_norm_sq_eq_cyclicSum p (fromNullSequence z h0)).trans_le (hM _ ?_)
    exact List.pairwise_ofFn.mpr fun i j hij ↦ p.increasing hij⟩

@[simp] theorem sequence_ofSeq (z : ℕ+ → ℝ) (h0 h) (i : ℕ+) : sequence (ofSeq z h0 h) i = z i := rfl

@[simp] theorem sequence_add (x y : JamesSpace) (i : ℕ+) :
    sequence (x + y) i = sequence x i + sequence y i := rfl

@[simp] theorem sequence_sub (x y : JamesSpace) (i : ℕ+) :
    sequence (x - y) i = sequence x i - sequence y i := rfl

@[simp] theorem sequence_smul (c : ℝ) (x : JamesSpace) (i : ℕ+) :
    sequence (c • x) i = c * sequence x i := rfl

@[simp] theorem sequence_zero (i : ℕ+) : sequence (0 : JamesSpace) i = 0 := rfl

theorem sequence_sum {ι : Type*} (s : Finset ι) (x : ι → JamesSpace) (i : ℕ+) :
    sequence (∑ j ∈ s, x j) i = ∑ j ∈ s, sequence (x j) i := by
  simpa only [coordinateFunctional_apply] using map_sum (coordinateFunctional i) x s

theorem tendsto_cut (N : ℕ) (z : ℕ+ → ℝ) : Tendsto (cut N z) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N.succPNat] with i hi
  have : N < (i : ℕ) := hi
  simp [cut, not_le.mpr this]

/-! ### Truncations and the basis -/

/-- The first terms of a point of James's space, followed by zeros. -/
@[expose] def trunc (N : ℕ) : JamesSpace →L[ℝ] JamesSpace :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ofSeq (cut N (sequence x)) (tendsto_cut N _)
        ⟨_, (cyclicBound_sequence x).cutOff (sequence_tendsto_atTop _) N⟩
      map_add' := fun x y ↦ ext_sequence fun i ↦ by by_cases h : (i : ℕ) ≤ N <;> simp [cut, h]
      map_smul' := fun c x ↦ ext_sequence fun i ↦ by by_cases h : (i : ℕ) ≤ N <;> simp [cut, h] }
    1 fun x ↦ by
      rw [one_mul]
      exact norm_le_of_cyclicBound _ (norm_nonneg x)
        ((cyclicBound_sequence x).cutOff (sequence_tendsto_atTop _) N)

@[simp] theorem sequence_trunc (N : ℕ) (x : JamesSpace) (i : ℕ+) :
    sequence (trunc N x) i = if (i : ℕ) ≤ N then sequence x i else 0 := rfl

theorem norm_trunc_le (N : ℕ) (x : JamesSpace) : ‖trunc N x‖ ≤ ‖x‖ :=
  norm_le_of_cyclicBound _ (norm_nonneg x)
    ((cyclicBound_sequence x).cutOff (sequence_tendsto_atTop _) N)

/-- [The truncations of a point](hyp:x) [converge to the point](goal). -/
theorem tendsto_trunc (x : JamesSpace) : Tendsto (fun N ↦ trunc N x) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε ^ 2 / 16 := by positivity
  obtain ⟨N₁, hN₁⟩ := (cyclicBound_sequence x).exists_openSum_le hδ
  obtain ⟨K, hK⟩ : ∃ K : ℕ+, ∀ i ≥ K, |sequence x i| < ε / 8 := by
    have := Metric.tendsto_atTop.mp (sequence_tendsto_atTop (sequence x)) (ε / 8) (by positivity)
    simpa [Real.dist_eq] using this
  refine ⟨max N₁ K, fun N hN ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt (norm_le_of_cyclicBound _ (half_pos hε).le fun l hl ↦ ?_) (half_lt_self hε)
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := exists_split N l hl
  have hz₁ : ∀ y ∈ l₁.map (sequence (x - trunc N x)), y = 0 := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    simp [h₁ i hi]
  have hz₂ : l₂.map (sequence (x - trunc N x)) = l₂.map (sequence x) :=
    List.map_congr_left fun i hi ↦ by simp [not_le.mpr (h₂ i hi)]
  have hsmall : ∀ i ∈ l₂, |sequence x i| < ε / 8 := fun i hi ↦ by
    refine hK i (PNat.coe_le_coe _ _ |>.mp ?_)
    exact ((le_max_right N₁ (K : ℕ)).trans hN).trans (h₂ i hi).le
  rw [List.map_append, hz₂]
  cases l₂ with
  | nil =>
    rw [List.map_nil, List.append_nil]
    by_cases hne : l₁ = []
    · subst hne
      exact sq_nonneg _
    · have := cyclicSum_append_of_forall_eq (c := 0) [] (by simpa using hne) hz₁
      rw [List.nil_append, List.nil_append] at this
      rw [this]
      simpa [cyclicSum, link] using sq_nonneg (ε / 2)
  | cons b s =>
    have hb : N₁ < (b : ℕ) := ((le_max_left _ _).trans hN).trans_lt (h₂ b (by simp))
    have hO := hN₁ b s (List.pairwise_append.mp hl).2.1 hb
    -- a bound for the way from the first of the remaining terms to a small number
    have key (c : ℝ) (hc : |c| < ε / 8) :
        link (sequence x b) (s.map (sequence x)) c ≤ ε ^ 2 / 8 := by
      have := link_le_openSum_add (δ := ε ^ 2 / 16) (sequence x b) (s.map (sequence x)) c
        fun y hy ↦ by
          have hy' : |y| < ε / 8 := by
            rw [← List.map_cons] at hy
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
            exact hsmall i hi
          rw [abs_lt] at hc hy'
          nlinarith
      linarith
    have hb' : |sequence x b| < ε / 8 := hsmall b (by simp)
    by_cases hne : l₁ = []
    · subst hne
      have := key _ hb'
      simp only [List.map_nil, List.nil_append, List.map_cons, cyclicSum]
      nlinarith
    · rw [cyclicSum_append_comm, cyclicSum_append_of_forall_eq (c := 0) _ (by simpa using hne) hz₁]
      have := key 0 (by simpa using by positivity)
      simp only [List.map_cons, List.cons_append, cyclicSum, link_append, link]
      rw [abs_lt] at hb'
      nlinarith

theorem cyclicBound_ones (N : ℕ) : CyclicBound (cut N fun _ ↦ 1) 2 := by
  have h : CyclicBound (fun i : ℕ+ ↦ if i = 1 then (0 : ℝ) else 1) 2 := by
    intro l hl
    cases l with
    | nil => exact zero_le_two
    | cons a r =>
      have hr : ∀ y ∈ r.map (fun i : ℕ+ ↦ if i = 1 then (0 : ℝ) else 1), y = 1 := by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
        exact if_neg (one_le.trans_lt ((List.pairwise_cons.mp hl).1 i hi)).ne'
      rw [List.map_cons, ← List.singleton_append]
      by_cases hne : r = []
      · subst hne
        simp [cyclicSum, link]
      · rw [cyclicSum_append_of_forall_eq _ (by simpa using hne) hr]
        split_ifs <;> norm_num [cyclicSum, link]
  have hne (i : ℕ+) : i + 1 ≠ 1 := (PNat.lt_add_left 1 i).ne'
  simpa [hne] using h.cut_shift N

/-- The points with first terms one, followed by zeros. -/
@[expose] def ones (N : ℕ) : JamesSpace :=
  ofSeq (cut N fun _ ↦ 1) (tendsto_cut N _) ⟨2, cyclicBound_ones N⟩

@[simp] theorem sequence_ones (N : ℕ) (i : ℕ+) :
    sequence (ones N) i = if (i : ℕ) ≤ N then 1 else 0 := rfl

/-- The unit vectors. -/
@[expose] def unitVector (n : ℕ) : JamesSpace := ones (n + 1) - ones n

theorem sequence_unitVector (n : ℕ) (k : ℕ+) :
    sequence (unitVector n) k = if (k : ℕ) = n + 1 then 1 else 0 := by
  rw [unitVector, sequence_sub, sequence_ones, sequence_ones]
  split_ifs <;> first | omega | simp

/-- [The first terms of a sequence](hyp:z), followed by zeros, as a combination of unit vectors. -/
@[expose] def partialSum (N : ℕ) (z : ℕ+ → ℝ) : JamesSpace :=
  ∑ n ∈ Finset.range N, z n.succPNat • unitVector n

theorem sequence_partialSum (N : ℕ) (z : ℕ+ → ℝ) (i : ℕ+) :
    sequence (partialSum N z) i = cut N z i := by
  rw [partialSum, sequence_sum]
  simp only [sequence_smul, sequence_unitVector, cut]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = m.succPNat := ⟨i.natPred, (PNat.succPNat_natPred i).symm⟩
  by_cases h : m < N
  · rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr h), if_pos (by simp),
      if_pos (by simpa using h), mul_one]
    intro n _ hn
    rw [if_neg (by simpa using hn.symm), mul_zero]
  · rw [if_neg (by simpa using h)]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have : m ≠ n := fun e ↦ h (e ▸ Finset.mem_range.mp hn)
    rw [if_neg (by simpa using this), mul_zero]

theorem partialSum_sequence (N : ℕ) (x : JamesSpace) : partialSum N (sequence x) = trunc N x :=
  ext_sequence fun i ↦ sequence_partialSum N _ i

/-- [The unit vectors form a basis of James's space](goal). -/
theorem jamesCanonicalBasisStatement : JamesCanonicalBasisStatement :=
  ⟨unitVector, sequence_unitVector, fun x ↦ by
    have h := tendsto_trunc x
    simp only [← partialSum_sequence, partialSum] at h
    exact h⟩

/-! ### The basis is shrinking -/

theorem norm_sq_sum_le {m : ℕ} (u : ℕ → JamesSpace)
    (hu : ∀ i j k, i ≠ j → sequence (u i) k ≠ 0 → sequence (u j) k = 0) {B : ℝ}
    (h : ∀ i, ‖u i‖ ^ 2 ≤ B) : ‖∑ i ∈ Finset.range m, u i‖ ≤ Real.sqrt (2 * (m * B)) := by
  rw [james_norm_eq_blocks]
  refine lp.norm_le_of_forall_le (Real.sqrt_nonneg _) fun p ↦ Real.le_sqrt_of_sq_le ?_
  change ‖cyclicBlock p (sequence (∑ i ∈ Finset.range m, u i))‖ ^ 2 ≤ _
  have hTerm (a b : ℕ+) : (sequence (∑ i ∈ Finset.range m, u i) a -
      sequence (∑ i ∈ Finset.range m, u i) b) ^ 2 ≤
      2 * ∑ i ∈ Finset.range m, (sequence (u i) a - sequence (u i) b) ^ 2 := by
    rw [sequence_sum, sequence_sum, ← Finset.sum_sub_distrib]
    let S (c : ℕ+) : Finset ℕ := {i ∈ Finset.range m | sequence (u i) c ≠ 0}
    have hS (c : ℕ+) : (S c).card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
      by_contra hij
      exact (Finset.mem_filter.mp hj).2 (hu i j c hij (Finset.mem_filter.mp hi).2)
    have hsub : S a ∪ S b ⊆ Finset.range m :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hzero : ∀ i ∈ Finset.range m, i ∉ S a ∪ S b →
        sequence (u i) a - sequence (u i) b = 0 := by
      intro i hi hi'
      simp only [S, Finset.mem_union, Finset.mem_filter, hi, true_and, not_or, not_not] at hi'
      rw [hi'.1, hi'.2, sub_zero]
    rw [← Finset.sum_subset hsub hzero]
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    have hcard : ((S a ∪ S b).card : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_union_le _ _).trans (add_le_add (hS a) (hS b))
    refine mul_le_mul hcard ?_ (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) zero_le_two
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ sq_nonneg _
  rw [cyclicBlock_norm_sq]
  calc _ ≤ ∑ j, 2 * ∑ i ∈ Finset.range m, (sequence (u i) (p.indices j) -
        sequence (u i) (p.indices (p.next j))) ^ 2 := Finset.sum_le_sum fun j _ ↦ hTerm _ _
    _ = 2 * ∑ i ∈ Finset.range m, ‖cyclicBlock p (sequence (u i))‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [cyclicBlock_norm_sq]
    _ ≤ 2 * ∑ _i ∈ Finset.range m, B := by
        gcongr with i
        refine le_trans ?_ (h i)
        rw [james_norm_eq_blocks]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (lp.norm_apply_le_norm ENNReal.top_ne_zero (blocks (u i)) p) 2
    _ = 2 * (m * B) := by simp

/-- [Every functional](hyp:f) [is small on the points whose first terms are zero](goal). -/
theorem exists_forall_abs_le (f : StrongDual ℝ JamesSpace) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀, ∀ N ≥ N₀, ∀ x, |f (x - trunc N x)| ≤ ε * ‖x‖ := by
  by_contra! hcon
  -- beyond every index there is a finite block of norm at most two on which `f` exceeds `ε`
  have hBlock (n : ℕ) : ∃ (m : ℕ) (u : JamesSpace), n ≤ m ∧
      (∀ k, sequence u k ≠ 0 → n < (k : ℕ) ∧ (k : ℕ) ≤ m) ∧ ‖u‖ ≤ 2 ∧ ε < f u := by
    obtain ⟨N, hN, x, hx⟩ := hcon n
    have hx0 : 0 < ‖x‖ := by
      refine norm_pos_iff.mpr ?_
      rintro rfl
      simp at hx
    -- the normalised tail, with the right sign
    obtain ⟨σ, hσ, hfσ⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * f (x - trunc N x) = |f (x - trunc N x)| := by
      rcases le_total 0 (f (x - trunc N x)) with h | h
      · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
      · exact ⟨-1, by simp, by rw [abs_of_nonpos h, neg_one_mul]⟩
    let y : JamesSpace := (σ / ‖x‖) • (x - trunc N x)
    have hy : ‖y‖ ≤ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, hσ, abs_of_pos hx0]
      have h1 : ‖x - trunc N x‖ ≤ 2 * ‖x‖ :=
        (norm_sub_le _ _).trans (by linarith [norm_trunc_le N x])
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hx0]
      exact h1
    have hfy : ε < f y := by
      rw [map_smul, smul_eq_mul, div_mul_eq_mul_div, hfσ, lt_div_iff₀ hx0]
      exact hx
    have hlim : Tendsto (fun m ↦ f (trunc m y)) atTop (𝓝 (f y)) :=
      (f.continuous.tendsto y).comp (tendsto_trunc y)
    obtain ⟨m, hm, hnm⟩ := ((hlim.eventually_const_lt hfy).and (eventually_ge_atTop n)).exists
    refine ⟨m, trunc m y, hnm, fun k hk ↦ ?_, (norm_trunc_le m y).trans hy, hm⟩
    rw [sequence_trunc] at hk
    have hkm : (k : ℕ) ≤ m := by
      by_contra h
      exact hk (if_neg h)
    refine ⟨?_, hkm⟩
    by_contra h
    refine hk ?_
    rw [if_pos hkm]
    simp [y, (not_lt.mp h).trans hN]
  choose m u hm hu hu2 hfu using hBlock
  -- the blocks one after the other
  let n : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun _ i ↦ m i) k
  have hn (k : ℕ) : n (k + 1) = m (n k) := rfl
  have hMono : Monotone n := monotone_nat_of_le_succ fun k ↦ hm (n k)
  have hdisj : ∀ i j k, i ≠ j → sequence (u (n i)) k ≠ 0 → sequence (u (n j)) k = 0 := by
    intro i j k hij hi
    by_contra hj
    have h1 := hu _ _ hi
    have h2 := hu _ _ hj
    rw [← hn] at h1 h2
    rcases lt_or_gt_of_ne hij with h | h
    · have := hMono (show i + 1 ≤ j from h)
      omega
    · have := hMono (show j + 1 ≤ i from h)
      omega
  have hSum (K : ℕ) : K * ε ≤ ‖f‖ * Real.sqrt (2 * (K * 4)) := by
    calc K * ε = ∑ _i ∈ Finset.range K, ε := by simp
      _ ≤ ∑ i ∈ Finset.range K, f (u (n i)) := Finset.sum_le_sum fun i _ ↦ (hfu (n i)).le
      _ = f (∑ i ∈ Finset.range K, u (n i)) := (map_sum f _ _).symm
      _ ≤ ‖f‖ * ‖∑ i ∈ Finset.range K, u (n i)‖ := (le_abs_self _).trans (f.le_opNorm _)
      _ ≤ _ := by
        gcongr
        refine norm_sq_sum_le (fun i ↦ u (n i)) hdisj fun i ↦ ?_
        nlinarith [hu2 (n i), norm_nonneg (u (n i))]
  obtain ⟨K, hK⟩ := exists_nat_gt (8 * ‖f‖ ^ 2 / ε ^ 2)
  have hK0 : (0 : ℝ) < K := lt_of_le_of_lt (by positivity) hK
  have h1 := pow_le_pow_left₀ (by positivity) (hSum K) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at hK
  nlinarith

/-- [Every functional](hyp:f) [is the limit of its restrictions to the first coordinates](goal). -/
theorem tendsto_comp_trunc (f : StrongDual ℝ JamesSpace) :
    Tendsto (fun N ↦ f.comp (trunc N)) atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_forall_abs_le f (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x ↦ ?_)
    (half_lt_self hε)
  simpa using hN₀ N hN x

/-! ### The second dual -/

/-- The values of an element of the second dual at the coordinate functionals. -/
@[expose] def values (Φ : StrongDual ℝ (StrongDual ℝ JamesSpace)) (k : ℕ+) : ℝ :=
  Φ (coordinateFunctional k)

theorem apply_comp_trunc (Φ : StrongDual ℝ (StrongDual ℝ JamesSpace))
    (f : StrongDual ℝ JamesSpace) (N : ℕ) :
    Φ (f.comp (trunc N)) = f (partialSum N (values Φ)) := by
  have h : f.comp (trunc N) =
      ∑ n ∈ Finset.range N, f (unitVector n) • coordinateFunctional n.succPNat := by
    ext x
    rw [ContinuousLinearMap.comp_apply, ← partialSum_sequence, partialSum, map_sum,
      sum_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, smul_apply, coordinateFunctional_apply, smul_eq_mul,
      smul_eq_mul, mul_comm]
  rw [h, map_sum, partialSum, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

theorem tendsto_apply_partialSum (Φ : StrongDual ℝ (StrongDual ℝ JamesSpace))
    (f : StrongDual ℝ JamesSpace) :
    Tendsto (fun N ↦ f (partialSum N (values Φ))) atTop (𝓝 (Φ f)) := by
  simpa only [Function.comp_def, apply_comp_trunc] using
    (Φ.continuous.tendsto f).comp (tendsto_comp_trunc f)

/-- [An element of the second dual is determined by its values at the coordinates](goal). -/
theorem secondDual_ext {Φ Ψ : StrongDual ℝ (StrongDual ℝ JamesSpace)}
    (h : ∀ k, values Φ k = values Ψ k) : Φ = Ψ := by
  ext f
  have := tendsto_apply_partialSum Φ f
  rw [funext h] at this
  exact tendsto_nhds_unique this (tendsto_apply_partialSum Ψ f)

theorem norm_partialSum_le (Φ : StrongDual ℝ (StrongDual ℝ JamesSpace)) (N : ℕ) :
    ‖partialSum N (values Φ)‖ ≤ ‖Φ‖ := by
  refine NormedSpace.norm_le_dual_bound ℝ _ (ContinuousLinearMap.opNorm_nonneg Φ) fun f ↦ ?_
  rw [← apply_comp_trunc]
  refine (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_trunc_le N x) (norm_nonneg _))

theorem norm_le_of_norm_partialSum_le (Φ : StrongDual ℝ (StrongDual ℝ JamesSpace)) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ N, ‖partialSum N (values Φ)‖ ≤ M) : ‖Φ‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun f ↦ ?_
  refine le_of_tendsto (tendsto_apply_partialSum Φ f).norm (Eventually.of_forall fun N ↦ ?_)
  rw [mul_comm]
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h N) (norm_nonneg _))

theorem cyclicBound_cut_values (Φ : StrongDual ℝ (StrongDual ℝ JamesSpace)) (N : ℕ) :
    CyclicBound (cut N (values Φ)) (‖Φ‖ ^ 2) := by
  have h : ⇑(sequence (partialSum N (values Φ))) = cut N (values Φ) :=
    funext (sequence_partialSum N _)
  intro l hl
  rw [← h]
  exact (cyclicBound_sequence _ l hl).trans
    (pow_le_pow_left₀ (norm_nonneg _) (norm_partialSum_le Φ N) 2)

theorem norm_ones_le (N : ℕ) : ‖ones N‖ ≤ 2 := by
  exact norm_le_of_cyclicBound _ zero_le_two fun l hl ↦
    (cyclicBound_ones N l hl).trans (by norm_num)

/-- [There is an element of the second dual whose value at every coordinate functional is
one](goal). -/
theorem exists_values_eq_one : ∃ Θ : StrongDual ℝ (StrongDual ℝ JamesSpace), ∀ k, values Θ k = 1 := by
  have hC (f : StrongDual ℝ JamesSpace) : ∃ t, Tendsto (fun N ↦ f (ones N)) atTop (𝓝 t) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε ↦ ?_)
    obtain ⟨N₀, hN₀⟩ := exists_forall_abs_le f (ε := ε / 4) (by positivity)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have h : trunc N₀ (ones N) = ones N₀ := ext_sequence fun i ↦ by
      rw [sequence_trunc, sequence_ones, sequence_ones]
      split_ifs <;> first | omega | rfl
    rw [Real.dist_eq, ← h, ← map_sub]
    have := hN₀ N₀ le_rfl (ones N)
    nlinarith [norm_ones_le N]
  choose t ht using hC
  refine ⟨continuousLinearMapOfTendsto
    (fun N ↦ NormedSpace.inclusionInDoubleDual ℝ JamesSpace (ones N)) (f := t)
    (tendsto_pi_nhds.mpr ht), fun k ↦ ?_⟩
  refine tendsto_nhds_unique (ht (coordinateFunctional k)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (k : ℕ)] with N hN
  rw [coordinateFunctional_apply, sequence_ones, if_pos hN]

/-- The element of the second dual with all values one. -/
def allOnes : StrongDual ℝ (StrongDual ℝ JamesSpace) := exists_values_eq_one.choose

theorem values_allOnes (k : ℕ+) : values allOnes k = 1 := exists_values_eq_one.choose_spec k

theorem CyclicBound.shift {z : ℕ+ → ℝ} {M : ℝ} (h : CyclicBound z M) :
    CyclicBound (fun i ↦ z (i + 1)) M := by
  intro l hl
  simpa [Function.comp_def] using h _ (pairwise_succ hl)

theorem tendsto_add_one : Tendsto (fun i : ℕ+ ↦ i + 1) atTop atTop :=
  tendsto_atTop_mono (fun i ↦ (PNat.lt_add_right i 1).le) tendsto_id

/-- A point of James's space without its first coordinate. -/
@[expose] def shift : JamesSpace →ₗ[ℝ] JamesSpace where
  toFun x := ofSeq (fun i ↦ sequence x (i + 1))
    ((sequence_tendsto_atTop (sequence x)).comp tendsto_add_one)
    ⟨_, (cyclicBound_sequence x).shift⟩
  map_add' _ _ := ext_sequence fun _ ↦ rfl
  map_smul' _ _ := ext_sequence fun _ ↦ rfl

theorem sequence_shift (x : JamesSpace) (i : ℕ+) :
    sequence (shift x) i = sequence x (i + 1) := rfl

/-- The linear map from James's space to its second dual. -/
def toSecondDual : JamesSpace →ₗ[ℝ] StrongDual ℝ (StrongDual ℝ JamesSpace) where
  toFun x := NormedSpace.inclusionInDoubleDual ℝ JamesSpace (shift x) - sequence x 1 • allOnes
  map_add' x y := by
    rw [map_add, map_add, sequence_add, add_smul]
    abel
  map_smul' c x := by
    rw [map_smul, map_smul, sequence_smul, mul_smul]
    exact (smul_sub c (NormedSpace.inclusionInDoubleDual ℝ JamesSpace (shift x))
      (sequence x 1 • allOnes)).symm

theorem values_toSecondDual (x : JamesSpace) (k : ℕ+) :
    values (toSecondDual x) k = sequence x (k + 1) - sequence x 1 := by
  change coordinateFunctional k (shift x) - sequence x 1 * values allOnes k = _
  rw [values_allOnes, mul_one]
  rfl

/-- [The map to the second dual preserves the norm](goal). -/
theorem norm_toSecondDual (x : JamesSpace) : ‖toSecondDual x‖ = ‖x‖ := by
  have hv : values (toSecondDual x) = fun k ↦ sequence x (k + 1) - sequence x 1 :=
    funext (values_toSecondDual x)
  refine le_antisymm (norm_le_of_norm_partialSum_le _ (norm_nonneg _) fun N ↦ ?_)
    (norm_le_of_cyclicBound _ (ContinuousLinearMap.opNorm_nonneg _)
      (cyclicBound_of_cut_shift fun N ↦ ?_))
  · refine norm_le_of_cyclicBound _ (norm_nonneg _) ?_
    have h : ⇑(sequence (partialSum N (values (toSecondDual x)))) =
        cut N fun k ↦ sequence x (k + 1) - sequence x 1 := by
      rw [← hv]
      exact funext (sequence_partialSum N _)
    rw [h]
    exact (cyclicBound_sequence x).cut_shift N
  · rw [← hv]
    exact cyclicBound_cut_values _ N

/-- [Every element of the second dual comes from a point of James's space](goal). -/
theorem toSecondDual_surjective : Function.Surjective toSecondDual := by
  intro Φ
  have hB : CyclicBound (values Φ) (‖Φ‖ ^ 2) := by
    intro l hl
    obtain ⟨N, hN⟩ := exists_forall_le l
    rw [← map_cut_of_forall_le hN]
    exact cyclicBound_cut_values Φ N l hl
  obtain ⟨L, hL⟩ := hB.exists_tendsto
  let v : ℕ+ → ℝ := fun i ↦ PNat.recOn i (-L) fun k _ ↦ values Φ k - L
  have hv1 : v 1 = -L := PNat.recOn_one _ _
  have hv (k : ℕ+) : v (k + 1) = values Φ k - L := PNat.recOn_succ _ _ _
  have hv0 : Tendsto v atTop (𝓝 0) := by
    have h : Tendsto (fun k ↦ v (k + 1)) atTop (𝓝 0) := by
      simpa only [hv, sub_self] using hL.sub_const L
    intro U hU
    obtain ⟨K, hK⟩ := eventually_atTop.mp (h hU)
    refine mem_map.mpr (mem_of_superset (Ici_mem_atTop (K + 1)) fun i hi ↦ ?_)
    obtain ⟨j, rfl⟩ := PNat.exists_eq_succ_of_ne_one
      ((PNat.lt_add_left 1 K).trans_le hi).ne'
    exact hK j (by simpa using hi)
  have hvB : CyclicBound v (‖Φ‖ ^ 2) := cyclicBound_of_cut_shift fun N ↦ by
    have : (fun i ↦ v (i + 1) - v 1) = values Φ := funext fun i ↦ by rw [hv, hv1]; ring
    rw [this]
    exact cyclicBound_cut_values Φ N
  refine ⟨ofSeq v hv0 ⟨_, hvB⟩, secondDual_ext fun k ↦ ?_⟩
  rw [values_toSecondDual, sequence_ofSeq, sequence_ofSeq, hv, hv1]
  ring

/-- [James's space is isometric to its second dual](goal). -/
theorem jamesBidualIsometryStatement : JamesBidualIsometryStatement :=
  ⟨LinearIsometryEquiv.ofSurjective ⟨toSecondDual, norm_toSecondDual⟩ toSecondDual_surjective⟩

/-- [The canonical image of James's space in its second dual is a maximal proper
subspace](goal). -/
theorem jamesCanonicalMaximalStatement : JamesCanonicalMaximalStatement := by
  have hInj : Function.Injective toSecondDual := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [← norm_eq_zero, ← norm_toSecondDual x, hx]
    exact ContinuousLinearMap.opNorm_zero
  let e : JamesSpace ≃ₗ[ℝ] StrongDual ℝ (StrongDual ℝ JamesSpace) :=
    LinearEquiv.ofBijective toSecondDual
      ⟨hInj, toSecondDual_surjective⟩
  let ℓ : StrongDual ℝ (StrongDual ℝ JamesSpace) →ₗ[ℝ] ℝ :=
    (coordinateFunctional 1).toLinearMap ∘ₗ e.symm.toLinearMap
  have hℓ (x : JamesSpace) : ℓ (toSecondDual x) = sequence x 1 := by
    change coordinateFunctional 1 (e.symm (e x)) = _
    rw [e.symm_apply_apply]
    rfl
  have hs : Function.Surjective ℓ := fun t ↦
    ⟨toSecondDual (t • unitVector 0), by
      rw [hℓ, sequence_smul, sequence_unitVector]
      simp⟩
  have hEq : LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ JamesSpace).toLinearMap =
      LinearMap.ker ℓ := by
    ext Φ
    obtain ⟨x, rfl⟩ := toSecondDual_surjective Φ
    rw [LinearMap.mem_ker, hℓ, LinearMap.mem_range]
    constructor
    · rintro ⟨y, hy⟩
      have h (k : ℕ+) : sequence y k = sequence x (k + 1) - sequence x 1 := by
        rw [← values_toSecondDual, ← hy]
        rfl
      have h1 : Tendsto (sequence y) atTop (𝓝 (0 - sequence x 1)) := by
        rw [funext h]
        exact ((sequence_tendsto_atTop (sequence x)).comp tendsto_add_one).sub_const _
      have := tendsto_nhds_unique h1 (sequence_tendsto_atTop (sequence y))
      linarith
    · intro hx
      refine ⟨shift x, ?_⟩
      change _ = NormedSpace.inclusionInDoubleDual ℝ JamesSpace (shift x) - sequence x 1 • allOnes
      rw [hx, zero_smul, sub_zero]
      rfl
  change IsCoatom _
  rw [hEq]
  refine ⟨fun h ↦ ?_, fun S hS ↦ ?_⟩
  · obtain ⟨Φ, hΦ⟩ := hs 1
    have : Φ ∈ LinearMap.ker ℓ := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hΦ] at this
    exact one_ne_zero this
  · obtain ⟨Φ, hΦS, hΦ⟩ := SetLike.exists_of_lt hS
    have hΦ0 : ℓ Φ ≠ 0 := hΦ
    refine eq_top_iff.mpr fun Ψ _ ↦ ?_
    have hK : Ψ - (ℓ Ψ / ℓ Φ) • Φ ∈ LinearMap.ker ℓ := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hΦ0, sub_self]
    have := S.add_mem (hS.le hK) (S.smul_mem (ℓ Ψ / ℓ Φ) hΦS)
    rwa [sub_add_cancel] at this

#print axioms jamesCanonicalBasisStatement
#print axioms jamesBidualIsometryStatement
#print axioms jamesCanonicalMaximalStatement

end

end Papers.ComplexityPolishSubgroups20261115.James
