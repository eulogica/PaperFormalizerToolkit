module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.JamesSourceAPI

/-!
# Cyclic sums of squares and the norm of James's space

The sum of the squared differences of consecutive terms of a finite list of real numbers, the last
one being followed by the first, does not change when the list is rotated, when a constant is added
to all terms, or when a term is repeated. The norm of James's space is the supremum of the roots of
these sums over the values of a sequence at finitely many increasing indices.
-/

public section

namespace Papers.ComplexityPolishSubgroups20261115.James

open Set Filter
open scoped Topology ENNReal

noncomputable section

/-! ### Sums over lists of real numbers -/

/-- The sum of the squared steps on the way from `a` through the list to `e`. -/
@[expose] def link : ℝ → List ℝ → ℝ → ℝ
  | a, [], e => (a - e) ^ 2
  | a, b :: r, e => (a - b) ^ 2 + link b r e

/-- The sum of the squared steps on the way from `a` to the end of the list. -/
@[expose] def openSum : ℝ → List ℝ → ℝ
  | _, [] => 0
  | a, b :: r => (a - b) ^ 2 + openSum b r

/-- The sum of the squared steps on the closed way through the list. -/
@[expose] def cyclicSum : List ℝ → ℝ
  | [] => 0
  | a :: r => link a r a

theorem link_append (a : ℝ) (r : List ℝ) (b : ℝ) (s : List ℝ) (e : ℝ) :
    link a (r ++ b :: s) e = link a r b + link b s e := by
  induction r generalizing a with
  | nil => rfl
  | cons c r ih => simp only [List.cons_append, link, ih, add_assoc]

theorem cyclicSum_append_comm (r s : List ℝ) : cyclicSum (r ++ s) = cyclicSum (s ++ r) := by
  cases r with
  | nil => simp
  | cons a r =>
    cases s with
    | nil => simp
    | cons b s => simp only [List.cons_append, cyclicSum, link_append, add_comm]

theorem link_sub (c a : ℝ) (r : List ℝ) (e : ℝ) :
    link (a - c) (r.map (· - c)) (e - c) = link a r e := by
  induction r generalizing a with
  | nil => simp [link]
  | cons b r ih => simp [link, ih]

theorem cyclicSum_sub (c : ℝ) (r : List ℝ) : cyclicSum (r.map (· - c)) = cyclicSum r := by
  cases r with
  | nil => rfl
  | cons a r => exact link_sub c a r a

theorem link_of_forall_eq {c : ℝ} {s : List ℝ} (hs : ∀ y ∈ s, y = c) (e : ℝ) :
    link c s e = (c - e) ^ 2 := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    obtain rfl : b = c := hs b (by simp)
    rw [link, ih fun y hy ↦ hs y (by simp [hy]), sub_self]
    ring

/-- A constant end of the list counts only once. -/
theorem cyclicSum_append_of_forall_eq {c : ℝ} (r : List ℝ) {s : List ℝ} (hne : s ≠ [])
    (hs : ∀ y ∈ s, y = c) : cyclicSum (r ++ s) = cyclicSum (r ++ [c]) := by
  obtain ⟨b, s, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain rfl : b = c := hs b (by simp)
  have hs' : ∀ y ∈ s, y = b := fun y hy ↦ hs y (by simp [hy])
  cases r with
  | nil => simp [cyclicSum, link, link_of_forall_eq hs']
  | cons a r => simp only [List.cons_append, cyclicSum, link_append, link_of_forall_eq hs', link]

theorem continuous_link (a : ℝ) (r : List ℝ) : Continuous fun e ↦ link a r e := by
  induction r generalizing a with
  | nil => exact (continuous_const.sub continuous_id).pow 2
  | cons b r ih => exact continuous_const.add (ih b)

theorem continuous_cyclicSum_append_singleton (r : List ℝ) :
    Continuous fun c ↦ cyclicSum (r ++ [c]) := by
  cases r with
  | nil => simpa [cyclicSum, link] using continuous_const
  | cons a r =>
    simp only [List.cons_append, cyclicSum, link_append, link]
    exact (continuous_link a r).add ((continuous_id.sub continuous_const).pow 2)

theorem openSum_nonneg (a : ℝ) (r : List ℝ) : 0 ≤ openSum a r := by
  induction r generalizing a with
  | nil => exact le_rfl
  | cons b r ih => exact add_nonneg (sq_nonneg _) (ih b)

theorem openSum_le_link (a : ℝ) (r : List ℝ) (e : ℝ) : openSum a r ≤ link a r e := by
  induction r generalizing a with
  | nil => exact sq_nonneg _
  | cons b r ih => exact add_le_add_right (ih b) _

theorem link_le_openSum_add {δ : ℝ} (a : ℝ) (r : List ℝ) (e : ℝ)
    (h : ∀ y ∈ a :: r, (y - e) ^ 2 ≤ δ) : link a r e ≤ openSum a r + δ := by
  induction r generalizing a with
  | nil => simpa [link, openSum] using h a (by simp)
  | cons b r ih =>
    rw [link, openSum, add_assoc]
    exact add_le_add_right (ih b fun y hy ↦ h y (List.mem_cons_of_mem _ hy)) _

theorem openSum_add_le (a : ℝ) (r : List ℝ) (b : ℝ) (s : List ℝ) :
    openSum a r + openSum b s ≤ openSum a (r ++ b :: s) := by
  induction r generalizing a with
  | nil => simpa [openSum] using sq_nonneg (a - b)
  | cons c r ih =>
    simp only [List.cons_append, openSum, add_assoc]
    exact add_le_add_right (ih c) _

theorem link_ofFn {n : ℕ} (v : Fin (n + 1) → ℝ) (e : ℝ) :
    link (v 0) (List.ofFn fun i : Fin n ↦ v i.succ) e =
      ∑ i : Fin n, (v i.castSucc - v i.succ) ^ 2 + (v (Fin.last n) - e) ^ 2 := by
  induction n with
  | zero => simp [link]
  | succ n ih =>
    rw [List.ofFn_succ, link, ih fun i ↦ v i.succ, ← add_assoc]
    congr 1
    exact (Fin.sum_univ_succ fun i : Fin (n + 1) ↦ (v i.castSucc - v i.succ) ^ 2).symm

/-! ### Values of a sequence at increasing indices -/

/-- [Finitely many increasing indices](hyp:l) [split at a given bound](goal). -/
theorem exists_split (N : ℕ) (l : List ℕ+) (hl : l.Pairwise (· < ·)) :
    ∃ l₁ l₂ : List ℕ+, l = l₁ ++ l₂ ∧ (∀ i ∈ l₁, (i : ℕ) ≤ N) ∧ ∀ i ∈ l₂, N < (i : ℕ) := by
  induction l with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    by_cases ha : (a : ℕ) ≤ N
    · obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := ih hl.2
      refine ⟨a :: l₁, l₂, rfl, ?_, h₂⟩
      rintro i (_ | ⟨_, hi⟩)
      exacts [ha, h₁ i hi]
    · refine ⟨[], a :: l, rfl, by simp, ?_⟩
      rintro i (_ | ⟨_, hi⟩)
      · exact not_le.mp ha
      · exact (not_le.mp ha).trans (PNat.coe_lt_coe _ _ |>.mpr (hl.1 i hi))

theorem exists_forall_le (l : List ℕ+) : ∃ N : ℕ, ∀ i ∈ l, (i : ℕ) ≤ N := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max a N, ?_⟩
    rintro i (_ | ⟨_, hi⟩)
    exacts [le_max_left _ _, (hN i hi).trans (le_max_right _ _)]

/-- The sums over the values of a sequence at finitely many increasing indices are bounded. -/
@[expose] def CyclicBound (z : ℕ+ → ℝ) (M : ℝ) : Prop :=
  ∀ l : List ℕ+, l.Pairwise (· < ·) → cyclicSum (l.map z) ≤ M

theorem CyclicBound.nonneg {z : ℕ+ → ℝ} {M : ℝ} (h : CyclicBound z M) : 0 ≤ M :=
  h [] List.Pairwise.nil

/-- The first terms of a sequence, followed by zeros. -/
@[expose] def cut (N : ℕ) (z : ℕ+ → ℝ) (i : ℕ+) : ℝ := if (i : ℕ) ≤ N then z i else 0

theorem map_cut_append {N : ℕ} {l₁ l₂ : List ℕ+} (h₁ : ∀ i ∈ l₁, (i : ℕ) ≤ N)
    (h₂ : ∀ i ∈ l₂, N < (i : ℕ)) (z : ℕ+ → ℝ) (hne : l₂ ≠ []) :
    cyclicSum ((l₁ ++ l₂).map (cut N z)) = cyclicSum (l₁.map z ++ [0]) := by
  rw [List.map_append, cyclicSum_append_of_forall_eq (c := 0) _ (by simpa using hne)]
  · congr 2
    exact List.map_congr_left fun i hi ↦ by simp [cut, h₁ i hi]
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    simp [cut, not_le.mpr (h₂ i hi)]

theorem map_cut_of_forall_le {N : ℕ} {l : List ℕ+} (h : ∀ i ∈ l, (i : ℕ) ≤ N) (z : ℕ+ → ℝ) :
    l.map (cut N z) = l.map z :=
  List.map_congr_left fun i hi ↦ by simp [cut, h i hi]

/-- Cutting off a null sequence does not increase the bound. -/
theorem CyclicBound.cutOff {z : ℕ+ → ℝ} {M : ℝ} (h : CyclicBound z M) (hz : Tendsto z atTop (𝓝 0))
    (N : ℕ) : CyclicBound (cut N z) M := by
  intro l hl
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := exists_split N l hl
  have hl₁ := (List.pairwise_append.mp hl).1
  by_cases hne : l₂ = []
  · subst hne
    rw [List.append_nil, map_cut_of_forall_le h₁]
    exact h _ hl₁
  · rw [map_cut_append h₁ h₂ z hne]
    refine le_of_tendsto (((continuous_cyclicSum_append_singleton (l₁.map z)).tendsto 0).comp hz) ?_
    obtain ⟨K, hK⟩ := exists_forall_le l₁
    filter_upwards [eventually_gt_atTop K.succPNat] with q hq
    have hs : (l₁ ++ [q]).Pairwise (· < ·) := by
      refine List.pairwise_append.mpr ⟨hl₁, List.pairwise_singleton _ _, fun i hi j hj ↦ ?_⟩
      obtain rfl := List.mem_singleton.mp hj
      refine lt_trans ?_ hq
      exact PNat.coe_lt_coe _ _ |>.mp (Nat.lt_succ_of_le (hK i hi))
    simpa using h _ hs

theorem pairwise_succ {l : List ℕ+} (hl : l.Pairwise (· < ·)) :
    (l.map (· + 1)).Pairwise (· < ·) :=
  List.pairwise_map.mpr (hl.imp fun h ↦ by simpa using h)

/-- The differences to the first term, cut off, have the same bound. -/
theorem CyclicBound.cut_shift {v : ℕ+ → ℝ} {M : ℝ} (h : CyclicBound v M) (N : ℕ) :
    CyclicBound (cut N fun i ↦ v (i + 1) - v 1) M := by
  intro l hl
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := exists_split N l hl
  have hl₁ := (List.pairwise_append.mp hl).1
  have hMap : l₁.map (fun i ↦ v (i + 1) - v 1) = ((l₁.map (· + 1)).map v).map (· - v 1) := by
    simp [Function.comp_def]
  by_cases hne : l₂ = []
  · subst hne
    rw [List.append_nil, map_cut_of_forall_le h₁, hMap, cyclicSum_sub]
    exact h _ (pairwise_succ hl₁)
  · rw [map_cut_append h₁ h₂ _ hne, cyclicSum_append_comm, hMap]
    have : [0] ++ ((l₁.map (· + 1)).map v).map (· - v 1) =
        ((1 :: l₁.map (· + 1)).map v).map (· - v 1) := by simp
    rw [this, cyclicSum_sub]
    refine h _ (List.pairwise_cons.mpr ⟨fun i hi ↦ ?_, pairwise_succ hl₁⟩)
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi
    exact PNat.lt_add_left 1 j

theorem exists_map_succ (r : List ℕ+) (hr : ∀ i ∈ r, 1 < i) : ∃ s : List ℕ+, r = s.map (· + 1) := by
  induction r with
  | nil => exact ⟨[], rfl⟩
  | cons a r ih =>
    obtain ⟨s, rfl⟩ := ih fun i hi ↦ hr i (List.mem_cons_of_mem _ hi)
    obtain ⟨b, rfl⟩ := PNat.exists_eq_succ_of_ne_one (hr a (by simp)).ne'
    exact ⟨b :: s, rfl⟩

/-- A bound for the differences to the first term is a bound for the sequence. -/
theorem cyclicBound_of_cut_shift {v : ℕ+ → ℝ} {M : ℝ}
    (h : ∀ N, CyclicBound (cut N fun i ↦ v (i + 1) - v 1) M) : CyclicBound v M := by
  intro l hl
  have hMap (s : List ℕ+) :
      ((s.map (· + 1)).map v).map (· - v 1) = s.map fun i ↦ v (i + 1) - v 1 := by
    simp [Function.comp_def]
  have hs' {s : List ℕ+} (hs : (s.map (· + 1)).Pairwise (· < ·)) : s.Pairwise (· < ·) :=
    (List.pairwise_map.mp hs).imp fun h ↦ by simpa using h
  cases l with
  | nil => exact (h 0).nonneg
  | cons a r =>
    rw [List.pairwise_cons] at hl
    by_cases ha : a = 1
    · subst ha
      obtain ⟨s, rfl⟩ := exists_map_succ r hl.1
      obtain ⟨N, hN⟩ := exists_forall_le s
      have hsN : (s ++ [N.succPNat]).Pairwise (· < ·) := by
        refine List.pairwise_append.mpr
          ⟨hs' hl.2, List.pairwise_singleton _ _, fun i hi j hj ↦ ?_⟩
        obtain rfl := List.mem_singleton.mp hj
        exact PNat.coe_lt_coe _ _ |>.mp (Nat.lt_succ_of_le (hN i hi))
      have := h N _ hsN
      rw [map_cut_append hN (by simp) _ (by simp), cyclicSum_append_comm, ← hMap] at this
      rw [← cyclicSum_sub (v 1)]
      simpa using this
    · obtain ⟨s, hs⟩ := exists_map_succ (a :: r) (by
        have ha1 : 1 < a := lt_of_le_of_ne (one_le) (Ne.symm ha)
        rintro i (_ | ⟨_, hi⟩)
        exacts [ha1, ha1.trans (hl.1 i hi)])
      rw [hs]
      obtain ⟨N, hN⟩ := exists_forall_le s
      have := h N s (hs' (by rw [← hs]; exact List.pairwise_cons.mpr hl))
      rwa [map_cut_of_forall_le hN, ← hMap, cyclicSum_sub] at this

/-- The sums over the values of a sequence far out are small. -/
theorem CyclicBound.exists_openSum_le {z : ℕ+ → ℝ} {M : ℝ} (h : CyclicBound z M) {ε : ℝ}
    (hε : 0 < ε) : ∃ N : ℕ, ∀ (b : ℕ+) (s : List ℕ+), (b :: s).Pairwise (· < ·) → N < (b : ℕ) →
      openSum (z b) (s.map z) ≤ ε := by
  let A : Set ℝ := {t | ∃ (a : ℕ+) (r : List ℕ+),
    (a :: r).Pairwise (· < ·) ∧ openSum (z a) (r.map z) = t}
  have hB : BddAbove A := by
    refine ⟨M, ?_⟩
    rintro _ ⟨a, r, har, rfl⟩
    exact (openSum_le_link _ _ _).trans (h (a :: r) har)
  have hne : A.Nonempty := ⟨0, 1, [], List.pairwise_singleton _ _, rfl⟩
  obtain ⟨_, ⟨a, r, har, rfl⟩, ht⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup A) hε)
  obtain ⟨N, hN⟩ := exists_forall_le (a :: r)
  refine ⟨N, fun b s hbs hb ↦ ?_⟩
  have hs : (a :: (r ++ b :: s)).Pairwise (· < ·) := by
    rw [← List.cons_append]
    refine List.pairwise_append.mpr ⟨har, hbs, fun i hi j hj ↦ ?_⟩
    have hij : (i : ℕ) < (b : ℕ) := (hN i hi).trans_lt hb
    have hib : i < b := PNat.coe_lt_coe _ _ |>.mp hij
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hib
    · exact hib.trans ((List.pairwise_cons.mp hbs).1 j hj)
  have h1 : openSum (z a) ((r ++ b :: s).map z) ≤ sSup A := le_csSup hB ⟨a, _, hs, rfl⟩
  have h2 := openSum_add_le (z a) (r.map z) (z b) (s.map z)
  rw [List.map_append, List.map_cons] at h1
  linarith

/-- A sequence with bounded sums converges. -/
theorem CyclicBound.exists_tendsto {z : ℕ+ → ℝ} {M : ℝ} (h : CyclicBound z M) :
    ∃ L, Tendsto z atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := h.exists_openSum_le (ε := (ε / 2) ^ 2) (by positivity)
  refine ⟨N.succPNat, fun n hn ↦ ?_⟩
  rcases hn.lt_or_eq with hlt | rfl
  · have := hN N.succPNat [n]
      (List.pairwise_pair.mpr hlt) N.lt_succ_self
    simp only [List.map_cons, List.map_nil, openSum, add_zero] at this
    have h2 := abs_le_of_sq_le_sq this (by positivity)
    rw [dist_comm, Real.dist_eq]
    linarith
  · simpa using hε

end

end Papers.ComplexityPolishSubgroups20261115.James
