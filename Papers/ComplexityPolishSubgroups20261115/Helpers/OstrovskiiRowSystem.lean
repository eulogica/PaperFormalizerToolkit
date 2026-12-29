module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OstrovskiiArrivalOrdinals
public import Papers.ComplexityPolishSubgroups20261115.Helpers.WeakStarDerivativeSubmodule
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Row systems and subspaces of prescribed order

A row system in a Banach space consists of vectors `vec u k`, arranged in rows, with coordinate
functionals, bounded partial sums along each row and uniformly bounded coordinate projections onto
finite sets that meet each row in an initial segment. For a row system indexed by the finite
sequences of natural numbers, and a countable ordinal `a`, this file constructs a subspace of the
dual whose weak-star derived set of order `a` is proper, while the one of order `a + 1` is the
whole dual. This is the combinatorial part of Ostrovskii's theorem.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology WeakStarDerivative

/-- Vectors in rows with bounded partial row sums, coordinate functionals and coordinate
projections. -/
structure RowSystem (J Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  vec : J → ℕ → Z
  coord : J → ℕ → StrongDual ℝ Z
  coord_self : ∀ u k, coord u k (vec u k) = 1
  coord_of_ne : ∀ u k v m, (u, k) ≠ (v, m) → coord u k (vec v m) = 0
  rowBound : ℝ
  norm_rowSum_le : ∀ u N, ‖∑ m ∈ Finset.range N, vec u m‖ ≤ rowBound
  coordBound : J → ℝ
  norm_coord_le : ∀ u k, ‖coord u k‖ ≤ coordBound u
  block : ℕ → Finset (J × ℕ)
  rowLength : J → ℕ → ℕ
  mem_block : ∀ N u k, (u, k) ∈ block N ↔ k < rowLength u N
  projBound : ℝ
  norm_proj_le : ∀ N z, ‖∑ p ∈ block N, coord p.1 p.2 z • vec p.1 p.2‖ ≤ projBound * ‖z‖
  tendsto_proj : ∀ z, Tendsto (fun N ↦ ∑ p ∈ block N, coord p.1 p.2 z • vec p.1 p.2) atTop (𝓝 z)

namespace RowSystem

variable {J Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem rowBound_nonneg [Nonempty J] (R : RowSystem J Z) : 0 ≤ R.rowBound :=
  (norm_nonneg _).trans (R.norm_rowSum_le (Classical.arbitrary J) 0)

theorem norm_vec_zero_le (R : RowSystem J Z) (u : J) : ‖R.vec u 0‖ ≤ R.rowBound := by
  simpa only [Finset.sum_range_one] using R.norm_rowSum_le u 1

/-- The coordinates along a row of a fixed vector tend to zero. -/
theorem tendsto_coord (R : RowSystem J Z) (u : J) (z : Z) :
    Tendsto (fun k ↦ R.coord u k z) atTop (𝓝 0) := by
  have hB : 0 ≤ R.coordBound u := (norm_nonneg _).trans (R.norm_coord_le u 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (R.tendsto_proj z)) (ε / (R.coordBound u + 1))
    (by positivity)
  have hz := hN N le_rfl
  refine ⟨R.rowLength u N, fun k hk ↦ ?_⟩
  set w := ∑ p ∈ R.block N, R.coord p.1 p.2 z • R.vec p.1 p.2 with hw
  have h0 : R.coord u k w = 0 := by
    rw [hw, map_sum]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hne : (u, k) ≠ (p.1, p.2) := by
      intro h
      have hp' : (u, k) ∈ R.block N := h ▸ hp
      exact absurd ((R.mem_block N u k).mp hp') (not_lt.mpr hk)
    rw [map_smul, R.coord_of_ne u k p.1 p.2 hne, smul_zero]
  have h1 : R.coord u k z = R.coord u k (z - w) := by rw [map_sub, h0, sub_zero]
  rw [dist_zero_right, h1]
  calc ‖R.coord u k (z - w)‖ ≤ R.coordBound u * ‖z - w‖ :=
        (R.coord u k).le_of_opNorm_le (R.norm_coord_le u k) _
    _ ≤ R.coordBound u * (ε / (R.coordBound u + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ hB
        rw [← dist_eq_norm, dist_comm]
        exact hz.le
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

end RowSystem

namespace OstrovskiiTree

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (R : RowSystem (List ℕ) Z)

/-- The coordinate functionals in the weak-star dual. -/
noncomputable def coordW (u : List ℕ) (k : ℕ) : WeakDual ℝ Z := StrongDual.toWeakDual (R.coord u k)

theorem coordW_vec (u : List ℕ) (k : ℕ) (v : List ℕ) (m : ℕ) :
    coordW R u k (R.vec v m) = if u = v ∧ k = m then 1 else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    exact R.coord_self u k
  · exact R.coord_of_ne u k v m fun h' ↦ h (Prod.mk.injEq .. ▸ h')

/-- The functional attached to the edge from `u` to its `n`-th child. -/
noncomputable def edge (u : List ℕ) (n : ℕ) : WeakDual ℝ Z :=
  coordW R u 0 + coordW R u (n + 1) - (2 : ℝ) ^ n • coordW R (n :: u) 0

/-- The subspace spanned by the edges at non-terminal nodes and by all the coordinates of the
terminal rows. -/
noncomputable def treeSpan (a : CountableOrdinal) : Submodule ℝ (WeakDual ℝ Z) :=
  Submodule.span ℝ ({h | ∃ u b n, nodeType a u = some b ∧ h = edge R u n} ∪
    {h | ∃ u k, nodeType a u = none ∧ h = coordW R u k})

/-- The contribution of the edge entering a node. -/
noncomputable def link (h : WeakDual ℝ Z) : List ℕ → ℝ
  | [] => 0
  | n :: v => (2 : ℝ) ^ n * h (R.vec v (n + 1))

theorem continuous_link (u : List ℕ) : Continuous fun h : WeakDual ℝ Z ↦ link R h u := by
  cases u with
  | nil => exact continuous_const
  | cons n v => exact continuous_const.mul (WeakDual.eval_continuous _)

/-- The linear relation satisfied at a node by the functionals in the early derived sets. -/
def Relation (u : List ℕ) (h : WeakDual ℝ Z) : Prop :=
  Tendsto (fun N ↦ ∑ m ∈ Finset.range N, h (R.vec u (m + 1))) atTop
    (𝓝 (h (R.vec u 0) + link R h u))

theorem Relation.add {u : List ℕ} {h g : WeakDual ℝ Z} (hh : Relation R u h)
    (hg : Relation R u g) : Relation R u (h + g) := by
  have h1 := Tendsto.add hh hg
  have h2 : link R (h + g) u = link R h u + link R g u := by
    cases u with
    | nil => exact (add_zero 0).symm
    | cons n v => exact mul_add _ _ _
  unfold Relation
  rw [h2]
  convert h1 using 2
  · exact (Finset.sum_add_distrib (f := fun m ↦ h (R.vec u (m + 1)))
      (g := fun m ↦ g (R.vec u (m + 1))))
  · change h (R.vec u 0) + g (R.vec u 0) + _ = _
    ring

theorem Relation.smul {u : List ℕ} {h : WeakDual ℝ Z} (c : ℝ) (hh : Relation R u h) :
    Relation R u (c • h) := by
  have h1 := Tendsto.const_mul c hh
  have h2 : link R (c • h) u = c * link R h u := by
    cases u with
    | nil => exact (mul_zero c).symm
    | cons n v =>
      change (2 : ℝ) ^ n * (c * h (R.vec v (n + 1))) = c * ((2 : ℝ) ^ n * h (R.vec v (n + 1)))
      ring
  unfold Relation
  rw [h2]
  convert h1 using 2
  · exact (Finset.mul_sum _ _ _).symm
  · change c * h (R.vec u 0) + _ = _
    ring

theorem relation_zero (u : List ℕ) : Relation R u 0 := by
  have h := Relation.smul R (u := u) (h := coordW R u 0 - coordW R u 0) 0 ?_
  · rwa [zero_smul] at h
  · rw [sub_self]
    unfold Relation
    have h2 : link R 0 u = 0 := by
      cases u with
      | nil => rfl
      | cons n v => exact mul_zero _
    rw [h2]
    have h3 : (fun N ↦ ∑ m ∈ Finset.range N, (0 : WeakDual ℝ Z) (R.vec u (m + 1))) =
        fun _ ↦ (0 : ℝ) := funext fun N ↦ Finset.sum_eq_zero fun m _ ↦ rfl
    rw [h3]
    change Tendsto _ _ (𝓝 ((0 : ℝ) + 0))
    rw [add_zero]
    exact tendsto_const_nhds

theorem edge_vec (v : List ℕ) (n : ℕ) (u : List ℕ) (k : ℕ) :
    edge R v n (R.vec u k) = (if v = u ∧ 0 = k then 1 else 0) +
      (if v = u ∧ n + 1 = k then 1 else 0) -
        (2 : ℝ) ^ n * (if n :: v = u ∧ 0 = k then 1 else 0) := by
  rw [← coordW_vec R v 0, ← coordW_vec R v (n + 1), ← coordW_vec R (n :: v) 0]
  rfl

theorem relation_edge (v : List ℕ) (n : ℕ) (u : List ℕ) : Relation R u (edge R v n) := by
  have hne : n :: v ≠ v := fun h ↦ by simpa using congrArg List.length h
  unfold Relation
  by_cases hu : u = v
  · subst hu
    have hlink : link R (edge R u n) u = 0 := by
      cases u with
      | nil => rfl
      | cons k w =>
        have h1 : k :: w ≠ w := fun h ↦ by simpa using congrArg List.length h
        have h2 : n :: k :: w ≠ w := fun h ↦ by
          have h3 := congrArg List.length h
          simp only [List.length_cons] at h3
          omega
        change (2 : ℝ) ^ k * edge R (k :: w) n (R.vec w (k + 1)) = 0
        rw [edge_vec]
        simp [h1, h2]
    have h0 : edge R u n (R.vec u 0) = 1 := by
      rw [edge_vec]
      simp [hne]
    rw [hlink, h0, add_zero]
    refine tendsto_atTop_of_eventually_const (i₀ := n + 1) fun N hN ↦ ?_
    have hterm (m : ℕ) : edge R u n (R.vec u (m + 1)) = if n = m then 1 else 0 := by
      rw [edge_vec]
      simp [hne]
    rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_ite_eq, if_pos]
    exact Finset.mem_range.mpr (by omega)
  · have hterm (m : ℕ) : edge R v n (R.vec u (m + 1)) = 0 := by
      rw [edge_vec]
      simp [Ne.symm hu]
    have hsum : (fun N ↦ ∑ m ∈ Finset.range N, edge R v n (R.vec u (m + 1))) =
        fun _ ↦ (0 : ℝ) := funext fun N ↦ Finset.sum_eq_zero fun m _ ↦ hterm m
    have hval : edge R v n (R.vec u 0) + link R (edge R v n) u = 0 := by
      by_cases hu' : u = n :: v
      · subst hu'
        change edge R v n (R.vec (n :: v) 0) + (2 : ℝ) ^ n * edge R v n (R.vec v (n + 1)) = 0
        rw [edge_vec, edge_vec]
        simp [hne, hne.symm]
      · have h0 : edge R v n (R.vec u 0) = 0 := by
          rw [edge_vec]
          simp [Ne.symm hu, Ne.symm hu']
        have h1 : link R (edge R v n) u = 0 := by
          cases u with
          | nil => rfl
          | cons k w =>
            change (2 : ℝ) ^ k * edge R v n (R.vec w (k + 1)) = 0
            rw [edge_vec]
            have h2 : ¬ (v = w ∧ n = k) := fun h ↦ hu' (by rw [h.1, h.2])
            simp [h2]
        rw [h0, h1, add_zero]
    rw [hsum, hval]
    exact tendsto_const_nhds

theorem relation_coordW {a : CountableOrdinal} {v : List ℕ} (hv : nodeType a v = none) (k : ℕ)
    {u : List ℕ} {b : CountableOrdinal} (hu : nodeType a u = some b) :
    Relation R u (coordW R v k) := by
  have hne : v ≠ u := by
    rintro rfl
    rw [hv] at hu
    cases hu
  have hterm (m : ℕ) : coordW R v k (R.vec u m) = 0 := by
    rw [coordW_vec, if_neg fun h ↦ hne h.1]
  have hsum : (fun N ↦ ∑ m ∈ Finset.range N, coordW R v k (R.vec u (m + 1))) =
      fun _ ↦ (0 : ℝ) := funext fun N ↦ Finset.sum_eq_zero fun m _ ↦ hterm _
  have hlink : link R (coordW R v k) u = 0 := by
    cases u with
    | nil => rfl
    | cons n w =>
      change (2 : ℝ) ^ n * coordW R v k (R.vec w (n + 1)) = 0
      have hw : v ≠ w := by
        rintro rfl
        rw [nodeType_cons_of_none hv] at hu
        cases hu
      rw [coordW_vec, if_neg fun h ↦ hw h.1, mul_zero]
  unfold Relation
  rw [hsum, hlink, hterm, add_zero]
  exact tendsto_const_nhds

theorem relation_of_mem_treeSpan {a : CountableOrdinal} {h : WeakDual ℝ Z}
    (hh : h ∈ treeSpan R a) {u : List ℕ} {b : CountableOrdinal} (hu : nodeType a u = some b) :
    Relation R u h := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨v, _, n, -, rfl⟩ | ⟨v, k, hv, rfl⟩
    · exact relation_edge R v n u
    · exact relation_coordW R hv k hu
  | zero => exact relation_zero R u
  | add x y _ _ hx hy => exact hx.add R hy
  | smul c x _ hx => exact hx.smul R c

/-- A relation passes to weak-star limits of sets on which the coordinates along the row decay
uniformly. -/
theorem relation_of_mem_closure {u : List ℕ} {K : Set (WeakDual ℝ Z)} {n₀ : ℕ} {D : ℝ}
    (hK : ∀ h ∈ K, Relation R u h)
    (hdec : ∀ h ∈ K, ∀ n, n₀ ≤ n → |h (R.vec u (n + 1))| ≤ D / 2 ^ n)
    {h : WeakDual ℝ Z} (hh : h ∈ closure K) : Relation R u h := by
  have hclosed (j : ℕ) : IsClosed {g : WeakDual ℝ Z |
      dist (∑ m ∈ Finset.range (n₀ + j), g (R.vec u (m + 1))) (g (R.vec u 0) + link R g u) ≤
        2 * D / 2 ^ n₀ / 2 ^ j} := by
    refine isClosed_le (Continuous.dist ?_ ?_) continuous_const
    · exact continuous_finsetSum _ fun m _ ↦ WeakDual.eval_continuous _
    · exact (WeakDual.eval_continuous _).add (continuous_link R u)
  have hmem (j : ℕ) : K ⊆ {g : WeakDual ℝ Z |
      dist (∑ m ∈ Finset.range (n₀ + j), g (R.vec u (m + 1))) (g (R.vec u 0) + link R g u) ≤
        2 * D / 2 ^ n₀ / 2 ^ j} := by
    intro g hg
    refine dist_le_of_le_geometric_two_of_tendsto (C := 2 * D / 2 ^ n₀)
      (f := fun j ↦ ∑ m ∈ Finset.range (n₀ + j), g (R.vec u (m + 1))) (fun i ↦ ?_) ?_ j
    · have h1 := hdec g hg (n₀ + i) (Nat.le_add_right _ _)
      change dist _ (∑ m ∈ Finset.range (n₀ + i + 1), g (R.vec u (m + 1))) ≤ _
      rw [Finset.sum_range_succ, dist_eq_norm, sub_add_cancel_left, norm_neg, Real.norm_eq_abs]
      refine h1.trans (le_of_eq ?_)
      rw [pow_add]
      field_simp
    · have h1 := (hK g hg).comp (tendsto_add_atTop_nat n₀)
      refine h1.congr fun j ↦ ?_
      change ∑ m ∈ Finset.range (j + n₀), _ = _
      rw [Nat.add_comm]
  have hall (j : ℕ) := closure_minimal (hmem j) (hclosed j) hh
  have hlim : Tendsto (fun j ↦ ∑ m ∈ Finset.range (n₀ + j), h (R.vec u (m + 1))) atTop
      (𝓝 (h (R.vec u 0) + link R h u)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) hall ?_
    have h2 := tendsto_const_nhds (x := 2 * D / 2 ^ n₀) (f := atTop (α := ℕ)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    rw [mul_zero] at h2
    refine h2.congr fun j ↦ ?_
    rw [one_div, inv_pow, div_eq_mul_inv (2 * D / 2 ^ n₀)]
  unfold Relation
  rw [← tendsto_add_atTop_iff_nat n₀]
  refine hlim.congr fun j ↦ ?_
  rw [Nat.add_comm]

theorem relation_of_mem_transfinite {a : CountableOrdinal} (c : CountableOrdinal) :
    ∀ h ∈ transfinite (treeSpan R a : Set (WeakDual ℝ Z)) c, ∀ (u : List ℕ) (b : CountableOrdinal),
      nodeType a u = some b → c.val ≤ b.val → Relation R u h := by
  refine WellFoundedLT.induction (motive := fun c ↦
    ∀ h ∈ transfinite (treeSpan R a : Set (WeakDual ℝ Z)) c, ∀ (u : List ℕ) (b : CountableOrdinal),
      nodeType a u = some b → c.val ≤ b.val → Relation R u h) c ?_
  intro c ih h hh u b hu hcb
  rw [transfinite_eq] at hh
  by_cases hc : c.val = 0
  · rw [if_pos hc] at hh
    exact relation_of_mem_treeSpan R hh hu
  rw [if_neg hc] at hh
  obtain ⟨⟨d, hd⟩, hh⟩ := mem_iUnion.mp hh
  obtain ⟨r₀, hr₀⟩ := mem_iUnion.mp hh
  set r : ℝ := ((r₀ + 1 : ℕ) : ℝ) with hr
  have hrnonneg : 0 ≤ r := Nat.cast_nonneg _
  have hdb : d.val < b.val := lt_of_lt_of_le hd hcb
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (eventually_lt_arrival_childType b hdb)
  refine relation_of_mem_closure R (n₀ := n₀) (D := 3 * (r * R.rowBound))
    (fun g hg ↦ ih d hd g hg.1 u b hu hdb.le) ?_ hr₀
  intro g hg n hn
  have hgr : ‖WeakDual.toStrongDual g‖ ≤ r := hg.2
  have hCpos := R.rowBound_nonneg
  have hbound (z : Z) (hz : ‖z‖ ≤ R.rowBound) : |g z| ≤ r * R.rowBound :=
    ((WeakDual.toStrongDual g).le_opNorm z).trans (mul_le_mul hgr hz (norm_nonneg _) hrnonneg)
  have hchild := hn₀ n hn
  have htype := nodeType_cons_of_some hu n
  cases hb' : childType b n with
  | none =>
    rw [hb', arrival_none] at hchild
    exact absurd hchild (not_lt.mpr zero_le)
  | some b' =>
    rw [hb', arrival_some] at hchild
    rw [hb'] at htype
    have hrel := ih d hd g hg.1 (n :: u) b' htype (Order.lt_add_one_iff.mp hchild)
    have hzero := hbound _ (R.norm_vec_zero_le (n :: u))
    have hsum (N : ℕ) : |∑ m ∈ Finset.range N, g (R.vec (n :: u) (m + 1))| ≤
        2 * (r * R.rowBound) := by
      have h1 := hbound _ (R.norm_rowSum_le (n :: u) (N + 1))
      rw [map_sum, Finset.sum_range_succ'] at h1
      have h2 := abs_sub_abs_le_abs_sub (∑ m ∈ Finset.range N, g (R.vec (n :: u) (m + 1)))
        (-g (R.vec (n :: u) 0))
      rw [sub_neg_eq_add, abs_neg] at h2
      linarith
    have hlim := le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hrel)
      (Eventually.of_forall hsum)
    change |g (R.vec (n :: u) 0) + (2 : ℝ) ^ n * g (R.vec u (n + 1))| ≤ _ at hlim
    have h3 : |(2 : ℝ) ^ n * g (R.vec u (n + 1))| ≤ 3 * (r * R.rowBound) := by
      have h4 := abs_sub_abs_le_abs_sub ((2 : ℝ) ^ n * g (R.vec u (n + 1)))
        (-g (R.vec (n :: u) 0))
      rw [sub_neg_eq_add, abs_neg, add_comm ((2 : ℝ) ^ n * g (R.vec u (n + 1)))] at h4
      linarith
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)] at h3
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact h3

/-- The derived set of order `a` is proper. -/
theorem transfinite_treeSpan_ne_univ (a : CountableOrdinal) :
    transfinite (treeSpan R a : Set (WeakDual ℝ Z)) a ≠ univ := by
  intro huniv
  have h := relation_of_mem_transfinite R (a := a) a (coordW R [] 0) (huniv ▸ mem_univ _) [] a
    (nodeType_nil a) le_rfl
  have hterm (m : ℕ) : coordW R [] 0 (R.vec [] (m + 1)) = 0 := by
    rw [coordW_vec, if_neg]
    simp
  have hsum : (fun N ↦ ∑ m ∈ Finset.range N, coordW R [] 0 (R.vec [] (m + 1))) =
      fun _ ↦ (0 : ℝ) := funext fun N ↦ Finset.sum_eq_zero fun m _ ↦ hterm m
  unfold Relation at h
  rw [hsum, coordW_vec, if_pos ⟨rfl, rfl⟩] at h
  have h1 := tendsto_nhds_unique h tendsto_const_nhds
  change (1 : ℝ) + 0 = 0 at h1
  norm_num at h1

end OstrovskiiTree

end Papers.ComplexityPolishSubgroups20261115
