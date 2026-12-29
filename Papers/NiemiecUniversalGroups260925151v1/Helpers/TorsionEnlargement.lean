module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.FiniteExtensionProperty
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Nat.Pairing

/-! Enlarging a valued abelian group so that the elements of finite order become dense. -/

@[expose] public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

/-- The [sum of a sequence of semivalues on the integers](goal), as a semivalue on the finitely
supported sequences of integers. -/
noncomputable def sumSeminorm (σ : ℕ → AddGroupSeminorm ℤ) : AddGroupSeminorm (ℕ →₀ ℤ) :=
  { toFun := fun e ↦ e.sum fun n k ↦ σ n k
    map_zero' := Finsupp.sum_zero_index
    add_le' := fun x y ↦ by
      have h0 (n : ℕ) : σ n 0 = 0 := map_zero _
      rw [Finsupp.sum_of_support_subset (x + y) Finsupp.support_add _ fun n _ ↦ h0 n,
        Finsupp.sum_of_support_subset x (Finset.subset_union_left (s₂ := y.support)) _
          fun n _ ↦ h0 n,
        Finsupp.sum_of_support_subset y (Finset.subset_union_right (s₁ := x.support)) _
          fun n _ ↦ h0 n, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun n _ ↦ map_add_le_add (σ n) _ _
    neg' := fun x ↦ by
      simp only [Finsupp.sum, Finsupp.support_neg, Finsupp.neg_apply, map_neg_eq_map] }

/-- [The sum of semivalues at a finitely supported sequence](goal) is the finite sum of the
values. -/
lemma sumSeminorm_apply (σ : ℕ → AddGroupSeminorm ℤ) (e : ℕ →₀ ℤ) :
    sumSeminorm σ e = e.sum fun n k ↦ σ n k := rfl

/-- [The sum of semivalues at a sequence with one nonzero term](goal) is the value of this term. -/
lemma sumSeminorm_single (σ : ℕ → AddGroupSeminorm ℤ) (n : ℕ) (k : ℤ) :
    sumSeminorm σ (Finsupp.single n k) = σ n k :=
  Finsupp.sum_single_index (map_zero _)

/-- For [a nonnegative constant](hyp:hM), [the semivalue on the integers](goal) that is zero on the
multiples of a given number and equal to the constant elsewhere. -/
noncomputable def modSeminorm (m : ℕ) (M : ℝ) (hM : 0 ≤ M) : AddGroupSeminorm ℤ :=
  { toFun := fun k ↦ if (m : ℤ) ∣ k then 0 else M
    map_zero' := if_pos (dvd_zero _)
    add_le' := fun x y ↦ by
      by_cases hx : (m : ℤ) ∣ x
      · simp only [hx, if_true, dvd_add_right hx, zero_add, le_refl]
      · simp only [hx, if_false]
        split_ifs <;> linarith
    neg' := fun x ↦ by simp only [dvd_neg] }

/-- For [a nonnegative constant](hyp:hε), [the semivalue on the integers](goal) that multiplies the
absolute value by the constant. -/
noncomputable def scaledSeminorm (ε : ℝ) (hε : 0 ≤ ε) : AddGroupSeminorm ℤ :=
  { toFun := fun k ↦ ε * |(k : ℝ)|
    map_zero' := by simp
    add_le' := fun x y ↦ by
      rw [← mul_add, Int.cast_add]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hε
    neg' := fun x ↦ by rw [Int.cast_neg, abs_neg] }

/-- [An element of sublinear growth](hyp:hx) and [a positive number](hyp:hε) [admit a positive
integer m and a constant such that each multiple of the element is bounded by the number times the
absolute value of the factor, with the constant added if m does not divide the factor](goal). -/
lemma exists_mod_bound {L : Type u} [NormedAddCommGroup L] {x : L}
    (hx : Tendsto (fun n : ℕ ↦ ‖n • x‖ / (n : ℝ)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ (M : ℝ) (hM : 0 ≤ M), ∀ k : ℤ,
      ‖k • x‖ ≤ modSeminorm m M hM k + scaledSeminorm ε hε.le k := by
  obtain ⟨n₀, hn₀⟩ := (hx.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  let m := max n₀ 1
  have hm : 0 < m := lt_of_lt_of_le one_pos (le_max_right _ _)
  let M : ℝ := ∑ j ∈ Finset.range m, ‖j • x‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hlarge {j : ℕ} (hj : m ≤ j) : ‖j • x‖ ≤ ε * j := by
    have h1 := hn₀ j ((le_max_left _ _).trans hj)
    have h2 : (0 : ℝ) < j := by exact_mod_cast hm.trans_le hj
    exact ((div_lt_iff₀ h2).mp h1).le
  refine ⟨m, hm, M, hM, fun k ↦ ?_⟩
  have hk : ‖k • x‖ = ‖k.natAbs • x‖ := by
    rcases Int.natAbs_eq k with h | h
    · conv_lhs => rw [h, natCast_zsmul]
    · conv_lhs => rw [h, neg_smul, norm_neg, natCast_zsmul]
  have hs : scaledSeminorm ε hε.le k = ε * k.natAbs := by
    change ε * |(k : ℝ)| = _
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hs0 : 0 ≤ ε * (k.natAbs : ℝ) := by positivity
  have hmod : 0 ≤ modSeminorm m M hM k := apply_nonneg _ _
  rw [hk, hs]
  by_cases hlt : k.natAbs < m
  · by_cases hdvd : (m : ℤ) ∣ k
    · have h0 : k.natAbs = 0 := Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.mp hdvd) hlt
      rw [h0, zero_nsmul, norm_zero]
      simp
    · have h1 : modSeminorm m M hM k = M := if_neg hdvd
      rw [h1]
      have h2 : ‖k.natAbs • x‖ ≤ M :=
        Finset.single_le_sum (f := fun j ↦ ‖j • x‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr hlt)
      linarith
  · linarith [hlarge (not_lt.mp hlt)]

/-- [The values of the multiples of an element of finite order](hyp:hx) [grow
sublinearly](goal). -/
lemma sublinear_of_isOfFinAddOrder {L : Type u} [NormedAddCommGroup L] {x : L}
    (hx : IsOfFinAddOrder x) : Tendsto (fun n : ℕ ↦ ‖n • x‖ / (n : ℝ)) atTop (𝓝 0) := by
  have hfin : (Set.range fun n : ℕ ↦ ‖n • x‖).Finite := by
    have h : (AddSubmonoid.multiples x : Set L).Finite := finite_multiples.mpr hx
    refine (h.image norm).subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨n • x, ⟨n, rfl⟩, rfl⟩
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_)
    (tendsto_const_div_atTop_nhds_zero_nat M)
  gcongr
  exact hM ⟨n, rfl⟩

/-- [A separable normed abelian group whose norm grows sublinearly on multiples](hyp:hL) [has an
isometric embedding into a group of the same class with dense elements of finite order](goal). This
is Theorem 2.12 of Niemiec's paper. -/
theorem exists_torsion_enlargement {r : ℝ≥0∞} {L : Type u} [NormedAddCommGroup L]
    (hL : InNormedClass r 0 L) :
    ∃ (D : Type u) (_ : NormedAddCommGroup D) (w : L →+ D), InNormedClass r 0 D ∧
      (∀ x, ‖w x‖ = ‖x‖) ∧ Dense {x : D | IsOfFinAddOrder x} := by
  have := hL.separable
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq L
  let a (n : ℕ) : L := d n.unpair.1
  let ε (n : ℕ) : ℝ := 1 / ((n.unpair.2 : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by positivity
  choose m hm M hM hbound using fun n ↦ exists_mod_bound (hL.sublinear (a n)) (hε n)
  let E := ULift.{u} (ℕ →₀ ℤ)
  let up : E →+ (ℕ →₀ ℤ) := AddEquiv.ulift.toAddMonoidHom
  let t : AddGroupSeminorm E := (sumSeminorm fun n ↦ modSeminorm (m n) (M n) (hM n)).comp up
  let γ : AddGroupSeminorm E := (sumSeminorm fun n ↦ scaledSeminorm (ε n) (hε n).le).comp up
  let lin : (ℕ →₀ ℤ) →+ L := Finsupp.liftAddHom fun n ↦ zmultiplesHom L (a n)
  obtain ⟨B, _, q, hq, hqt⟩ := exists_normed_quotient t
  have hlin (e : ℕ →₀ ℤ) : lin e = e.sum fun n k ↦ k • a n := rfl
  have htor (x : B) : IsOfFinAddOrder x := by
    obtain ⟨⟨e⟩, rfl⟩ := hq x
    change (q ⟨e⟩) ∈ AddCommGroup.torsion B
    induction e using Finsupp.induction_linear with
    | zero => exact (map_zero q).symm ▸ zero_mem _
    | add e e' h h' =>
      have h1 : q ⟨e + e'⟩ = q ⟨e⟩ + q ⟨e'⟩ := map_add q ⟨e⟩ ⟨e'⟩
      rw [h1]
      exact add_mem h h'
    | single n k =>
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m n, hm n, ?_⟩
      rw [← map_nsmul, ← norm_eq_zero, hqt]
      have h1 : t (m n • (⟨Finsupp.single n k⟩ : E)) =
          sumSeminorm (fun n ↦ modSeminorm (m n) (M n) (hM n)) (m n • Finsupp.single n k) := rfl
      rw [h1, Finsupp.smul_single, sumSeminorm_single]
      exact if_pos ⟨k, by simp⟩
  have hB : InNormedClass ⊤ 0 B := by
    have : Countable E := AddEquiv.ulift.injective.countable
    have : Countable B := hq.countable
    exact ⟨inferInstance, fun x ↦ sublinear_of_isOfFinAddOrder (htor x),
      fun h ↦ absurd h ENNReal.top_ne_one, fun x ↦ zero_nsmul x⟩
  obtain ⟨D, _, w₁, w₂, hD, -, hw₂, hs, hw⟩ := exists_class_amalgam (r := r) hB hL γ q (lin.comp up)
    (fun ⟨e⟩ ↦ by
      rw [hqt]
      change ‖lin e‖ ≤ sumSeminorm _ e + sumSeminorm _ e
      rw [hlin, sumSeminorm_apply, sumSeminorm_apply, Finsupp.sum, Finsupp.sum, Finsupp.sum,
        ← Finset.sum_add_distrib]
      exact norm_sum_le_of_le _ fun n _ ↦ hbound n (e n)) hL.bounded
  refine ⟨D, inferInstance, w₂, hD, hw₂, ?_⟩
  let T : AddSubgroup D := (AddCommGroup.torsion D).topologicalClosure
  have h1 (x : B) : w₁ x ∈ T :=
    (AddCommGroup.torsion D).le_topologicalClosure (w₁.isOfFinAddOrder (htor x))
  have h2 (x : L) : w₂ x ∈ T := by
    refine Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hd x (δ / 2) (by positivity)
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hδ)
    let n := Nat.pair i j
    refine ⟨w₁ (q ⟨Finsupp.single n 1⟩), w₁.isOfFinAddOrder (htor _), ?_⟩
    have h3 := hw ⟨Finsupp.single n 1⟩
    have h4 : (lin.comp up) (⟨Finsupp.single n 1⟩ : E) = d i := by
      change lin (Finsupp.single n 1) = d i
      rw [hlin, Finsupp.sum_single_index (h := fun n (k : ℤ) ↦ k • a n) (zero_smul ℤ _), one_smul]
      simp [a, n]
    have h5 : γ (⟨Finsupp.single n 1⟩ : E) = 1 / ((j : ℝ) + 1) := by
      change sumSeminorm _ (Finsupp.single n 1) = _
      rw [sumSeminorm_single]
      change ε n * |((1 : ℤ) : ℝ)| = _
      simp [ε, n]
    rw [h4, h5] at h3
    have h6 : dist (w₂ x) (w₂ (d i)) < δ / 2 := by
      rw [dist_eq_norm, ← map_sub, hw₂, ← dist_eq_norm]
      exact hi
    rw [norm_sub_rev, ← dist_eq_norm] at h3
    linarith [dist_triangle (w₂ x) (w₂ (d i)) (w₁ (q ⟨Finsupp.single n 1⟩))]
  intro x
  obtain ⟨b, y, rfl⟩ := hs x
  exact T.add_mem (h1 b) (h2 y)

end Papers.NiemiecUniversalGroups260925151v1
