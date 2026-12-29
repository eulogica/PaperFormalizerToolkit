module

public import Papers.NiemiecUniversalGroups260925151v1.T2
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.CompactExtension
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.TorsionEnlargement

/-! Niemiec's extension theorem for homomorphisms with relatively compact range. -/

public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

section Seminorm

variable {r : ℝ≥0∞} {N : ℕ} {X : Type u} [NormedAddCommGroup X] [CompleteSpace X]

/-- Let [a complete group of the class](hyp:hX) have [dense elements of finite order](hyp:ht) and
[the finite extension property](hyp:hE). For [a semivalue](hyp:t) on an abelian group whose
[quotients by the elements of value zero are in the class](hyp:hcl), [a homomorphism on a subgroup
which carries the semivalue to the norm](hyp:hφ) and has [totally bounded range](hyp:hb) [extends to
a homomorphism on the whole group with the same property](goal). -/
theorem exists_extension_of_seminorm (hN : ValidExponentParameter N) (hX : InNormedClass r N X)
    (ht : Dense {x : X | IsOfFinAddOrder x}) (hE : HasFiniteExtension r N X) {H : Type u}
    [AddCommGroup H] (t : AddGroupSeminorm H)
    (hcl : ∀ (D : Type u) [NormedAddCommGroup D] (q : H →+ D), Function.Surjective q →
      (∀ x, ‖q x‖ = t x) → InNormedClass r N D) (K : AddSubgroup H) (φ : K →+ X)
    (hφ : ∀ k, ‖φ k‖ = t k) (hb : TotallyBounded (Set.range φ)) :
    ∃ Φ : H →+ X, (∀ x, ‖Φ x‖ = t x) ∧ ∀ k : K, Φ k = φ k := by
  obtain ⟨D, _, q, hq, hqt⟩ := exists_normed_quotient t
  have hD := hcl D q hq hqt
  obtain ⟨L, _, w, hL, hw, htL⟩ : ∃ (L : Type u) (_ : NormedAddCommGroup L) (w : D →+ L),
      InNormedClass r N L ∧ (∀ x, ‖w x‖ = ‖x‖) ∧ Dense {x : L | IsOfFinAddOrder x} := by
    rcases hN with rfl | hN
    · exact exists_torsion_enlargement hD
    · refine ⟨D, inferInstance, AddMonoidHom.id D, hD, fun _ ↦ rfl, ?_⟩
      have h : {x : D | IsOfFinAddOrder x} = Set.univ := Set.eq_univ_of_forall fun x ↦
        isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨N, by omega, hD.exponent x⟩
      rw [h]
      exact dense_univ
  let θ : K →+ L × X := ((w.comp q).comp K.subtype).prod φ
  have hΓ : IsoGraph θ.range := by
    rintro _ ⟨k, rfl⟩
    exact ((hw _).trans (hqt _)).trans (hφ k).symm
  obtain ⟨Φ, hΦ, hΦΓ⟩ := hΓ.exists_isometric_extension hX ht hE hL htL (hb.subset (by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, rfl⟩))
  exact ⟨Φ.comp (w.comp q), fun x ↦ (hΦ _).trans ((hw _).trans (hqt x)),
    fun k ↦ hΦΓ _ ⟨k, rfl⟩⟩

end Seminorm

section Majorant

variable {H : Type u} [NormedAddCommGroup H] {K : AddSubgroup H}

/-- [A bounded continuous semivalue](hyp:hM,hc) on a subgroup of a normed group [is bounded by a
continuous semivalue on the whole group which is at least the minimum of one and the
norm](goal). -/
lemma exists_seminorm_majorant (s : AddGroupSeminorm K) {M : ℝ} (hM : ∀ k, s k ≤ M)
    (hc : ∀ ε > 0, ∃ δ > 0, ∀ k : K, ‖(k : H)‖ < δ → s k < ε) :
    ∃ w : AddGroupSeminorm H, (∀ k : K, s k ≤ w k) ∧ (∀ x, min 1 ‖x‖ ≤ w x) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ x, ‖x‖ < δ → w x < ε := by
  let S : Set (ℝ × ℝ) := {c | 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ ∀ k : K, s k ≤ c.1 + c.2 * ‖(k : H)‖}
  have hM0 : 0 ≤ M := (apply_nonneg s 0).trans (hM 0)
  have hSM : (M, 0) ∈ S := ⟨hM0, le_rfl, fun k ↦ by simpa using hM k⟩
  let f (x : H) (c : S) : ℝ := c.val.1 + c.val.2 * ‖x‖
  have hf0 (x : H) (c : S) : 0 ≤ f x c :=
    add_nonneg c.property.1 (mul_nonneg c.property.2.1 (norm_nonneg x))
  have : Nonempty S := ⟨⟨_, hSM⟩⟩
  have hbdd (x : H) : BddBelow (Set.range (f x)) := ⟨0, by
    rintro _ ⟨c, rfl⟩
    exact hf0 x c⟩
  let w₀ (x : H) : ℝ := ⨅ c, f x c
  have hw₀le (x : H) (c : S) : w₀ x ≤ f x c := ciInf_le (hbdd x) c
  have hw₀nn (x : H) : 0 ≤ w₀ x := le_ciInf (hf0 x)
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ x, ‖x‖ < δ → w₀ x < ε := by
    obtain ⟨δ, hδ, hδs⟩ := hc (ε / 2) (half_pos hε)
    have hcS : (ε / 2, M / δ) ∈ S := by
      refine ⟨(half_pos hε).le, div_nonneg hM0 hδ.le, fun k ↦ ?_⟩
      by_cases hk : ‖(k : H)‖ < δ
      · have : 0 ≤ M / δ * ‖(k : H)‖ := by positivity
        linarith [hδs k hk]
      · have h1 : M ≤ M / δ * ‖(k : H)‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
          exact mul_le_mul_of_nonneg_left (not_lt.mp hk) hM0
        change s k ≤ ε / 2 + M / δ * ‖(k : H)‖
        linarith [hM k]
    refine ⟨ε / 2 / (M / δ + 1), by positivity, fun x hx ↦ (hw₀le x ⟨_, hcS⟩).trans_lt ?_⟩
    change ε / 2 + M / δ * ‖x‖ < ε
    have h2 : M / δ * ‖x‖ ≤ (M / δ + 1) * ‖x‖ := by nlinarith [norm_nonneg x]
    have h3 : (M / δ + 1) * ‖x‖ < ε / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hx
      linarith
    linarith
  have hadd (x y : H) : w₀ (x + y) ≤ w₀ x + w₀ y := by
    refine le_ciInf_add_ciInf fun c c' ↦ ?_
    have hxy := norm_add_le x y
    rcases le_total c.val.2 c'.val.2 with h | h
    · refine (hw₀le _ c).trans ?_
      have h1 : c.val.2 * ‖x + y‖ ≤ c.val.2 * ‖x‖ + c'.val.2 * ‖y‖ := by
        nlinarith [mul_le_mul_of_nonneg_left hxy c.property.2.1,
          mul_le_mul_of_nonneg_right h (norm_nonneg y)]
      change c.val.1 + _ ≤ (c.val.1 + _) + (c'.val.1 + _)
      linarith [c'.property.1]
    · refine (hw₀le _ c').trans ?_
      have h1 : c'.val.2 * ‖x + y‖ ≤ c.val.2 * ‖x‖ + c'.val.2 * ‖y‖ := by
        nlinarith [mul_le_mul_of_nonneg_left hxy c'.property.2.1,
          mul_le_mul_of_nonneg_right h (norm_nonneg x)]
      change c'.val.1 + _ ≤ (c.val.1 + _) + (c'.val.1 + _)
      linarith [c.property.1]
  have hzero : w₀ 0 = 0 := by
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (hw₀nn 0)
    obtain ⟨δ, hδ, h⟩ := hsmall ε hε
    simpa using h 0 (by simpa using hδ)
  let w₀' : AddGroupSeminorm H :=
    { toFun := w₀
      map_zero' := hzero
      add_le' := hadd
      neg' := fun x ↦ by simp only [w₀, f, norm_neg] }
  let τ := truncSeminorm (normAddGroupSeminorm H) 1 zero_le_one
  have hτ (x : H) : τ x = min 1 ‖x‖ := truncSeminorm_apply _ _ _
  refine ⟨w₀' + τ, fun k ↦ ?_, fun x ↦ ?_, fun ε hε ↦ ?_⟩
  · have h1 : s k ≤ w₀ k := le_ciInf fun c ↦ c.property.2.2 k
    exact h1.trans (le_add_of_nonneg_right (apply_nonneg τ _))
  · rw [← hτ]
    exact le_add_of_nonneg_left (hw₀nn x)
  · obtain ⟨δ, hδ, h⟩ := hsmall (ε / 2) (half_pos hε)
    refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun x hx ↦ ?_⟩
    have h1 := h x (hx.trans_le (min_le_left _ _))
    have h2 : τ x < ε / 2 :=
      (hτ x).trans_lt ((min_le_right _ _).trans_lt (hx.trans_le (min_le_right _ _)))
    change w₀ x + τ x < ε
    linarith

/-- [A continuous semivalue bounded by a positive constant](hyp:hM,hc) on a closed
subgroup of a normed group [extends to a continuous semivalue on the whole group with the same bound
and without new elements of value zero; if small values on the subgroup force a small norm, the same
holds on the whole group](goal). This is a form of Lemma 2.7 of Niemiec's paper. -/
theorem exists_seminorm_extension (hK : IsClosed (K : Set H)) (s : AddGroupSeminorm K) {M : ℝ}
    (hM0 : 0 < M) (hM : ∀ k, s k ≤ M)
    (hc : ∀ ε > 0, ∃ δ > 0, ∀ k : K, ‖(k : H)‖ < δ → s k < ε) :
    ∃ t : AddGroupSeminorm H, (∀ k : K, t k = s k) ∧ (∀ x, t x ≤ M) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x, ‖x‖ < δ → t x < ε) ∧
      (∀ x, t x = 0 → x ∈ K) ∧
      ((∀ ε > 0, ∃ δ > 0, ∀ k : K, s k < δ → ‖(k : H)‖ < ε) →
        ∀ ε > 0, ∃ δ > 0, ∀ x, t x < δ → ‖x‖ < ε) := by
  obtain ⟨w, hsw, hw1, hwc⟩ := exists_seminorm_majorant s hM hc
  let f (x : H) (k : K) : ℝ := w (x - k) + s k
  have hf0 (x : H) (k : K) : 0 ≤ f x k := add_nonneg (apply_nonneg w _) (apply_nonneg s _)
  have hbdd (x : H) : BddBelow (Set.range (f x)) := ⟨0, by
    rintro _ ⟨c, rfl⟩
    exact hf0 x c⟩
  let t₀ (x : H) : ℝ := ⨅ k, f x k
  have ht₀le (x : H) (k : K) : t₀ x ≤ w (x - k) + s k := ciInf_le (hbdd x) k
  have ht₀nn (x : H) : 0 ≤ t₀ x := le_ciInf (hf0 x)
  have ht₀w (x : H) : t₀ x ≤ w x := by
    simpa using ht₀le x 0
  have ht₀K (k : K) : t₀ k = s k := by
    refine le_antisymm (by simpa using ht₀le k k) (le_ciInf fun k' ↦ ?_)
    have h1 := hsw (k - k')
    have h2 := map_add_le_add s (k - k') k'
    rw [sub_add_cancel] at h2
    exact h2.trans (add_le_add_left h1 _)
  have hneg (x : H) : t₀ (-x) ≤ t₀ x := le_ciInf fun k ↦ by
    refine (ht₀le (-x) (-k)).trans_eq ?_
    rw [map_neg_eq_map s k]
    change w (-x - ((-k : K) : H)) + s k = w (x - k) + s k
    rw [← map_neg_eq_map w (x - k)]
    congr 2
    rw [AddSubgroup.coe_neg]
    abel
  let t₀' : AddGroupSeminorm H :=
    { toFun := t₀
      map_zero' := le_antisymm ((ht₀w 0).trans_eq (map_zero w)) (ht₀nn 0)
      add_le' := fun x y ↦ le_ciInf_add_ciInf fun k k' ↦ by
        refine (ht₀le _ (k + k')).trans ?_
        have h1 := map_add_le_add w (x - k) (y - k')
        have h2 := map_add_le_add s k k'
        rw [AddSubgroup.coe_add, add_sub_add_comm]
        change _ ≤ (w (x - k) + s k) + (w (y - k') + s k')
        linarith
      neg' := fun x ↦ le_antisymm (hneg x) (by simpa using hneg (-x)) }
  have hex {x : H} {ε : ℝ} (h : t₀ x < ε) : ∃ k : K, w (x - k) + s k < ε := exists_lt_of_ciInf_lt h
  let t := truncSeminorm t₀' M hM0.le
  have ht (x : H) : t x = min M (t₀ x) := truncSeminorm_apply _ _ _
  refine ⟨t, fun k ↦ ?_, fun x ↦ ?_, fun ε hε ↦ ?_, fun x hx ↦ ?_, fun hs ε hε ↦ ?_⟩
  · rw [ht, ht₀K, min_eq_right (hM k)]
  · rw [ht]
    exact min_le_left _ _
  · obtain ⟨δ, hδ, h⟩ := hwc ε hε
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    rw [ht]
    exact (min_le_right _ _).trans_lt ((ht₀w x).trans_lt (h x hx))
  · have h0 : t₀ x = 0 := by
      rw [ht] at hx
      rcases min_choice M (t₀ x) with h | h
      · exact absurd (h.symm.trans hx) hM0.ne'
      · exact h.symm.trans hx
    have h1 : x ∈ closure (K : Set H) := by
      refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := hex (h0.trans_lt (lt_min hε one_pos))
      refine ⟨k, k.property, ?_⟩
      rw [dist_eq_norm]
      have h2 := hw1 (x - k)
      have h3 := apply_nonneg s k
      have h4 : min 1 ‖x - k‖ < min ε 1 := by linarith
      rcases min_choice 1 ‖x - (k : H)‖ with h | h
      · rw [h] at h4
        exact absurd (h4.trans_le (min_le_right _ _)) (lt_irrefl _)
      · rw [h] at h4
        exact h4.trans_le (min_le_left _ _)
    rwa [hK.closure_eq] at h1
  · obtain ⟨δ, hδ, h⟩ := hs (ε / 2) (half_pos hε)
    refine ⟨min M (min δ (min (ε / 2) 1)), by positivity, fun x hx ↦ ?_⟩
    have h1 : t₀ x < min δ (min (ε / 2) 1) := by
      rw [ht] at hx
      rcases min_choice M (t₀ x) with h' | h'
      · rw [h'] at hx
        exact absurd (hx.trans_le (min_le_left _ _)) (lt_irrefl _)
      · rw [h'] at hx
        exact hx.trans_le (min_le_right _ _)
    obtain ⟨k, hk⟩ := hex h1
    have h2 := hw1 (x - k)
    have h3 := apply_nonneg s k
    have h4 := apply_nonneg w (x - k)
    have h5 : ‖(k : H)‖ < ε / 2 := h k (by linarith [min_le_left δ (min (ε / 2) 1)])
    have h6 : min 1 ‖x - (k : H)‖ < min (ε / 2) 1 := by
      linarith [min_le_right δ (min (ε / 2) 1)]
    have h7 : ‖x - (k : H)‖ < ε / 2 := by
      rcases min_choice 1 ‖x - (k : H)‖ with h' | h'
      · rw [h'] at h6
        exact absurd (h6.trans_le (min_le_right _ _)) (lt_irrefl _)
      · rw [h'] at h6
        exact h6.trans_le (min_le_left _ _)
    calc ‖x‖ = ‖(x - k) + k‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - k‖ + ‖(k : H)‖ := norm_add_le _ _
      _ < ε := by linarith

end Majorant

section Conclusion

variable {r : ℝ≥0∞} {N : ℕ} {X : Type u} [NormedAddCommGroup X] [CompleteSpace X]

/-- Let [a complete group of the class](hyp:hX) have [dense elements of finite order](hyp:ht) and
[the finite extension property](hyp:hE), let [another group be in the class](hyp:hH), and consider
[a continuous homomorphism](hyp:hφ) on [a closed subgroup](hyp:hK) with [relatively compact
range](hyp:hb). [It extends to a continuous homomorphism with the same kernel, which is a
topological embedding if the given homomorphism is one, and an isometric homomorphism has an
isometric extension](goal). This is Theorem 1.2 (A) of Niemiec's paper. -/
theorem exists_continuous_extension (hN : ValidExponentParameter N) (hX : InNormedClass r N X)
    (ht : Dense {x : X | IsOfFinAddOrder x}) (hE : HasFiniteExtension r N X) {H : Type u}
    [NormedAddCommGroup H] (hH : InNormedClass r N H) {K : AddSubgroup H}
    (hK : IsClosed (K : Set H)) (φ : K →+ X) (hφ : Continuous φ)
    (hb : IsCompact (closure (Set.range φ))) :
    (∃ Φ : H →+ X, Continuous Φ ∧ (∀ k : K, Φ k = φ k) ∧ Φ.ker = φ.ker.map K.subtype ∧
      (Topology.IsEmbedding φ → Topology.IsEmbedding Φ)) ∧
      (Isometry φ → ∃ Φ : H →+ X, (∀ k : K, Φ k = φ k) ∧ Isometry Φ) := by
  have hbt : TotallyBounded (Set.range φ) := hb.totallyBounded.subset subset_closure
  constructor
  swap
  · intro hiso
    obtain ⟨Φ, hΦ, hΦK⟩ := exists_extension_of_seminorm hN hX ht hE (normAddGroupSeminorm H)
      (fun D _ q hq hqt ↦ hH.of_denseRange q hqt hq.denseRange) K φ
      (fun k ↦ (AddMonoidHomClass.isometry_iff_norm φ).mp hiso k) hbt
    exact ⟨Φ, hΦK, AddMonoidHomClass.isometry_of_norm Φ hΦ⟩
  let s : AddGroupSeminorm K := (normAddGroupSeminorm X).comp φ
  have hs (k : K) : s k = ‖φ k‖ := rfl
  obtain ⟨M, hM0, hM, hM1⟩ : ∃ M : ℝ, 0 < M ∧ (∀ k, s k ≤ M) ∧ (r = 1 → M ≤ 1) := by
    by_cases hr : r = 1
    · exact ⟨1, one_pos, fun k ↦ hX.bounded hr _, fun _ ↦ le_rfl⟩
    · obtain ⟨M, hM⟩ := hbt.isBounded.exists_norm_le
      exact ⟨max M 1, by positivity, fun k ↦ (hM _ ⟨k, rfl⟩).trans (le_max_left _ _),
        fun h ↦ absurd h hr⟩
  have hsc (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ k : K, ‖(k : H)‖ < δ → s k < ε := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp hφ 0 ε hε
    refine ⟨δ, hδ, fun k hk ↦ ?_⟩
    have h1 := h k (by simpa [dist_eq_norm] using hk)
    simpa [dist_eq_norm, hs] using h1
  obtain ⟨t, htK, htM, htc, ht0, htemb⟩ := exists_seminorm_extension hK s hM0 hM hsc
  have htcl (D : Type u) [NormedAddCommGroup D] (q : H →+ D) (hq : Function.Surjective q)
      (hqt : ∀ x, ‖q x‖ = t x) : InNormedClass r N D := by
    have hqc : Continuous q := by
      refine continuous_of_continuousAt_zero q (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
      obtain ⟨δ, hδ, h⟩ := htc ε hε
      refine ⟨δ, hδ, fun x hx ↦ ?_⟩
      rw [map_zero, dist_zero_right, hqt]
      exact h x (by simpa using hx)
    have := hH.separable
    refine ⟨hq.denseRange.separableSpace hqc, fun x ↦ ?_, fun hr x ↦ ?_, fun x ↦ ?_⟩
    · refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_)
        (tendsto_const_div_atTop_nhds_zero_nat M)
      obtain ⟨y, hy⟩ := hq (n • x)
      rw [← hy, hqt]
      gcongr
      exact htM y
    · obtain ⟨y, rfl⟩ := hq x
      rw [hqt]
      exact (htM y).trans (hM1 hr)
    · obtain ⟨y, rfl⟩ := hq x
      rw [← map_nsmul, hH.exponent, map_zero]
  obtain ⟨Φ, hΦ, hΦK⟩ := exists_extension_of_seminorm hN hX ht hE t htcl K φ
    (fun k ↦ (htK k).symm) hbt
  have hΦc : Continuous Φ := by
    refine continuous_of_continuousAt_zero Φ (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨δ, hδ, h⟩ := htc ε hε
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    rw [map_zero, dist_zero_right, hΦ]
    exact h x (by simpa using hx)
  refine ⟨Φ, hΦc, hΦK, ?_, fun hemb ↦ ?_⟩
  · ext x
    constructor
    · intro hx
      have h1 : t x = 0 := by rw [← hΦ, AddMonoidHom.mem_ker.mp hx, norm_zero]
      have h2 := ht0 x h1
      exact ⟨⟨x, h2⟩, AddMonoidHom.mem_ker.mpr
        ((hΦK ⟨x, h2⟩).symm.trans (AddMonoidHom.mem_ker.mp hx)), rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact AddMonoidHom.mem_ker.mpr ((hΦK k).trans (AddMonoidHom.mem_ker.mp hk))
  · have hse (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ k : K, s k < δ → ‖(k : H)‖ < ε := by
      have h1 : Metric.ball (0 : K) ε ∈ comap φ (𝓝 (φ 0)) := by
        rw [← hemb.nhds_eq_comap]
        exact Metric.ball_mem_nhds _ hε
      obtain ⟨V, hV, hVε⟩ := mem_comap.mp h1
      obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp hV
      refine ⟨δ, hδ, fun k hk ↦ ?_⟩
      have h2 : k ∈ Metric.ball (0 : K) ε := hVε (hδV (by simpa [dist_eq_norm, hs] using hk))
      simpa using h2
    have hte := htemb hse
    have hind : Topology.IsInducing Φ := by
      refine (IsTopologicalAddGroup.isInducing_iff_nhds_zero).mpr (le_antisymm ?_ ?_)
      · exact map_le_iff_le_comap.mp (hΦc.tendsto' 0 0 (map_zero Φ))
      · intro V hV
        obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hV
        obtain ⟨δ, hδ, h⟩ := hte ε hε
        refine mem_comap.mpr ⟨Metric.ball 0 δ, Metric.ball_mem_nhds _ hδ, fun x hx ↦ hεV ?_⟩
        have h1 : ‖Φ x‖ < δ := by simpa using hx
        rw [hΦ] at h1
        simpa using h x h1
    exact hind.isEmbedding

end Conclusion

variable (U : ℝ≥0∞ → ℕ → Type u) [∀ r N, AddCommGroup (U r N)] (v : ∀ r N, AddGroupNorm (U r N))

/-- [A complete group](hyp:hY) that is isometrically isomorphic to a group of the class with dense
elements of finite order and the finite extension property [has these properties too](goal). -/
lemma extension_transport {r : ℝ≥0∞} {N : ℕ} {Y Z : Type u} [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] [CompleteSpace Y] (hY : InNormedClass r N Y)
    (ht : Dense {x : Y | IsOfFinAddOrder x}) (hE : HasFiniteExtension r N Y) (e : Y ≃+ Z)
    (he : Isometry e) : CompleteSpace Z ∧ InNormedClass r N Z ∧
      Dense {x : Z | IsOfFinAddOrder x} ∧ HasFiniteExtension r N Z := by
  have hen (y : Y) : ‖e y‖ = ‖y‖ := (AddMonoidHomClass.isometry_iff_norm e).mp he y
  let e' : Y ≃ᵢ Z := ⟨e.toEquiv, he⟩
  refine ⟨e'.symm.completeSpace, hY.of_denseRange (e : Y →+ Z) hen e.surjective.denseRange,
    dense_torsion_of_denseRange ht (e : Y →+ Z) he.continuous e.surjective.denseRange,
    fun H _ _ hH F _ _ f g hfg ↦ ?_⟩
  obtain ⟨ψ, hψ, hψf⟩ := hE H hH F f ((e.symm : Z →+ Y).comp g) fun c ↦ by
    rw [hfg, ← hen]
    exact congrArg norm (e.apply_symm_apply _).symm
  refine ⟨(e : Y →+ Z).comp ψ, fun h ↦ (hen _).trans (hψ h), fun c ↦ ?_⟩
  change e (ψ (f c)) = g c
  rw [hψf]
  exact e.apply_symm_apply _

/-- [The members of a family with Niemiec's characterization](hyp:hChar) [satisfy the
specification of the universal groups](goal). -/
theorem niemiecCharacterization_specification (hChar : niemiecCharacterization U v) {r : ℝ≥0∞}
    (hr : ValidDiameterParameter r) {N : ℕ} (hN : ValidExponentParameter N) :
    UniversalGroupSpecification (U r N) (v r N) r N := by
  obtain ⟨G, _, p, hG, ⟨e, he⟩, -⟩ := hChar r hr N hN
  have := hG.1.1
  obtain ⟨h1, h2, h3, h4⟩ := extension_transport ((inValuedClass_iff p r hN).mp hG.1.2)
    (hG.dense_torsion hN) (hG.hasFiniteExtension hN) (Z := WithValue (U r N) (v r N)) e he
  exact universalGroupSpecification_of_extension hN _ h1 h2 h3 h4

/-- [Niemiec's extension theorem holds](goal) for each family of valued groups with [his
characterization](hyp:hChar). This is Theorem 1.2 (A) of Niemiec's paper. -/
theorem niemiecExtensionProperty_holds (hChar : niemiecCharacterization U v) :
    niemiecExtensionProperty U v hChar := by
  intro r hr N hN H _ q hq K φ hK hφ
  have hU := niemiecCharacterization_specification U v hChar hr hN
  have := hU.1.1
  obtain ⟨⟨Φ, h1, h2, h3, h4⟩, h5⟩ := exists_continuous_extension hN
    ((inValuedClass_iff _ r hN).mp hU.1.2) (hU.dense_torsion hN) (hU.hasFiniteExtension hN)
    ((inValuedClass_iff q r hN).mp hq) hK φ hφ.1 hφ.2
  refine ⟨⟨Φ, h1, h2, h3⟩, fun h ↦ ⟨Φ, h1, h2, h4 h⟩, fun h ↦ ?_⟩
  obtain ⟨Ψ, h6, h7⟩ := h5 h
  exact ⟨Ψ, h7.continuous, h6, h7⟩

end Papers.NiemiecUniversalGroups260925151v1
