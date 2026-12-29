module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelMonotonicity
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelSecondLevel
public import Papers.ComplexityPolishSubgroups20261115.Foundations.LocalBorelGluing
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachC0Target
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiStageMinimality
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Category arguments for sums of ranges

Let `ι` be a continuous linear injection of a Banach space `E` into a Polish vector space with dense
range. If the range is a countable union of closed sets and is not the whole space, there are small
vectors of the range that come from the ball of `E` and are far from the closure of the image of a
smaller ball. Consider a continuous linear map on the space of null sequences in `E` that is
compatible with `ι` in each coordinate. Then a category argument shows that its range is not a
countable union of sets of multiplicative class two.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.C0Sum

open Set Filter Topology TopologicalSpace BorelHierarchy BanachRealizations
open scoped ZeroAtInfty

section Dilation

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [PolishSpace M]

/-- The contractions by powers of two are equicontinuous at zero. -/
theorem exists_nhds_dyadic (hc : ∀ c : ℝ, Continuous fun x : M ↦ c • x)
    (hx : ∀ x : M, Continuous fun c : ℝ ↦ c • x) {V : Set M} (hV : V ∈ 𝓝 (0 : M)) :
    ∃ V' ∈ 𝓝 (0 : M), ∀ x ∈ V', ∀ m : ℕ, ((2 : ℝ) ^ m)⁻¹ • x ∈ V := by
  obtain ⟨W, hW, hWsub⟩ : ∃ W ∈ 𝓝 (0 : M), ∀ v ∈ W, ∀ w ∈ W, v - w ∈ V := by
    exact exists_nhds_half_neg hV
  obtain ⟨C, hC, hCclosed, hCW⟩ := exists_mem_nhds_isClosed_subset hW
  let F (N : ℕ) : Set M := ⋂ m ≥ N, {x | ((2 : ℝ) ^ m)⁻¹ • x ∈ C}
  have hF (N : ℕ) : IsClosed (F N) :=
    isClosed_biInter fun m _ ↦ hCclosed.preimage (hc ((2 : ℝ) ^ m)⁻¹)
  have hcover : ⋃ N, F N = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    have h0 : Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
      simpa only [inv_pow] using h
    have h1 := ((hx x).tendsto 0).comp h0
    rw [zero_smul] at h1
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.eventually hC)
    exact mem_iUnion.mpr ⟨N, mem_iInter₂.mpr hN⟩
  obtain ⟨N, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed hF hcover
  have hlarge : {x | x₀ + x ∈ interior (F N)} ∈ 𝓝 (0 : M) := by
    refine (isOpen_interior.preimage (continuous_const.add continuous_id)).mem_nhds ?_
    change x₀ + 0 ∈ interior (F N)
    rwa [add_zero]
  have hsmall : (⋂ m ∈ Finset.range N, {x : M | ((2 : ℝ) ^ m)⁻¹ • x ∈ V}) ∈ 𝓝 (0 : M) := by
    refine (Filter.biInter_finset_mem _).mpr fun m _ ↦ (hc ((2 : ℝ) ^ m)⁻¹).continuousAt ?_
    rwa [smul_zero]
  refine ⟨_, inter_mem hlarge hsmall, fun x hxV m ↦ ?_⟩
  rcases lt_or_ge m N with hm | hm
  · exact mem_iInter₂.mp hxV.2 m (Finset.mem_range.mpr hm)
  · have h1 := mem_iInter₂.mp (interior_subset hxV.1) m hm
    have h2 := mem_iInter₂.mp (interior_subset hx₀) m hm
    have h3 := hWsub _ (hCW h1) _ (hCW h2)
    rwa [← smul_sub, add_sub_cancel_left] at h3

end Dilation

section Images

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup M] [Module ℝ M] [TopologicalSpace M] [IsTopologicalAddGroup M]

/-- The closure of the image of a closed ball. -/
def ballClosure (ι : E →ₗ[ℝ] M) (t : ℝ) : Set M := closure (ι '' Metric.closedBall 0 t)

omit [IsTopologicalAddGroup M] in
theorem mem_ballClosure (ι : E →ₗ[ℝ] M) {t : ℝ} {e : E} (h : ‖e‖ ≤ t) : ι e ∈ ballClosure ι t :=
  subset_closure ⟨e, mem_closedBall_zero_iff.mpr h, rfl⟩

omit [IsTopologicalAddGroup M] in
theorem ballClosure_mono (ι : E →ₗ[ℝ] M) {s t : ℝ} (h : s ≤ t) :
    ballClosure ι s ⊆ ballClosure ι t :=
  closure_mono (image_mono (Metric.closedBall_subset_closedBall h))

omit [IsTopologicalAddGroup M] in
theorem smul_mem_ballClosure (ι : E →ₗ[ℝ] M) (hc : ∀ c : ℝ, Continuous fun x : M ↦ c • x)
    {c t : ℝ} (hcpos : 0 ≤ c) {x : M} (h : x ∈ ballClosure ι t) :
    c • x ∈ ballClosure ι (c * t) := by
  refine map_mem_closure (hc c) h ?_
  rintro _ ⟨e, he, rfl⟩
  refine ⟨c • e, ?_, map_smul ι c e⟩
  rw [mem_closedBall_zero_iff] at he ⊢
  rw [norm_smul, Real.norm_of_nonneg hcpos]
  exact mul_le_mul_of_nonneg_left he hcpos

theorem sub_mem_ballClosure (ι : E →ₗ[ℝ] M) {s t : ℝ} {x : M} (h : x ∈ ballClosure ι t) {e : E}
    (he : ‖e‖ ≤ s) : x - ι e ∈ ballClosure ι (t + s) := by
  refine map_mem_closure (f := fun z : M ↦ z - ι e) (continuous_id.sub continuous_const) h ?_
  rintro _ ⟨d, hd, rfl⟩
  refine ⟨d - e, ?_, map_sub ι d e⟩
  rw [mem_closedBall_zero_iff] at hd ⊢
  exact (norm_sub_le d e).trans (add_le_add hd he)

variable [CompleteSpace E]

/-- If the range is a countable union of closed sets, the closure of the image of every ball is
contained in the range. -/
theorem ballClosure_subset_range (ι : E →ₗ[ℝ] M) (hι : Continuous ι)
    (hc : ∀ c : ℝ, Continuous fun x : M ↦ c • x) (hS : IsSigma M 2 (range ι)) (t : ℝ) :
    ballClosure ι t ⊆ range ι := by
  obtain ⟨F, hF, hrange⟩ := isSigma_two_iff_exists_closed.mp hS
  have hcover : ⋃ n, ι ⁻¹' F n = univ := by
    rw [← preimage_iUnion, ← hrange]
    exact eq_univ_of_forall mem_range_self
  obtain ⟨n, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed (fun n ↦ (hF n).preimage hι) hcover
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hsmall : ballClosure ι (ε / 2) ⊆ range ι := by
    have hclosed : IsClosed {y : M | ι x₀ + y ∈ F n} :=
      (hF n).preimage (continuous_const.add continuous_id)
    have hsub : ι '' Metric.closedBall 0 (ε / 2) ⊆ {y : M | ι x₀ + y ∈ F n} := by
      rintro _ ⟨e, he, rfl⟩
      rw [mem_closedBall_zero_iff] at he
      have h1 : x₀ + e ∈ Metric.ball x₀ ε := by
        rw [mem_ball_iff_norm, add_sub_cancel_left]
        linarith
      have h2 : x₀ + e ∈ ι ⁻¹' F n := interior_subset (hball h1)
      change ι (x₀ + e) ∈ F n at h2
      rwa [map_add] at h2
    intro y hy
    have h1 : ι x₀ + y ∈ range ι := by
      rw [hrange]
      exact mem_iUnion.mpr ⟨n, closure_minimal hsub hclosed hy⟩
    obtain ⟨e, he⟩ := h1
    exact ⟨e - x₀, by rw [map_sub, he, add_sub_cancel_left]⟩
  intro y hy
  rcases le_or_gt t 0 with ht | ht
  · exact hsmall (ballClosure_mono ι (ht.trans (half_pos hε).le) hy)
  have hpos : 0 < ε / 2 / t := div_pos (half_pos hε) ht
  have h1 := smul_mem_ballClosure ι hc hpos.le hy
  rw [div_mul_cancel₀ _ ht.ne'] at h1
  obtain ⟨e, he⟩ := hsmall h1
  refine ⟨(ε / 2 / t)⁻¹ • e, ?_⟩
  rw [map_smul, he, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- A proper dense range contains arbitrarily small images of vectors of the ball that are far from
the closure of the image of a smaller ball. -/
theorem exists_small_far [PolishSpace M] (ι : E →ₗ[ℝ] M) (hι : Continuous ι) (hd : DenseRange ι)
    (hc : ∀ c : ℝ, Continuous fun x : M ↦ c • x) (hx : ∀ x : M, Continuous fun c : ℝ ↦ c • x)
    (hS : IsSigma M 2 (range ι)) (hne : range ι ≠ univ) {r : ℝ} (hr : 0 < r) {V : Set M}
    (hV : V ∈ 𝓝 (0 : M)) :
    ∃ e : E, ‖e‖ ≤ r ∧ ι e ∈ V ∧ ι e ∉ ballClosure ι (r / 4) := by
  by_contra! H
  obtain ⟨V₀, hV₀V, hV₀, h0V₀⟩ := mem_nhds_iff.mp hV
  obtain ⟨V', hV', hdyadic⟩ := exists_nhds_dyadic hc hx (hV₀.mem_nhds h0V₀)
  have hstep (z : M) (hz : z ∈ V₀) (hzr : z ∈ ballClosure ι r) : z ∈ ballClosure ι (r / 4) := by
    have h1 : z ∈ closure (V₀ ∩ ι '' Metric.closedBall 0 r) := hV₀.inter_closure ⟨hz, hzr⟩
    refine closure_minimal ?_ isClosed_closure h1
    rintro _ ⟨hv, e, he, rfl⟩
    exact H e (mem_closedBall_zero_iff.mp he) (hV₀V hv)
  have hpow (m : ℕ) : (0 : ℝ) < 2 ^ m := pow_pos two_pos m
  have hdown (e : E) (he : ι e ∈ V') (m : ℕ) (hm : ι e ∈ ballClosure ι (2 ^ m * r)) :
      ι e ∈ ballClosure ι r := by
    induction m with
    | zero => rwa [pow_zero, one_mul] at hm
    | succ m ih =>
      apply ih
      have h1 := smul_mem_ballClosure ι hc (inv_pos.mpr (hpow (m + 1))).le hm
      rw [inv_mul_cancel_left₀ (hpow (m + 1)).ne'] at h1
      have h2 := smul_mem_ballClosure ι hc (hpow (m + 1)).le (hstep _ (hdyadic _ he (m + 1)) h1)
      rw [smul_smul, mul_inv_cancel₀ (hpow (m + 1)).ne', one_smul] at h2
      refine ballClosure_mono ι ?_ h2
      rw [pow_succ]
      have h3 := mul_pos (hpow m) hr
      linarith
  have hV'K : interior V' ⊆ ballClosure ι r := by
    intro z hz
    have h1 : z ∈ closure (interior V' ∩ range ι) :=
      isOpen_interior.inter_closure ⟨hz, hd z⟩
    refine closure_minimal ?_ isClosed_closure h1
    rintro _ ⟨hv, e, rfl⟩
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (‖e‖ / r) (one_lt_two : (1 : ℝ) < 2)
    exact hdown e (interior_subset hv) m (mem_ballClosure ι ((div_le_iff₀ hr).mp hm.le))
  have hnhds : (LinearMap.range ι).toAddSubgroup.carrier ∈ 𝓝 (0 : M) :=
    mem_of_superset (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV'))
      (hV'K.trans (ballClosure_subset_range ι hι hc hS r))
  have hopen : IsOpen ((LinearMap.range ι).toAddSubgroup : Set M) :=
    AddSubgroup.isOpen_of_mem_nhds _ hnhds
  have hclosed : IsClosed (range ι) := AddSubgroup.isClosed_of_isOpen _ hopen
  exact hne (hclosed.closure_eq.symm.trans hd.closure_range)

end Images

section NullSequences

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [AddCommGroup M] [Module ℝ M] [TopologicalSpace M] [IsTopologicalAddGroup M] [PolishSpace M]
  [AddCommGroup N] [Module ℝ N] [TopologicalSpace N] [IsTopologicalAddGroup N] [PolishSpace N]

omit [CompleteSpace E] in
theorem norm_add_single_le (x : C₀(ℕ, E)) (n : ℕ) (e : E) :
    ‖x + c0TargetSingle n e‖ ≤ max ‖x‖ (‖x n‖ + ‖e‖) := by
  refine (BoundedContinuousFunction.norm_le (f := (x + c0TargetSingle n e).toBCF)
    ((norm_nonneg x).trans (le_max_left _ _))).mpr fun j ↦ ?_
  change ‖x j + c0TargetSingle n e j‖ ≤ _
  rw [c0TargetSingle_apply]
  by_cases hj : j = n
  · rw [if_pos hj, hj]
    exact (norm_add_le _ _).trans (le_max_right _ _)
  · rw [if_neg hj, add_zero]
    exact (x.toBCF.norm_coe_le_norm j).trans (le_max_left _ _)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem tendsto_coord (x : C₀(ℕ, E)) : Tendsto (fun n ↦ x n) atTop (𝓝 0) := by
  have h := zero_at_infty x
  rwa [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h

/-- The range of a map on null sequences that is compatible with a proper dense range in every
coordinate is not of additive class three. -/
theorem not_isSigma_three (ι : E →ₗ[ℝ] M) (hι : Continuous ι) (hd : DenseRange ι)
    (hc : ∀ c : ℝ, Continuous fun x : M ↦ c • x) (hx : ∀ x : M, Continuous fun c : ℝ ↦ c • x)
    (hS : IsSigma M 2 (range ι)) (hne : range ι ≠ univ)
    (κ : C₀(ℕ, E) →ₗ[ℝ] N) (hκ : Continuous κ) (π : ℕ → N →ₗ[ℝ] M) (hπ : ∀ n, Continuous (π n))
    (σ : ℕ → M →ₗ[ℝ] N) (hσ : ∀ n, Continuous (σ n)) (hπκ : ∀ n x, π n (κ x) = ι (x n))
    (hσι : ∀ n e, σ n (ι e) = κ (c0TargetSingle n e)) : ¬ IsSigma N 3 (range κ) := by
  intro hS3
  have : MetrizableSpace N := inferInstance
  let : PseudoMetricSpace N := pseudoMetrizableSpacePseudoMetric N
  obtain ⟨D, q, hq, hD⟩ := hS3.exists_iUnion_lowerPi (by norm_num : (1 : Ordinal) < 3)
  have hDG (j : ℕ) : IsGδ (D j) := by
    have hj : q j < (2 : Ordinal) + 1 := by
      simpa only [show (2 : Ordinal) + 1 = 3 by norm_num] using (hq j).2.1
    exact isGδ_of_isPi_two ((hq j).2.2.mono (hq j).1 (Order.lt_add_one_iff.mp hj))
  have hcover : ⋃ j, closure (κ ⁻¹' D j) = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    have h1 : κ x ∈ ⋃ j, D j := hD ▸ mem_range_self x
    obtain ⟨j, hj⟩ := mem_iUnion.mp h1
    exact mem_iUnion.mpr ⟨j, subset_closure hj⟩
  obtain ⟨j, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed (fun _ ↦ isClosed_closure) hcover
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let D' : Set N := {y | κ x₀ + y ∈ D j}
  have hD'G : IsGδ D' := (hDG j).preimage (continuous_const.add continuous_id)
  have hD'sub : D' ⊆ range κ := by
    intro y hy
    have h1 : κ x₀ + y ∈ range κ := by
      rw [hD]
      exact mem_iUnion.mpr ⟨j, hy⟩
    obtain ⟨x, hx⟩ := h1
    exact ⟨x - x₀, by rw [map_sub, hx, add_sub_cancel_left]⟩
  have hD'dense (x : C₀(ℕ, E)) (hx : ‖x‖ < ε) : x ∈ closure (κ ⁻¹' D') := by
    have h1 : x₀ + x ∈ closure (κ ⁻¹' D j) := by
      refine interior_subset (hball ?_)
      rwa [mem_ball_iff_norm, add_sub_cancel_left]
    have h2 := map_mem_closure (f := fun z : C₀(ℕ, E) ↦ z - x₀)
      (continuous_id.sub continuous_const) h1 (t := κ ⁻¹' D') fun z hz ↦ by
        change κ x₀ + κ (z - x₀) ∈ D j
        rw [map_sub, add_sub_cancel]
        exact hz
    simpa only [add_sub_cancel_left] using h2
  let B : Set C₀(ℕ, E) := Metric.ball 0 ε
  let C : Set N := closure (κ '' B)
  let L : Set M := ballClosure ι (ε / 16)
  let W (k : ℕ) : Set N := {y | ∃ n ≥ k, π n y ∉ L}
  have hW (k : ℕ) : IsOpen (W k) := by
    have h1 : W k = ⋃ n ≥ k, π n ⁻¹' Lᶜ := by
      ext y
      simp only [W, mem_iUnion, exists_prop]
      rfl
    rw [h1]
    exact isOpen_biUnion fun n _ ↦ isClosed_closure.isOpen_compl.preimage (hπ n)
  have hDC : C ⊆ closure (C ∩ D') := by
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨x, hxB, rfl⟩
    have h1 : x ∈ closure (B ∩ κ ⁻¹' D') :=
      Metric.isOpen_ball.inter_closure ⟨hxB, hD'dense x (mem_ball_zero_iff.mp hxB)⟩
    exact map_mem_closure hκ h1 fun z hz ↦ ⟨subset_closure ⟨z, hz.1, rfl⟩, hz.2⟩
  have hWC (k : ℕ) : C ⊆ closure (C ∩ W k) := by
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨x, hxB, rfl⟩
    have hxε : ‖x‖ < ε := mem_ball_zero_iff.mp hxB
    rw [mem_closure_iff_nhds]
    intro V hV
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      ((tendsto_coord x).eventually (Metric.closedBall_mem_nhds 0 (by positivity : 0 < ε / 16)))
    let n := max k N₀
    have hn : ‖x n‖ ≤ ε / 16 := mem_closedBall_zero_iff.mp (hN₀ n (le_max_right _ _))
    have hpre : {z : M | κ x + σ n z ∈ V} ∈ 𝓝 (0 : M) := by
      have h1 : Continuous fun z : M ↦ κ x + σ n z := continuous_const.add (hσ n)
      refine h1.continuousAt ?_
      rwa [map_zero, add_zero]
    obtain ⟨e, her, heV, hefar⟩ := exists_small_far ι hι hd hc hx hS hne (half_pos hε) hpre
    have hadd : κ x + σ n (ι e) = κ (x + c0TargetSingle n e) := by rw [hσι, map_add]
    refine ⟨κ (x + c0TargetSingle n e), hadd ▸ heV, subset_closure ⟨_, ?_, rfl⟩,
      n, le_max_left _ _, fun hL ↦ hefar ?_⟩
    · rw [mem_ball_zero_iff]
      refine (norm_add_single_le x n e).trans_lt (max_lt hxε ?_)
      linarith
    · rw [hπκ] at hL
      have h1 : (x + c0TargetSingle n e) n = x n + e := by
        change x n + c0TargetSingle n e n = _
        rw [c0TargetSingle_apply, if_pos rfl]
      rw [h1] at hL
      have h2 := sub_mem_ballClosure ι hL hn
      rw [map_add, add_sub_cancel_left] at h2
      exact ballClosure_mono ι (by linarith) h2
  have hCclosed : IsClosed C := isClosed_closure
  have : PolishSpace C := hCclosed.polishSpace
  have hdense {t : Set N} (ht : C ⊆ closure (C ∩ t)) : Dense ((↑) ⁻¹' t : Set C) := by
    rw [Subtype.dense_iff, Subtype.image_preimage_coe]
    exact ht
  have h1 : Dense (⋂ k, ((↑) ⁻¹' W k : Set C)) := dense_iInter_of_isOpen
    (fun k ↦ (hW k).preimage continuous_subtype_val) fun k ↦ hdense (hWC k)
  have h2 := Dense.inter_of_Gδ (hD'G.preimage (continuous_subtype_val (p := (· ∈ C))))
    (IsGδ.iInter_of_isOpen fun k ↦ (hW k).preimage continuous_subtype_val) (hdense hDC) h1
  have : Nonempty C := ⟨⟨κ 0, subset_closure ⟨0, Metric.mem_ball_self hε, rfl⟩⟩⟩
  obtain ⟨y, hyD, hyW⟩ := h2.nonempty
  obtain ⟨x, hx⟩ := hD'sub hyD
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_coord x).eventually (Metric.closedBall_mem_nhds 0 (by positivity : 0 < ε / 16)))
  obtain ⟨n, hn, hnL⟩ := mem_iInter.mp hyW N₀
  apply hnL
  rw [← hx, hπκ]
  exact mem_ballClosure ι (mem_closedBall_zero_iff.mp (hN₀ n hn))

omit [PolishSpace M] [IsTopologicalAddGroup N] [PolishSpace N] in
/-- A vector that is approximated by the range modulo the closures of the images of all balls is in
the range, if the same holds in every coordinate with uniform control. -/
theorem mem_range_of_approx (ι : E →ₗ[ℝ] M) (hι : Continuous ι) (hinj : Function.Injective ι)
    (hc : ∀ c : ℝ, Continuous fun x : M ↦ c • x) (hS : IsSigma M 2 (range ι))
    {δ : ℝ} (hδ : 0 < δ) (hbound : ∀ e, ι e ∈ ballClosure ι δ → ‖e‖ ≤ 1)
    (κ : C₀(ℕ, E) →ₗ[ℝ] N) (π : ℕ → N →ₗ[ℝ] M) (hπ : ∀ n, Continuous (π n))
    (hπκ : ∀ n x, π n (κ x) = ι (x n)) (hsep : ∀ y z, (∀ n, π n y = π n z) → y = z) {y : N}
    (hy : ∀ t > 0, ∃ x, y - κ x ∈ ballClosure κ t) : y ∈ range κ := by
  have hcoord {t : ℝ} {x : C₀(ℕ, E)} (h : y - κ x ∈ ballClosure κ t) (n : ℕ) :
      π n y - ι (x n) ∈ ballClosure ι t := by
    have h1 : π n (y - κ x) ∈ ballClosure ι t := by
      refine map_mem_closure (hπ n) h ?_
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨z n, ?_, (hπκ n z).symm⟩
      rw [mem_closedBall_zero_iff] at hz ⊢
      exact (z.toBCF.norm_coe_le_norm n).trans hz
    rwa [map_sub, hπκ] at h1
  have hbound' {t : ℝ} (ht : 0 < t) {e : E} (he : ι e ∈ ballClosure ι t) : ‖e‖ ≤ t / δ := by
    have hpos : 0 < δ / t := div_pos hδ ht
    have h1 := smul_mem_ballClosure ι hc hpos.le he
    rw [div_mul_cancel₀ _ ht.ne', ← map_smul] at h1
    have h2 := hbound _ h1
    rw [norm_smul, Real.norm_of_nonneg hpos.le, div_mul_eq_mul_div, div_le_one ht] at h2
    rw [le_div_iff₀ hδ, mul_comm]
    exact h2
  have hex (n : ℕ) : ∃ e, ι e = π n y := by
    obtain ⟨x, hx⟩ := hy 1 one_pos
    obtain ⟨e, he⟩ := ballClosure_subset_range ι hι hc hS 1 (hcoord hx n)
    exact ⟨e + x n, by rw [map_add, he, sub_add_cancel]⟩
  choose u hu using hex
  have hlim : Tendsto u atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht : 0 < δ * (ε / 2) := by positivity
    obtain ⟨x, hx⟩ := hy _ ht
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_coord x) (ε / 2) (half_pos hε)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have h1 := hcoord hx n
    rw [← hu, ← map_sub] at h1
    have h2 := hbound' ht h1
    rw [mul_div_cancel_left₀ _ hδ.ne'] at h2
    have h3 := hN₀ n hn
    rw [dist_zero_right] at h3 ⊢
    have h4 := norm_add_le (u n - x n) (x n)
    rw [sub_add_cancel] at h4
    linarith
  let v : C₀(ℕ, E) :=
    { toFun := u
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
        exact hlim }
  exact ⟨v, hsep _ _ fun n ↦ (hπκ n v).trans (hu n)⟩

end NullSequences

end Papers.ComplexityPolishSubgroups20261115.C0Sum

#print axioms Papers.ComplexityPolishSubgroups20261115.C0Sum.not_isSigma_three
