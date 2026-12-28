module

public import Papers.PedersenFellMooreRanks.Helpers.MooreConjugacyCounting

/-!
# Conjugacy classes in Moore groups

Let G be a locally compact group whose irreducible unitary representations have finite dimension.
The traces of these representations are used to show that G has a compact neighbourhood of 1 that is
invariant under conjugation, and that there are numbers r and L and a compact set K₀ such that among
any r elements of G there are two different ones, x and y, for which no L + 1 conjugates of x⁻¹y are
pairwise separated by K₀. In particular the elements with relatively compact conjugacy class form an
open subgroup of finite index.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open Set Filter Topology
open scoped InnerProductSpace CStarAlgebra Pointwise

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Let [G be a locally compact group whose irreducible unitary representations have finite
dimension](hyp:hMoore) and let [λ be a unitary representation of G on a nonzero space](hyp:lam).
[There are a number n > 0 and a matrix (b_ij) of size n over the group C*-algebra with the following
property. For every θ > 0 there is a nonzero vector ξ in the space of λ at which the operators E(g)
= ∑ λ(b_ij)λ(g)λ(b_ij)* are, up to an error θ, constant on conjugacy classes and equal to the
multiplication by n for g = 1, and among n² + 1 elements of G there are two different ones, x and y,
such that ‖E(x⁻¹y)ξ‖ ≥ ‖ξ‖/(4n(n² + 1))](goal). -/
theorem exists_trace_frame (hMoore : IsMooreGroup G) (lam : GroupUnitaryRepresentation G)
    [Nontrivial lam.H] :
    ∃ n : ℕ, 0 < n ∧ ∃ b : Fin n × Fin n → FullGroupCStarAlgebra G, ∀ θ : ℝ, 0 < θ →
      ∃ ξ : lam.H, ξ ≠ 0 ∧
        (∀ g k, ‖traceOperator b (k * g * k⁻¹) lam ξ - traceOperator b g lam ξ‖ ≤ θ * ‖ξ‖) ∧
        ‖traceOperator b 1 lam ξ - (n : ℂ) • ξ‖ ≤ θ * ‖ξ‖ ∧
        ∀ s : Finset G, s.card = n ^ 2 + 1 → ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧
          ‖ξ‖ / (4 * n * (n ^ 2 + 1)) ≤ ‖traceOperator b (x⁻¹ * y) lam ξ‖ := by
  classical
  obtain ⟨π₀, -, hframe⟩ := exists_group_frame hMoore lam
  have hfd₀ : FiniteDimensional ℂ π₀.1.H := hMoore π₀
  have hnt₀ : Nontrivial π₀.1.H := π₀.2.1
  let n := Module.finrank ℂ π₀.1.H
  have hn0 : 0 < n := Module.finrank_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  let u : OrthonormalBasis (Fin n) ℂ π₀.1.H := stdOrthonormalBasis ℂ π₀.1.H
  choose b hb using fun p : Fin n × Fin n ↦
    integratedForm_surjective π₀ (InnerProductSpace.rankOne ℂ (u p.1) (u p.2))
  have hb' (p) (v) : integratedForm G π₀.1 (b p) v = ⟪u p.2, v⟫_ℂ • u p.1 := by
    rw [hb]
    rfl
  refine ⟨n, hn0, b, fun θ hθ ↦ ?_⟩
  let θ' : ℝ := min (θ / 2) (1 / (2 * n))
  have hθ' : 0 < θ' := by positivity
  have hθ1 : θ' ≤ θ / 2 := min_le_left _ _
  have hθ2 : θ' ≤ 1 / (2 * n) := min_le_right _ _
  let M : ℝ := ∑ p, (‖b p‖ + 1)
  have hM : 0 < M := Finset.sum_pos (fun p _ ↦ by positivity)
    ⟨(⟨0, hn0⟩, ⟨0, hn0⟩), Finset.mem_univ _⟩
  obtain ⟨a, ha, h1⟩ := hframe ∅ isCompact_empty
    (Finset.univ.image b ∪ Finset.univ.image fun p ↦ star (b p)) (θ' / M) (by positivity)
  -- The representations σ considered below.
  let P (σ : GroupIrreducibleRepresentation G) : Prop :=
    KernelLE lam σ.1 ∧ integratedForm G σ.1 a ≠ 0
  have hgood (σ) (hσ : P σ) : FiniteDimensional ℂ σ.1.H ∧ Module.finrank ℂ σ.1.H = n ∧
      ∀ g w, ‖traceOperator b g σ.1 w - opTrace σ.1 g • w‖ ≤ θ' * ‖w‖ := by
    obtain ⟨U, hU, -⟩ := h1 σ hσ.1 hσ.2
    refine ⟨hMoore σ, U.toLinearEquiv.finrank_eq.symm, fun g w ↦ ?_⟩
    refine (norm_traceOperator_sub_le b u hb' U (fun p v ↦ hU _ (by simp) v)
      (fun p v ↦ hU _ (by simp) v) g w).trans_eq ?_
    change θ' / M * M * ‖w‖ = _
    rw [div_mul_cancel₀ _ hM.ne']
  obtain ⟨f, hf⟩ : ∃ f, integratedForm G lam a f ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (ContinuousLinearMap.ext h)
  have hE (g : G) := isGroupMultiplier_traceOperator b g
  refine ⟨integratedForm G lam a f, hf, fun g k ↦ ?_, ?_, fun s hs ↦ ?_⟩
  · refine norm_multiplier_le lam a (m := fun σ ↦ traceOperator b (k * g * k⁻¹) σ -
      traceOperator b g σ) (m' := fun _ ↦ 1) ((hE _).sub (hE _)) .one hθ.le
      (fun σ hσ hσa w ↦ ?_) f
    obtain ⟨-, -, h2⟩ := hgood σ ⟨hσ, hσa⟩
    have h3 := h2 (k * g * k⁻¹) w
    have h4 := h2 g w
    rw [opTrace_conj] at h3
    have h5 : (traceOperator b (k * g * k⁻¹) σ.1 - traceOperator b g σ.1) w =
        (traceOperator b (k * g * k⁻¹) σ.1 w - opTrace σ.1 g • w) -
          (traceOperator b g σ.1 w - opTrace σ.1 g • w) := by
      rw [sub_apply]
      abel
    rw [h5, one_apply_eq_self]
    refine (norm_sub_le _ _).trans ((add_le_add h3 h4).trans ?_)
    have := norm_nonneg w
    nlinarith
  · refine norm_multiplier_le lam a (m := fun σ ↦ traceOperator b 1 σ - (n : ℂ) • 1)
      (m' := fun _ ↦ 1) ((hE _).sub (IsGroupMultiplier.one.smul _)) .one hθ.le
      (fun σ hσ hσa w ↦ ?_) f
    obtain ⟨hfd, hdim, h2⟩ := hgood σ ⟨hσ, hσa⟩
    have h3 := h2 1 w
    rw [opTrace_one, hdim] at h3
    refine le_trans h3 ?_
    rw [one_apply_eq_self]
    have := norm_nonneg w
    nlinarith
  · set ξ := integratedForm G lam a f with hξ
    let m (p : s × s) (σ : GroupUnitaryRepresentation G) : σ.H →L[ℂ] σ.H :=
      if p.1 = p.2 then 0 else traceOperator b (p.1.1⁻¹ * p.2.1) σ
    have hm (p : s × s) : IsGroupMultiplier (m p) := by
      by_cases h : p.1 = p.2
      · simp only [m, h, if_true]
        exact .zero
      · simp only [m, h, if_false]
        exact hE _
    have h2 := sum_norm_sq_multiplier_le lam a
      (m := fun _ : Unit ↦ fun σ ↦ ((1 / (2 * n) : ℝ) : ℂ) • 1) (m' := m)
      (fun _ ↦ IsGroupMultiplier.one.smul _) hm (fun σ hσ hσa w ↦ by
        obtain ⟨hfd, hdim, h2⟩ := hgood σ ⟨hσ, hσa⟩
        have : Nontrivial σ.1.H := σ.2.1
        obtain ⟨i, j, hij, h3⟩ := exists_one_div_le_norm_trace (E := σ.1.H) (ι := s)
          (by rw [Fintype.card_coe, hs, hdim]) (fun x ↦ (σ.1.op x.1).toLinearMap)
          (fun x ↦ (σ.1.op x.1⁻¹).toLinearMap)
          (fun x ↦ LinearMap.ext fun v ↦ op_inv_op_apply σ.1 x.1 v)
        have h4 : (σ.1.op i.1⁻¹).toLinearMap * (σ.1.op j.1).toLinearMap =
            (σ.1.op (i.1⁻¹ * j.1)).toLinearMap := by
          rw [σ.1.map_mul]
          rfl
        rw [h4, hdim] at h3
        change _ ≤ ‖opTrace σ.1 (i.1⁻¹ * j.1)‖ at h3
        have h5 := h2 (i.1⁻¹ * j.1) w
        have h6 : 1 / (2 * n : ℝ) * ‖w‖ ≤ ‖m (i, j) σ.1 w‖ := by
          simp only [m, hij, if_false]
          have h7 := norm_sub_norm_le (opTrace σ.1 (i.1⁻¹ * j.1) • w)
            (traceOperator b (i.1⁻¹ * j.1) σ.1 w)
          rw [norm_sub_rev, norm_smul] at h7
          have h8 : 1 / (n : ℝ) = 1 / (2 * n) + 1 / (2 * n) := by field_simp; norm_num
          have h9 := norm_nonneg w
          have h10 := mul_le_mul_of_nonneg_right h3 h9
          have h11 := mul_le_mul_of_nonneg_right hθ2 h9
          rw [h8, add_mul] at h10
          linarith
        rw [Finset.univ_unique, Finset.sum_singleton]
        refine le_trans ?_ (Finset.single_le_sum (f := fun p ↦ ‖m p σ.1 w‖ ^ 2)
          (fun p _ ↦ by positivity) (Finset.mem_univ (i, j)))
        refine pow_le_pow_left₀ (norm_nonneg _) (le_trans (le_of_eq ?_) h6) 2
        rw [smul_apply, one_apply_eq_self, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]) f
    rw [← hξ, Finset.univ_unique, Finset.sum_singleton, smul_apply, one_apply_eq_self, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
    by_contra hcon
    push Not at hcon
    have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hf
    have h3 (p : s × s) : ‖m p lam ξ‖ ^ 2 ≤ (‖ξ‖ / (4 * n * (n ^ 2 + 1))) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      by_cases h : p.1 = p.2
      · simp only [m, h, if_true, zero_apply, norm_zero]
        positivity
      · simp only [m, h, if_false]
        exact (hcon _ p.1.2 _ p.2.2 fun h' ↦ h (Subtype.ext h')).le
    have h4 := h2.trans (Finset.sum_le_card_nsmul _ _ _ fun p _ ↦ h3 p)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, hs, nsmul_eq_mul] at h4
    have h5 : ((((n ^ 2 + 1) * (n ^ 2 + 1) : ℕ) : ℝ)) * (‖ξ‖ / (4 * n * (n ^ 2 + 1))) ^ 2 =
        (1 / (2 * n) * ‖ξ‖) ^ 2 / 4 := by
      push_cast
      field_simp
      norm_num
    rw [h5] at h4
    have h6 : 0 < (1 / (2 * n) * ‖ξ‖) ^ 2 := by positivity
    linarith

/-- For [a matrix (b_ij) of elements of the group C*-algebra](hyp:b), [a nonzero vector ξ of the
space of the regular representation λ](hyp:hξ) [at which the operators E(g) = ∑ λ(b_ij)λ(g)λ(b_ij)*
are constant on conjugacy classes up to an error θ](hyp:hconj): [there are a compact set K₀ and a
number L such that ‖E(a⁻¹)ξ‖ ≤ 2θ‖ξ‖ for every a that has L + 1 conjugates pairwise separated by
K₀](goal). -/
theorem exists_isCompact_norm_traceOperator_le {ι : Type*} [Fintype ι]
    (b : ι × ι → FullGroupCStarAlgebra G) {θ : ℝ} (hθ : 0 < θ) {ξ : (regularRepresentation G).H}
    (hξ : ξ ≠ 0) (hconj : ∀ g k, ‖traceOperator b (k * g * k⁻¹) (regularRepresentation G) ξ -
      traceOperator b g (regularRepresentation G) ξ‖ ≤ θ * ‖ξ‖) :
    ∃ (K₀ : Set G) (L : ℕ), IsCompact K₀ ∧ ∀ (a : G) (t : Finset G), t.card = L + 1 →
      SeparatesConjugates K₀ a t →
        ‖traceOperator b a⁻¹ (regularRepresentation G) ξ‖ ≤ 2 * θ * ‖ξ‖ := by
  classical
  let lam := regularRepresentation G
  let η (p : ι × ι) : lam.H := integratedForm G lam (star (b p)) ξ
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let B : ℝ := ∑ p, (‖b p‖ + 1)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun p _ ↦ by positivity
  have hB (p) : ‖b p‖ ≤ B := (by linarith : ‖b p‖ ≤ ‖b p‖ + 1).trans
    (Finset.single_le_sum (f := fun p ↦ ‖b p‖ + 1) (fun p _ ↦ by positivity) (Finset.mem_univ p))
  let κ : ℝ := θ / (Fintype.card (ι × ι) * B + 1)
  have hκ : 0 < κ := by positivity
  have hκθ : Fintype.card (ι × ι) * B * κ ≤ θ := by
    have h1 : (Fintype.card (ι × ι) * B + 1) * κ = θ := by
      simp only [κ]
      field_simp
    nlinarith
  let δ : ℝ := (κ * ‖ξ‖) ^ 2 / 2
  have hδ : 0 < δ := by positivity
  choose Q hQ hQδ using fun p ↦ exists_isCompact_regular_coefficient_lt (η p) (η p) hδ
  obtain ⟨L, hL⟩ := exists_nat_ge (2 * B ^ 2 / κ ^ 2)
  refine ⟨⋃ p, Q p, L, isCompact_iUnion hQ, fun a t ht hsep ↦ ?_⟩
  have htR : (t.card : ℝ) = L + 1 := by
    rw [ht]
    push_cast
    rfl
  have ht0 : (0 : ℝ) < t.card := by rw [htR]; positivity
  have hBt : B ^ 2 ≤ t.card * κ ^ 2 / 2 := by
    have h1 : 2 * B ^ 2 ≤ L * κ ^ 2 := (div_le_iff₀ (by positivity)).mp hL
    rw [htR]
    nlinarith [sq_nonneg κ]
  have hη (p) : ‖η p‖ ≤ B * ‖ξ‖ := (norm_integratedForm_apply_le _ _ _).trans
    (mul_le_mul_of_nonneg_right (by rw [norm_star]; exact hB p) hξ0.le)
  -- The sum of the translates of the vectors η is short.
  have h1 (p) : ‖∑ c ∈ t, lam.op (c * a * c⁻¹)⁻¹ (η p)‖ ≤ t.card * κ * ‖ξ‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    refine (norm_sum_op_inv_sq_le lam (η p) t (fun c ↦ c * a * c⁻¹) hδ.le
      fun c hc d hd hcd ↦ ?_).trans ?_
    · exact (hQδ p _ fun h ↦ hsep c hc d hd hcd (mem_iUnion.mpr ⟨p, h⟩)).le
    · have h2 : ‖η p‖ ^ 2 ≤ t.card * κ ^ 2 / 2 * ‖ξ‖ ^ 2 := by
        refine (pow_le_pow_left₀ (norm_nonneg _) (hη p) 2).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hBt (by positivity)
      calc (t.card : ℝ) * ‖η p‖ ^ 2 + (t.card : ℝ) ^ 2 * δ
          ≤ t.card * (t.card * κ ^ 2 / 2 * ‖ξ‖ ^ 2) + (t.card : ℝ) ^ 2 * δ := by gcongr
        _ = (t.card * κ * ‖ξ‖) ^ 2 := by simp only [δ]; ring
  have h2 : ‖∑ c ∈ t, traceOperator b (c * a * c⁻¹)⁻¹ lam ξ‖ ≤ t.card * (θ * ‖ξ‖) := by
    have h3 : ∑ c ∈ t, traceOperator b (c * a * c⁻¹)⁻¹ lam ξ =
        ∑ p, integratedForm G lam (b p) (∑ c ∈ t, lam.op (c * a * c⁻¹)⁻¹ (η p)) := by
      simp only [traceOperator_apply, map_sum]
      exact Finset.sum_comm
    rw [h3]
    calc _ ≤ ∑ p : ι × ι, B * (t.card * κ * ‖ξ‖) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦
            (norm_integratedForm_apply_le _ _ _).trans
              (mul_le_mul (hB p) (h1 p) (norm_nonneg _) hB0))
      _ = Fintype.card (ι × ι) * B * κ * (t.card * ‖ξ‖) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      _ ≤ θ * (t.card * ‖ξ‖) := mul_le_mul_of_nonneg_right hκθ (by positivity)
      _ = t.card * (θ * ‖ξ‖) := by ring
  have h3 : ‖∑ c ∈ t, (traceOperator b (c * a * c⁻¹)⁻¹ lam ξ - traceOperator b a⁻¹ lam ξ)‖ ≤
      t.card * (θ * ‖ξ‖) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (θ * ‖ξ‖) fun c _ ↦ ?_).trans_eq
      (nsmul_eq_mul _ _))
    have h4 : (c * a * c⁻¹)⁻¹ = c * a⁻¹ * c⁻¹ := by group
    rw [h4]
    exact hconj a⁻¹ c
  have h4 : (t.card : ℂ) • traceOperator b a⁻¹ lam ξ =
      ∑ c ∈ t, traceOperator b (c * a * c⁻¹)⁻¹ lam ξ -
        ∑ c ∈ t, (traceOperator b (c * a * c⁻¹)⁻¹ lam ξ - traceOperator b a⁻¹ lam ξ) := by
    rw [Finset.sum_sub_distrib, sub_sub_cancel, Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have h5 : (t.card : ℝ) * ‖traceOperator b a⁻¹ lam ξ‖ ≤ t.card * (2 * θ * ‖ξ‖) := by
    have h6 := congrArg norm h4
    rw [norm_smul, Complex.norm_natCast] at h6
    rw [h6]
    refine (norm_sub_le _ _).trans ((add_le_add h2 h3).trans_eq ?_)
    ring
  exact le_of_mul_le_mul_left h5 ht0

/-- Let [G be a locally compact group whose irreducible unitary representations have finite
dimension](hyp:hMoore). [There are a compact set K₀ and numbers r and L such that among any r
elements of G there are two different ones, x and y, for which no L + 1 conjugates of x⁻¹y are
pairwise separated by K₀](goal). -/
theorem exists_isCompact_not_separatesConjugates (hMoore : IsMooreGroup G) :
    ∃ (K₀ : Set G) (r L : ℕ), IsCompact K₀ ∧ ∀ s : Finset G, s.card = r → ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧
      ∀ t : Finset G, t.card = L + 1 → ¬ SeparatesConjugates K₀ (x⁻¹ * y) t := by
  obtain ⟨n, hn, b, h1⟩ := exists_trace_frame hMoore (regularRepresentation G)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨ξ, hξ, hconj, -, hpair⟩ := h1 (1 / (4 * n * (n ^ 2 + 1)) / 4) (by positivity)
  obtain ⟨K₀, L, hK₀, h2⟩ := exists_isCompact_norm_traceOperator_le b
    (show 0 < 1 / (4 * n * ((n : ℝ) ^ 2 + 1)) / 4 by positivity) hξ hconj
  refine ⟨K₀, n ^ 2 + 1, L, hK₀, fun s hs ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hxy, h3⟩ := hpair s hs
  refine ⟨y, hy, x, hx, hxy.symm, fun t ht hsep ↦ ?_⟩
  have h4 := h2 _ t ht hsep
  have h5 : (y⁻¹ * x)⁻¹ = x⁻¹ * y := by group
  rw [h5] at h4
  have h6 := h3.trans h4
  have h7 : 0 < ‖ξ‖ / (4 * n * (n ^ 2 + 1)) := div_pos (norm_pos_iff.mpr hξ) (by positivity)
  have h8 : 2 * (1 / (4 * n * ((n : ℝ) ^ 2 + 1)) / 4) * ‖ξ‖ =
      ‖ξ‖ / (4 * n * (n ^ 2 + 1)) / 2 := by ring
  rw [h8] at h6
  linarith

/-- [A locally compact group whose irreducible unitary representations have finite
dimension](hyp:hMoore) [has a relatively compact neighbourhood of 1 that is invariant under
conjugation](goal). -/
theorem exists_isBoundedInvariantNhd_of_isMoore (hMoore : IsMooreGroup G) :
    ∃ U : Set G, IsBoundedInvariantNhd U := by
  classical
  obtain ⟨n, hn, b, h1⟩ := exists_trace_frame hMoore (regularRepresentation G)
  obtain ⟨ξ, hξ, hconj, hone, -⟩ := h1 (1 / 8) (by positivity)
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let lam := regularRepresentation G
  let η (p : Fin n × Fin n) : lam.H := integratedForm G lam (star (b p)) ξ
  let φ (g : G) : ℂ := ⟪traceOperator b g lam ξ, ξ⟫_ℂ
  have hφ (g) : φ g = ∑ p, ⟪lam.op g (η p), η p⟫_ℂ := inner_traceOperator b g lam ξ
  have hφc : Continuous φ := by
    rw [show φ = fun g ↦ ∑ p, ⟪lam.op g (η p), η p⟫_ℂ from funext hφ]
    exact continuous_finsetSum _ fun p _ ↦
      (lam.stronglyContinuous (η p)).inner continuous_const
  have hφconj (g k) : ‖φ (k * g * k⁻¹) - φ g‖ ≤ 1 / 8 * ‖ξ‖ ^ 2 := by
    simp only [φ]
    rw [← inner_sub_left]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hconj g k) hξ0.le
  have hφ1 : 7 / 8 * ‖ξ‖ ^ 2 ≤ ‖φ 1‖ := by
    have h2 : φ 1 = ⟪traceOperator b 1 lam ξ - (n : ℂ) • ξ, ξ⟫_ℂ + n * ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_natCast]
      simp only [φ, Complex.coe_algebraMap]
      push_cast
      ring
    have h3 : ‖⟪traceOperator b 1 lam ξ - (n : ℂ) • ξ, ξ⟫_ℂ‖ ≤ 1 / 8 * ‖ξ‖ ^ 2 := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hone hξ0.le
    have h4 : ‖(n : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)‖ = n * ‖ξ‖ ^ 2 := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h5 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h6 := norm_sub_le (φ 1) (⟪traceOperator b 1 lam ξ - (n : ℂ) • ξ, ξ⟫_ℂ)
    have h7 : φ 1 - ⟪traceOperator b 1 lam ξ - (n : ℂ) • ξ, ξ⟫_ℂ = n * ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [h2]
      ring
    rw [h7, h4] at h6
    have h8 : ‖ξ‖ ^ 2 ≤ n * ‖ξ‖ ^ 2 := le_mul_of_one_le_left (by positivity) h5
    linarith
  let S : Set G := {g | ∀ k, 1 / 2 * ‖ξ‖ ^ 2 ≤ ‖φ (k * g * k⁻¹)‖}
  have hSnhds : S ∈ 𝓝 (1 : G) := by
    have h2 : ∀ᶠ g in 𝓝 (1 : G), 3 / 4 * ‖ξ‖ ^ 2 < ‖φ g‖ :=
      (hφc.norm.tendsto 1).eventually (lt_mem_nhds (by nlinarith [pow_pos hξ0 2]))
    filter_upwards [h2] with g hg k
    have h3 := norm_sub_norm_le (φ g) (φ (k * g * k⁻¹))
    rw [norm_sub_rev] at h3
    have h4 := hφconj g k
    nlinarith [pow_pos hξ0 2]
  have hScompact : IsCompact (closure S) := by
    choose Q hQ hQδ using fun p ↦ exists_isCompact_regular_coefficient_lt (η p) (η p)
      (show 0 < 1 / 2 * ‖ξ‖ ^ 2 / (n * n) by positivity)
    have hQ' := isCompact_iUnion hQ
    refine hQ'.of_isClosed_subset isClosed_closure (closure_minimal (fun g hg ↦ ?_) hQ'.isClosed)
    by_contra hgQ
    have h2 := hg 1
    rw [one_mul, inv_one, mul_one, hφ] at h2
    refine absurd h2 (not_le.mpr ?_)
    refine (norm_sum_le _ _).trans_lt ?_
    calc ∑ p, ‖⟪lam.op g (η p), η p⟫_ℂ‖
        < ∑ _p : Fin n × Fin n, 1 / 2 * ‖ξ‖ ^ 2 / (n * n) :=
          Finset.sum_lt_sum_of_nonempty ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩ fun p _ ↦
            hQδ p g fun h ↦ hgQ (mem_iUnion.mpr ⟨p, h⟩)
      _ = 1 / 2 * ‖ξ‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
  have hSconj (g x) (hx : x ∈ S) : g * x * g⁻¹ ∈ S := fun k ↦ by
    have h2 : k * (g * x * g⁻¹) * k⁻¹ = k * g * x * (k * g)⁻¹ := by group
    rw [h2]
    exact hx _
  refine ⟨S ∩ S⁻¹, hScompact.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left),
    Filter.inter_mem hSnhds (inv_mem_nhds_one G hSnhds), fun x hx ↦ ⟨hx.2, ?_⟩,
    fun g x hx ↦ ⟨hSconj g x hx.1, ?_⟩⟩
  · rw [Set.mem_inv, inv_inv]
    exact hx.1
  · have h2 : (g * x * g⁻¹)⁻¹ = g * x⁻¹ * g⁻¹ := by group
    rw [Set.mem_inv, h2]
    exact hSconj g _ hx.2

end Papers.PedersenFellMooreRanks
