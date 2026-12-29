module

public import Toolkit.Staging.GlimmTower.FlatCutoff

/-!
# The two steps of Glimm's construction

Let ρ be an irreducible representation without nonzero compact operators in its range, and let c be
an element which acts as a unit on an element y with ρ(y) ≠ 0. The first step gives a contraction v
under c and an element c' under c of the same kind with v*v c' = c' and c' v c' = 0. The second step
gives an element c' under c of the same kind such that c' x c' is close to a multiple of c'c' for
the elements x of a given finite set. -/

@[expose] public section

namespace Toolkit.Staging.GlimmTower

open Toolkit.Foundations.Operator Toolkit.Foundations.Operator.Nuclearity
open scoped InnerProductSpace

universe u v

variable {A : Type u} [CStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}

/-- [If c acts as a unit on an element which is not zero in the representation](hyp:hc), then [there
are such elements d and g, both under c, with d g = g = g d](goal), and g is positive. -/
lemma Supports.exists_under {c : A} (hc : IsSelfAdjoint c) (h : Supports ρ c) :
    ∃ d, IsSelfAdjoint d ∧ ‖d‖ ≤ 1 ∧ Under c d ∧ Supports ρ d := by
  obtain ⟨y, hy, hy0⟩ := h
  have hk : IsPos (star y * y) := isPos_star_mul_self y
  have hk0 : 0 < ‖ρ (star y * y)‖ := by
    rw [map_mul, map_star, CStarRing.norm_star_mul_self]
    have := norm_pos_iff.mpr hy0
    positivity
  exact ⟨flat (‖ρ (star y * y)‖ / 2) (star y * y), isSelfAdjoint_flat _ _,
    norm_flat_le (half_pos hk0) hk, ((hy.star hc).mul hy).flat (half_pos hk0) hk.1,
    supports_flat (half_pos hk0) hk (half_lt_self hk0)⟩

/-- [For an irreducible representation](hyp:hρ), [nonzero operators S and T](hyp:hS,hT) and [an
element which is not zero](hyp:hj), some product [S ρ(j y) T is not zero](goal). -/
lemma exists_mul_mul_ne_zero (hρ : IsIrreducibleAction ρ) {S T : H →L[ℂ] H} (hS : S ≠ 0)
    (hT : T ≠ 0) : ∃ y, S * ρ y * T ≠ 0 := by
  by_contra! h
  obtain ⟨η, hη⟩ : ∃ η, T η ≠ 0 := by
    by_contra! h1
    exact hT (ContinuousLinearMap.ext h1)
  apply hS
  ext w
  obtain ⟨a, ha⟩ := hρ.exists_apply_eq hη w
  have h1 := congrArg (fun F : H →L[ℂ] H ↦ F η) (h a)
  simp only [mul_apply_eq_comp, zero_apply] at h1
  rw [zero_apply, ← ha, h1]

/-- Let [m be positive](hyp:hm). If [⟨ξ, ρ(m)ξ⟩ = 0](hyp:h), then [ρ(m)ξ = 0](goal). -/
lemma apply_eq_zero_of_inner_eq_zero {m : A} (hm : IsPos m) {ξ : H} (h : ⟪ξ, ρ m ξ⟫_ℂ = 0) :
    ρ m ξ = 0 := by
  let s : A := cfc Real.sqrt m
  have hs : star s = s := (cfc_predicate _ _ : IsSelfAdjoint (cfc Real.sqrt m)).star_eq
  have h1 : m = star s * s := by
    have h2 := Real.continuous_sqrt.continuousOn (s := spectrum ℝ m)
    rw [hs]
    change m = cfc Real.sqrt m * cfc Real.sqrt m
    rw [← cfc_mul Real.sqrt Real.sqrt m]
    conv_lhs => rw [← cfc_id' ℝ m hm.1]
    exact cfc_congr fun t ht ↦ (Real.mul_self_sqrt (hm.2 t ht)).symm
  have h2 : ρ s ξ = 0 := by
    rw [h1, map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right] at h
    exact inner_self_eq_zero.mp h
  rw [h1, map_mul, mul_apply_eq_comp, h2, map_zero]

/-- Let [b be self-adjoint and under c](hyp:hb,hbc). If [ρ(b)ξ ≠ 0](hyp:h0) and [⟨ξ, ρ(b)ξ⟩ =
0](hyp:h), then [there are elements p and q under c with p q = 0 which are not zero in the
representation](goal). -/
lemma exists_orthogonal {c b : A} (hb : IsSelfAdjoint b) (hbc : Under c b) {ξ : H}
    (h0 : ρ b ξ ≠ 0) (h : ⟪ξ, ρ b ξ⟫_ℂ = 0) :
    ∃ p q, Under c p ∧ Under c q ∧ p * q = 0 ∧ ρ p ≠ 0 ∧ ρ q ≠ 0 := by
  let P : A := cfc (fun t : ℝ ↦ max t 0) b
  let N : A := cfc (fun t : ℝ ↦ max (-t) 0) b
  have hPc : ContinuousOn (fun t : ℝ ↦ max t 0) (spectrum ℝ b) := by fun_prop
  have hNc : ContinuousOn (fun t : ℝ ↦ max (-t) 0) (spectrum ℝ b) := by fun_prop
  have hP : IsPos P := isPos_cfc (fun _ ↦ le_max_right _ _) (by fun_prop) hb
  have hN : IsPos N := isPos_cfc (fun _ ↦ le_max_right _ _) (by fun_prop) hb
  have hbPN : b = P - N := by
    conv_lhs => rw [← cfc_id' ℝ b hb]
    rw [← cfc_sub (fun t : ℝ ↦ max t 0) (fun t : ℝ ↦ max (-t) 0) b]
    refine cfc_congr fun t _ ↦ ?_
    rcases le_total t 0 with h1 | h1
    · simp only [max_eq_right h1, max_eq_left (neg_nonneg.mpr h1)]; ring
    · simp only [max_eq_left h1, max_eq_right (neg_nonpos.mpr h1)]; ring
  have hPN : P * N = 0 := by
    rw [← cfc_mul (fun t : ℝ ↦ max t 0) (fun t : ℝ ↦ max (-t) 0) b]
    have h1 : cfc (fun t : ℝ ↦ max t 0 * max (-t) 0) b = cfc (fun _ : ℝ ↦ (0 : ℝ)) b := by
      refine cfc_congr fun t _ ↦ ?_
      rcases le_total t 0 with h1 | h1
      · simp only [max_eq_right h1, zero_mul]
      · simp only [max_eq_right (neg_nonpos.mpr h1), mul_zero]
    rw [h1, cfc_const_zero]
  have hNP : N * P = 0 := by
    have h1 := congrArg star hPN
    rwa [star_mul, hP.1.star_eq, hN.1.star_eq, star_zero] at h1
  have hbP : b * P = P * P := by rw [hbPN, sub_mul, hNP, sub_zero]
  have hPb : P * b = P * P := by rw [hbPN, mul_sub, hPN, sub_zero]
  have hbN : b * N = -(N * N) := by rw [hbPN, sub_mul, hPN, zero_sub]
  have hNb : N * b = -(N * N) := by rw [hbPN, mul_sub, hNP, zero_sub]
  have hsq {m : A} (hm : IsSelfAdjoint m) (h1 : ρ (m * m) = 0) : ρ m = 0 := by
    have h2 : star (ρ m) * ρ m = 0 := by rw [(hm.map ρ).star_eq, ← map_mul, h1]
    exact (CStarRing.star_mul_self_eq_zero_iff _).mp h2
  refine ⟨P * P, N * N, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, fun h1 ↦ h0 ?_, fun h1 ↦ h0 ?_⟩
  · rw [← hbP, ← mul_assoc, hbc.1]
  · rw [← hPb, mul_assoc, hbc.2]
  · rw [← neg_neg (N * N), ← hbN, mul_neg, ← mul_assoc, hbc.1]
  · rw [← neg_neg (N * N), ← hNb, neg_mul, mul_assoc, hbc.2]
  · rw [mul_assoc, ← mul_assoc P N N, hPN, zero_mul, mul_zero]
  · have h2 : ρ b = -ρ N := by rw [hbPN, map_sub, hsq hP.1 h1, zero_sub]
    rw [h2, neg_apply, inner_neg_right, neg_eq_zero] at h
    rw [h2, neg_apply, apply_eq_zero_of_inner_eq_zero hN h, neg_zero]
  · have h2 : ρ b = ρ P := by rw [hbPN, map_sub, hsq hN.1 h1, sub_zero]
    rw [h2] at h
    rw [h2, apply_eq_zero_of_inner_eq_zero hP h]

/-- [If d acts as a unit on an element which is not zero in the representation](hyp:h), then [the
image of d fixes a unit vector](goal). -/
lemma Supports.exists_fixed {d : A} (h : Supports ρ d) : ∃ ξ : H, ‖ξ‖ = 1 ∧ ρ d ξ = ξ := by
  obtain ⟨y, hdy, hy0⟩ := h
  obtain ⟨η, hη⟩ : ∃ η, ρ y η ≠ 0 := by
    by_contra! h1
    exact hy0 (ContinuousLinearMap.ext h1)
  refine ⟨((‖ρ y η‖⁻¹ : ℝ) : ℂ) • ρ y η, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hη)]
  · rw [map_smul, ← mul_apply_eq_comp, ← map_mul, hdy.1]

/-- [If the range of an irreducible representation contains no nonzero compact
operator](hyp:hρ,hcomp), then [under each element which acts as a unit on an element y with ρ(y) ≠
0](hyp:hc,h) there is [an element x with x² = 0 and ρ(x) ≠ 0](goal). -/
lemma exists_sq_zero (hρ : IsIrreducibleAction ρ) (hcomp : ∀ a, IsCompactOperator (ρ a) → ρ a = 0)
    {c : A} (hc : IsSelfAdjoint c) (h : Supports ρ c) :
    ∃ x, Under c x ∧ x * x = 0 ∧ ρ x ≠ 0 := by
  obtain ⟨d, hd, -, hcd, hd1⟩ := h.exists_under hc
  obtain ⟨ξ, hξ, hdξ⟩ := hd1.exists_fixed
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero)
  have hξξ : ⟪ξ, ξ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hξ]; simp
  have hds : star (ρ d) = ρ d := (hd.map ρ).star_eq
  -- For some self-adjoint element a the vector ρ(da)ξ is not a multiple of ξ.
  obtain ⟨a, ha, hane⟩ : ∃ a, IsSelfAdjoint a ∧ ρ d (ρ a ξ) - ⟪ξ, ρ a ξ⟫_ℂ • ξ ≠ 0 := by
    by_contra! h1
    have h2 (a : A) : ρ d (ρ a ξ) = ⟪ξ, ρ a ξ⟫_ℂ • ξ := by
      have h3 (b : A) (hb : IsSelfAdjoint b) : ρ d (ρ b ξ) = ⟪ξ, ρ b ξ⟫_ℂ • ξ :=
        sub_eq_zero.mp (h1 b hb)
      have h4 := realPart_add_I_smul_imaginaryPart a
      rw [← h4, map_add, map_smul, add_apply, smul_apply, map_add, map_smul,
        h3 _ (realPart a).2, h3 _ (imaginaryPart a).2, inner_add_right, inner_smul_right, add_smul,
        mul_smul]
    have h7 : IsCompactOperator (ρ d) := by
      have h8 : ρ d = InnerProductSpace.rankOne ℂ ξ ξ := by
        ext w
        obtain ⟨a, rfl⟩ := hρ.exists_apply_eq hξ0 w
        rw [h2, InnerProductSpace.rankOne_apply]
      rw [h8]
      exact isCompactOperator_rankOne ξ ξ
    exact hξ0 (by rw [← hdξ, hcomp d h7, zero_apply])
  let b : A := d * a * d - ⟪ξ, ρ a ξ⟫_ℂ • (d * d)
  have hreal : (starRingEnd ℂ) ⟪ξ, ρ a ξ⟫_ℂ = ⟪ξ, ρ a ξ⟫_ℂ := by
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, (ha.map ρ).star_eq]
  have hb : IsSelfAdjoint b := by
    rw [IsSelfAdjoint, star_sub, star_smul, star_mul, star_mul, star_mul, hd.star_eq, ha.star_eq,
      Complex.star_def, hreal, ← mul_assoc]
  have hbc : Under c b := (hcd.mul_mul hcd a).sub ((hcd.mul hcd).smul _)
  have hbξ : ρ b ξ = ρ d (ρ a ξ) - ⟪ξ, ρ a ξ⟫_ℂ • ξ := by
    change ρ (d * a * d - ⟪ξ, ρ a ξ⟫_ℂ • (d * d)) ξ = _
    rw [map_sub, map_smul, map_mul, map_mul, map_mul, sub_apply, smul_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, mul_apply_eq_comp, hdξ, hdξ]
  have h1 (w : H) : ⟪ξ, ρ d w⟫_ℂ = ⟪ξ, w⟫_ℂ := by
    conv_rhs => rw [← hdξ]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hds]
  obtain ⟨p, q, hp, hq, hpq, hp0, hq0⟩ := exists_orthogonal hb hbc (by rwa [hbξ])
    (by rw [hbξ, inner_sub_right, inner_smul_right, h1, hξξ, mul_one, sub_self])
  obtain ⟨z, hz⟩ := exists_mul_mul_ne_zero hρ hq0 hp0
  refine ⟨q * z * p, hq.mul_mul hp z, ?_, by rwa [map_mul, map_mul]⟩
  calc q * z * p * (q * z * p) = q * z * (p * q) * (z * p) := by simp only [mul_assoc]
    _ = 0 := by rw [hpq, mul_zero, zero_mul]

/-- The function 1/√max(t, r). -/
noncomputable def invSqrtAbove (r t : ℝ) : ℝ := (Real.sqrt (max t r))⁻¹

lemma continuous_invSqrtAbove {r : ℝ} (hr : 0 < r) : Continuous (invSqrtAbove r) :=
  (by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt (max t r)).inv₀
    fun t ↦ (Real.sqrt_pos.mpr (lt_of_lt_of_le hr (le_max_right t r))).ne'

/-- **First step**: [if the range of an irreducible representation contains no nonzero compact
operator](hyp:hρ,hcomp), then [for each c which acts as a unit on an element y with ρ(y) ≠
0](hyp:hc,h) there are [a contraction v under c and an element c' of the same kind under c with v*v
c' = c' and c' v = 0](goal). -/
theorem exists_first_step (hρ : IsIrreducibleAction ρ)
    (hcomp : ∀ a, IsCompactOperator (ρ a) → ρ a = 0) {c : A} (hc : IsSelfAdjoint c)
    (h : Supports ρ c) : ∃ v c', Under c v ∧ ‖v‖ ≤ 1 ∧ IsSelfAdjoint c' ∧ Under c c' ∧
      Supports ρ c' ∧ star v * v * c' = c' ∧ c' * v = 0 := by
  obtain ⟨x, hx, hxx, hx0⟩ := exists_sq_zero hρ hcomp hc h
  let k : A := star x * x
  have hk : IsPos k := isPos_star_mul_self x
  have hk0 : 0 < ‖ρ k‖ := by
    rw [map_mul, map_star, CStarRing.norm_star_mul_self]
    have := norm_pos_iff.mpr hx0
    positivity
  let r : ℝ := ‖ρ k‖ / 2
  have hr : 0 < r := half_pos hk0
  let j : A := cfc (invSqrtAbove r) k
  have hj : star j = j := (cfc_predicate _ _ : IsSelfAdjoint (cfc (invSqrtAbove r) k)).star_eq
  have hjc := (continuous_invSqrtAbove hr).continuousOn (s := spectrum ℝ k)
  have hkj : k * j = j * k := by
    have h1 : j * k = cfc (fun t ↦ invSqrtAbove r t * t) k := by
      rw [cfc_mul (invSqrtAbove r) (fun t : ℝ ↦ t) k, cfc_id' ℝ k]
    have h2 : k * j = cfc (fun t ↦ t * invSqrtAbove r t) k := by
      rw [cfc_mul (fun t : ℝ ↦ t) (invSqrtAbove r) k, cfc_id' ℝ k]
    rw [h1, h2]
    exact cfc_congr fun t _ ↦ mul_comm _ _
  have hflat : j * k * j = flat r k := by
    have h1 : j * k = cfc (fun t ↦ invSqrtAbove r t * t) k := by
      rw [cfc_mul (invSqrtAbove r) (fun t : ℝ ↦ t) k, cfc_id' ℝ k]
    have h3 : ContinuousOn (fun t ↦ invSqrtAbove r t * t) (spectrum ℝ k) :=
      hjc.mul continuousOn_id
    rw [h1, ← cfc_mul (fun t ↦ invSqrtAbove r t * t) (invSqrtAbove r) k]
    refine cfc_congr fun t _ ↦ ?_
    have h4 : 0 ≤ max t r := hr.le.trans (le_max_right t r)
    simp only [invSqrtAbove, flatTop, invAbove]
    rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt h4, mul_comm]
  have hkx : k * x = 0 := by rw [mul_assoc, hxx, mul_zero]
  let G : A := cut r k
  have hG : IsPos G := isPos_cut r hk.1
  have hG0 : 0 < ‖ρ G‖ := norm_pos_iff.mpr (map_cut_ne_zero ρ hr hk (half_lt_self hk0))
  have hGx : G * x = 0 := by
    change cut r k * x = 0
    rw [cut_eq_mul' hr hk.1, mul_assoc, hkx, mul_zero]
  have hs := half_pos hG0
  have hvv : star (x * j) * (x * j) = flat r k := by
    rw [star_mul, hj, ← hflat]
    simp only [k, mul_assoc]
  refine ⟨x * j, flat (‖ρ G‖ / 2) G, ⟨?_, ?_⟩, ?_, isSelfAdjoint_flat _ _, ?_,
    supports_flat hs hG (half_lt_self hG0), ?_, ?_⟩
  · rw [← mul_assoc, hx.1]
  · have h1 : Commute j c := by
      have h2 : Commute k c := by
        change star x * x * c = c * (star x * x)
        rw [mul_assoc, hx.2, ← mul_assoc, (hx.star hc).1]
      exact h2.cfc_real _
    rw [mul_assoc, h1.eq, ← mul_assoc, hx.2]
  · have h1 : ‖x * j‖ * ‖x * j‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, hvv]
      exact norm_flat_le hr hk
    nlinarith [norm_nonneg (x * j)]
  · exact (((hx.star hc).mul hx).cut hr hk.1).flat hs hG.1
  · rw [hvv, flat_eq_mul hs hG.1, ← mul_assoc, flat_mul_cut hr]
  · rw [flat_eq_mul' hs hG.1, mul_assoc, ← mul_assoc G, hGx, zero_mul, mul_zero]

/-- **Second step**: for [an irreducible representation](hyp:hρ), [an element c which acts as a unit
on an element y with ρ(y) ≠ 0](hyp:hc,h) and [a finite set F](hyp:F), there is [an element c' of the
same kind under c such that c' x c' is within ε of a multiple of c'c' for x in F](goal). -/
theorem exists_second_step (hρ : IsIrreducibleAction ρ) {c : A} (hc : IsSelfAdjoint c)
    (h : Supports ρ c) (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ c', IsSelfAdjoint c' ∧ ‖c'‖ ≤ 1 ∧ Under c c' ∧ Supports ρ c' ∧
      ∀ x ∈ F, ∃ l : ℂ, ‖c' * x * c' - l • (c' * c')‖ ≤ ε := by
  classical
  obtain ⟨d, hd, hd1, hcd, hds⟩ := h.exists_under hc
  obtain ⟨ξ, hξ, hdξ⟩ := hds.exists_fixed
  let φ : A → ℂ := fun x ↦ ⟪ξ, ρ x ξ⟫_ℂ
  have hφ (x : A) : φ (d * x * d) = φ x := by
    have h1 (w : H) : ⟪ξ, ρ d w⟫_ℂ = ⟪ξ, w⟫_ℂ := by
      conv_rhs => rw [← hdξ]
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        (hd.map ρ).star_eq]
    simp only [φ]
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hdξ, h1]
  have hφd : φ (d * d) = 1 := by
    simp only [φ]
    rw [map_mul, mul_apply_eq_comp, hdξ, hdξ, inner_self_eq_norm_sq_to_K, hξ]
    simp
  let M : ℝ := ∑ x ∈ F, ‖φ x‖
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hM {x : A} (hx : x ∈ F) : ‖φ x‖ ≤ M :=
    Finset.single_le_sum (f := fun x ↦ ‖φ x‖) (fun _ _ ↦ norm_nonneg _) hx
  let δ : ℝ := min (1 / 4) (ε / (4 * (1 + M)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδε : 4 * (δ * (1 + M)) ≤ ε := by
    have h1 : δ ≤ ε / (4 * (1 + M)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨b, hb0, hb⟩ := exists_norm_excision_cfc hρ hξ
    (insert (d * d) (F.image fun x ↦ d * x * d)) hδ
  have hq : IsPos (star b * b) := isPos_star_mul_self b
  have hq0 : 0 < ‖ρ (star b * b)‖ := norm_pos_iff.mpr hb0
  let r : ℝ := ‖ρ (star b * b)‖ / 2
  have hr : 0 < r := half_pos hq0
  let e : A := flat r (star b * b)
  have he : cfcₙ (flatTop r) (star b * b) = e :=
    cfcₙ_eq_cfc (continuous_flatTop hr).continuousOn (flatTop_zero r)
  have hes : star e = e := (isSelfAdjoint_flat _ _).star_eq
  have he1 : ‖e‖ ≤ 1 := norm_flat_le hr hq
  have hb' := hb (flatTop r) (by rw [he]; exact he1)
  rw [he] at hb'
  -- The norm of the image of e² is at least one.
  have hρe : 1 ≤ ‖ρ (e * e)‖ := by
    have h1 : ρ (cut r (star b * b)) ≠ 0 := map_cut_ne_zero ρ hr hq (half_lt_self hq0)
    have h2 : 0 < ‖ρ (cut r (star b * b))‖ := norm_pos_iff.mpr h1
    have h3 : ρ (e * e) * ρ (cut r (star b * b)) = ρ (cut r (star b * b)) := by
      rw [← map_mul, mul_assoc, flat_mul_cut hr, flat_mul_cut hr]
    have h4 : ‖ρ (cut r (star b * b))‖ ≤ ‖ρ (e * e)‖ * ‖ρ (cut r (star b * b))‖ := by
      conv_lhs => rw [← h3]
      exact norm_mul_le _ _
    exact le_of_mul_le_mul_right (by rwa [one_mul]) h2
  let k : A := star (e * d) * (e * d)
  have hk : IsPos k := isPos_star_mul_self _
  have hkd : k = d * e * (e * d) := by
    change star (e * d) * (e * d) = _
    rw [star_mul, hes, hd.star_eq]
  have hdd : ‖e * (d * d) * e - e * e‖ ≤ δ := by
    have h1 := hb' (d * d) (Finset.mem_insert_self _ _)
    have h2 : ⟪ξ, ρ (d * d) ξ⟫_ℂ = 1 := hφd
    rwa [h2, one_smul] at h1
  have hρk : 1 / 2 < ‖ρ k‖ := by
    have h1 : ‖ρ k‖ = ‖ρ (e * (d * d) * e)‖ := by
      have h2 : ρ k = star (ρ (e * d)) * ρ (e * d) := by rw [map_mul, map_star]
      have h3 : ρ (e * (d * d) * e) = ρ (e * d) * star (ρ (e * d)) := by
        rw [← map_star, ← map_mul, star_mul, hes, hd.star_eq]
        simp only [mul_assoc]
      rw [h2, h3, CStarRing.norm_star_mul_self, CStarRing.norm_self_mul_star]
    have h2 : ‖ρ (e * e)‖ ≤ ‖ρ (e * (d * d) * e)‖ + δ := by
      have h3 : ρ (e * e) = ρ (e * (d * d) * e) - ρ (e * (d * d) * e - e * e) := by
        rw [map_sub, sub_sub_cancel]
      rw [h3]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      exact (NonUnitalStarAlgHom.norm_apply_le ρ _).trans hdd
    have h3 : δ ≤ 1 / 4 := min_le_left _ _
    rw [h1]
    linarith
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have hde : ‖d * e‖ ≤ 1 := (norm_mul_le _ _).trans (mul_le_one₀ hd1 (norm_nonneg _) he1)
  have hed : ‖e * d‖ ≤ 1 := (norm_mul_le _ _).trans (mul_le_one₀ he1 (norm_nonneg _) hd1)
  refine ⟨flat (1 / 2) k, isSelfAdjoint_flat _ _, norm_flat_le h2 hk, ?_,
    supports_flat h2 hk hρk, fun x hx ↦ ⟨φ x, ?_⟩⟩
  · refine Under.flat ⟨?_, ?_⟩ h2 hk.1
    · rw [hkd, mul_assoc d e, ← mul_assoc c, hcd.1]
    · rw [hkd, ← mul_assoc (d * e), mul_assoc _ d c, hcd.2]
  let j : A := invFlat (1 / 2) k
  have hj : ‖j‖ ≤ 2 := (norm_invFlat_le h2).trans_eq (by norm_num)
  have h3 : ‖e * (d * x * d) * e - φ x • (e * e)‖ ≤ δ := by
    have h4 := hb' (d * x * d) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
    have h5 : ⟪ξ, ρ (d * x * d) ξ⟫_ℂ = φ x := hφ x
    rwa [h5] at h4
  have h4 : flat (1 / 2) k * x * flat (1 / 2) k - φ x • (flat (1 / 2) k * flat (1 / 2) k) =
      j * (d * e * ((e * (d * x * d) * e - φ x • (e * e)) -
        φ x • (e * (d * d) * e - e * e)) * (e * d)) * j := by
    conv_lhs => rw [flat_eq_mul h2 hk.1]
    conv_lhs => enter [1, 1, 1]; rw [← flat_eq_mul h2 hk.1, flat_eq_mul' h2 hk.1]
    conv_lhs => enter [2, 2, 1]; rw [← flat_eq_mul h2 hk.1, flat_eq_mul' h2 hk.1]
    change j * k * x * (k * j) - φ x • (j * k * (k * j)) = _
    rw [hkd]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, mul_assoc]
    abel
  rw [h4]
  have h5 : ‖(e * (d * x * d) * e - φ x • (e * e)) - φ x • (e * (d * d) * e - e * e)‖ ≤
      δ * (1 + M) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, mul_add, mul_one]
    refine add_le_add h3 ?_
    rw [mul_comm]
    exact mul_le_mul hdd (hM hx) (norm_nonneg _) hδ.le
  set T := (e * (d * x * d) * e - φ x • (e * e)) - φ x • (e * (d * d) * e - e * e)
  have h6 : ‖d * e * T * (e * d)‖ ≤ δ * (1 + M) := by
    calc ‖d * e * T * (e * d)‖ ≤ ‖d * e‖ * ‖T‖ * ‖e * d‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖T‖ * 1 := by gcongr
      _ = ‖T‖ := by ring
      _ ≤ _ := h5
  calc ‖j * (d * e * T * (e * d)) * j‖ ≤ ‖j‖ * ‖d * e * T * (e * d)‖ * ‖j‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 2 * (δ * (1 + M)) * 2 := by gcongr
    _ = 4 * (δ * (1 + M)) := by ring
    _ ≤ ε := hδε

end Toolkit.Staging.GlimmTower
