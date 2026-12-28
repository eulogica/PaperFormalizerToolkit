module
public import Toolkit.Foundations.Operator.KadisonTransitivity

/-!
# Excision of vector states of irreducible representations

Let ξ be a unit vector in an irreducible representation ρ of a C*-algebra A, and let F be a finite
subset of A. There is a positive element a of A with ρ(a) ≠ 0 such that in every representation σ of
A the unit vectors v in the closed range of σ(a) satisfy ⟨v, σ(b)v⟩ ≈ ⟨ξ, ρ(b)ξ⟩ for all b in F.

The construction takes a self-adjoint element p of A that approximates the projection onto ξ on the
vectors ξ and ρ(b)ξ, and the element h = (1 - p)² + Σ_b n_b*n_b of the unitisation, where
n_b = pb - ⟨ξ, ρ(b)ξ⟩p. The value of the vector functional of ξ at h is small, and every unit vector
v for which ⟨v, σ(h)v⟩ is small has the required property. The functional calculus of h gives a.
-/

@[expose] public section

universe u v w

namespace Toolkit.Foundations.Operator

open Set
open scoped InnerProductSpace ComplexOrder CStarAlgebra

variable {A : Type u} [NonUnitalCStarAlgebra A]

section Lift

variable {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (σ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K))

/-- [The extension of a representation to the unitisation](hyp:σ) [agrees with the representation on
the algebra](goal). -/
lemma starLift_coe (a : A) : Unitization.starLift σ (a : Unitization ℂ A) = σ a :=
  DFunLike.congr_fun (Unitization.starLift.symm_apply_apply σ) a

/-- [In a representation of the unitisation](hyp:σ), [⟨v, c*cv⟩ is the square of the norm of
cv](goal). -/
lemma re_inner_starLift_star_mul_self (c : Unitization ℂ A) (v : K) :
    (⟪v, Unitization.starLift σ (star c * c) v⟫_ℂ).re = ‖Unitization.starLift σ c v‖ ^ 2 := by
  rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rfl

/-- [For a self-adjoint element h of the unitisation](hyp:hh) and [a real number δ](hyp:δ), [every
vector v in the closed range of the positive part of δ - h satisfies ⟨v, hv⟩ ≤ δ‖v‖²](goal). -/
lemma re_inner_le_of_mem_closure_range {h : Unitization ℂ A} (hh : IsSelfAdjoint h) (δ : ℝ) {v : K}
    (hv : v ∈ (LinearMap.range (Unitization.starLift σ
      (cfc (fun t : ℝ ↦ max (δ - t) 0) h)).toLinearMap).topologicalClosure) :
    (⟪v, Unitization.starLift σ h v⟫_ℂ).re ≤ δ * ‖v‖ ^ 2 := by
  let m : ℝ → ℝ := fun t ↦ max (δ - t) 0
  have hm : Continuous m := by fun_prop
  let a := cfc m h
  have ha : IsSelfAdjoint a := cfc_predicate m h
  let c := cfc (fun t ↦ √(m t) * m t) h
  have hc : IsSelfAdjoint c := cfc_predicate _ h
  -- The product a(δ - h)a is the square of c.
  have h1 : a * (algebraMap ℝ (Unitization ℂ A) δ - h) * a = star c * c := by
    have h2 : algebraMap ℝ (Unitization ℂ A) δ - h = cfc (fun t : ℝ ↦ δ - t) h := by
      rw [cfc_sub (fun _ : ℝ ↦ δ) (fun t : ℝ ↦ t) h, cfc_const δ h, cfc_id' ℝ h]
    rw [hc.star_eq, h2, ← cfc_mul m _ h, ← cfc_mul _ m h, ← cfc_mul _ _ h]
    refine cfc_congr fun t _ ↦ ?_
    have h3 : √(m t) * √(m t) = m t := Real.mul_self_sqrt (le_max_right _ _)
    have h4 : m t * (δ - t) = m t * m t := by
      rcases le_total (δ - t) 0 with h5 | h5
      · simp [m, max_eq_right h5]
      · simp [m, max_eq_left h5]
    calc
      m t * (δ - t) * m t = m t * m t * m t := by rw [h4]
      _ = √(m t) * m t * (√(m t) * m t) := by
        conv_lhs => rw [← h3]
        rw [h3]
        linear_combination (-(m t) ^ 2) * h3
  let T := Unitization.starLift σ
  have hclosed : IsClosed {v : K | (⟪v, T h v⟫_ℂ).re ≤ δ * ‖v‖ ^ 2} :=
    isClosed_le (Complex.continuous_re.comp (continuous_id.inner (T h).continuous)) (by fun_prop)
  refine closure_minimal ?_ hclosed hv
  rintro _ ⟨z, rfl⟩
  change (⟪T a z, T h (T a z)⟫_ℂ).re ≤ δ * ‖T a z‖ ^ 2
  have h2 := sq_nonneg ‖T c z‖
  rw [← re_inner_starLift_star_mul_self, ← h1] at h2
  have h3 : ⟪z, T (a * (algebraMap ℝ (Unitization ℂ A) δ - h) * a) z⟫_ℂ =
      (δ : ℂ) * ⟪T a z, T a z⟫_ℂ - ⟪T a z, T h (T a z)⟫_ℂ := by
    have h4 : T (algebraMap ℝ (Unitization ℂ A) δ) (T a z) = (δ : ℂ) • T a z := by
      rw [IsScalarTower.algebraMap_apply ℝ ℂ (Unitization ℂ A), AlgHomClass.commutes]
      rfl
    have h5 : star (T a) = T a := by rw [← map_star, ha.star_eq]
    rw [mul_assoc, map_mul, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, h5, map_mul, mul_apply_eq_comp, map_sub, sub_apply, h4,
      inner_sub_right, inner_smul_right]
  rw [h3, Complex.sub_re, Complex.re_ofReal_mul] at h2
  have h4 : (⟪T a z, T a z⟫_ℂ).re = ‖T a z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [h4] at h2
  linarith

/-- [For a self-adjoint element h of the unitisation](hyp:hh), [a representation in which the
positive part of δ - h vanishes](hyp:h0) [satisfies δ‖v‖² ≤ ⟨v, hv⟩ for every vector v](goal). -/
lemma le_re_inner_of_starLift_eq_zero {h : Unitization ℂ A} (hh : IsSelfAdjoint h) (δ : ℝ)
    (h0 : Unitization.starLift σ (cfc (fun t : ℝ ↦ max (δ - t) 0) h) = 0) (v : K) :
    δ * ‖v‖ ^ 2 ≤ (⟪v, Unitization.starLift σ h v⟫_ℂ).re := by
  let c := cfc (fun t : ℝ ↦ √(max (t - δ) 0)) h
  have hc : IsSelfAdjoint c := cfc_predicate _ h
  have h1 : h = algebraMap ℝ (Unitization ℂ A) δ + star c * c -
      cfc (fun t : ℝ ↦ max (δ - t) 0) h := by
    rw [hc.star_eq, ← cfc_mul _ _ h, ← cfc_const_add δ _ h, ← cfc_sub _ _ h]
    conv_lhs => rw [← cfc_id' ℝ h]
    refine cfc_congr fun t _ ↦ ?_
    change t = δ + √(max (t - δ) 0) * √(max (t - δ) 0) - max (δ - t) 0
    rw [Real.mul_self_sqrt (le_max_right _ _)]
    rcases le_total (δ - t) 0 with h5 | h5
    · rw [max_eq_right h5, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h5, max_eq_right (by linarith)]; ring
  have h2 : Unitization.starLift σ (algebraMap ℝ (Unitization ℂ A) δ) v = (δ : ℂ) • v := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ (Unitization ℂ A), AlgHomClass.commutes]
    rfl
  have h3 : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  conv_rhs => rw [h1, map_sub, h0, sub_zero, map_add, add_apply, h2, inner_add_right,
    Complex.add_re, re_inner_starLift_star_mul_self, inner_smul_right, Complex.re_ofReal_mul, h3]
  linarith [sq_nonneg ‖Unitization.starLift σ c v‖]

/-- For [an element p of a C*-algebra](hyp:p), [scalars φ(x)](hyp:φ) and [a finite set F of
elements](hyp:F), the [excision element](goal) (1 - p)*(1 - p) + Σ n_x*n_x of the unitisation, where
n_x = px - φ(x)p for x in F. -/
noncomputable def excisionElement (p : A) (φ : A → ℂ) (F : Finset A) : Unitization ℂ A :=
  star (1 - (p : Unitization ℂ A)) * (1 - (p : Unitization ℂ A)) +
    ∑ x ∈ F, star ((p * x - φ x • p : A) : Unitization ℂ A) * ((p * x - φ x • p : A) : _)

lemma isSelfAdjoint_excisionElement (p : A) (φ : A → ℂ) (F : Finset A) :
    IsSelfAdjoint (excisionElement p φ F) :=
  (IsSelfAdjoint.star_mul_self _).add (isSelfAdjoint_sum _ fun _ _ ↦ IsSelfAdjoint.star_mul_self _)

/-- [In a representation σ](hyp:σ), [the vector functional of v at the excision element is a sum of
squares of norms](goal). -/
lemma re_inner_excisionElement (p : A) (φ : A → ℂ) (F : Finset A) (v : K) :
    (⟪v, Unitization.starLift σ (excisionElement p φ F) v⟫_ℂ).re =
      ‖v - σ p v‖ ^ 2 + ∑ x ∈ F, ‖σ p (σ x v) - φ x • σ p v‖ ^ 2 := by
  have h1 : Unitization.starLift σ (1 - (p : Unitization ℂ A)) v = v - σ p v := by
    rw [map_sub, map_one, starLift_coe]
    rfl
  have h2 (x : A) : Unitization.starLift σ ((p * x - φ x • p : A) : Unitization ℂ A) v =
      σ p (σ x v) - φ x • σ p v := by
    rw [starLift_coe, map_sub, map_mul, map_smul]
    rfl
  rw [excisionElement, map_add, add_apply, inner_add_right, Complex.add_re,
    re_inner_starLift_star_mul_self, h1, map_sum, sum_apply, inner_sum,
    Complex.re_sum]
  exact congrArg _ (Finset.sum_congr rfl fun x _ ↦ by rw [re_inner_starLift_star_mul_self, h2])

end Lift

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}

/-- **Excision**: let ρ be [an irreducible representation of a C*-algebra A](hyp:hρ), let [ξ be a
unit vector](hyp:hξ), let [F be a finite subset of A](hyp:F) and let [ε > 0](hyp:hε). Then [some
element b of A has ρ(b*b) ≠ 0 and the property that for every representation σ of A, every unit
vector in the closed range of σ(b*b) has a vector functional within ε of that of ξ on F](goal). -/
theorem IsIrreducibleAction.exists_excision (hρ : IsIrreducibleAction ρ) {ξ : H} (hξ : ‖ξ‖ = 1)
    (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : A, ρ (star b * b) ≠ 0 ∧ ∀ (K : Type w) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [CompleteSpace K] (σ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (v : K), ‖v‖ = 1 →
      v ∈ (LinearMap.range (σ (star b * b)).toLinearMap).topologicalClosure →
      ∀ x ∈ F, ‖⟪ξ, ρ x ξ⟫_ℂ - ⟪v, σ x v⟫_ℂ‖ < ε := by
  classical
  let φ (x : A) : ℂ := ⟪ξ, ρ x ξ⟫_ℂ
  let C : ℝ := ∑ x ∈ F, ‖x‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun x _ ↦ norm_nonneg x
  have hCx {x : A} (hx : x ∈ F) : ‖x‖ ≤ C :=
    Finset.single_le_sum (f := fun x : A ↦ ‖x‖) (fun x _ ↦ norm_nonneg x) hx
  have hφ (x : A) : ‖φ x‖ ≤ ‖x‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hξ, one_mul]
    refine ((ρ x).le_opNorm ξ).trans ?_
    rw [hξ, mul_one]
    exact NonUnitalStarAlgHom.norm_apply_le ρ x
  let η : ℝ := ε / (2 * C + 2)
  have hη : 0 < η := by positivity
  let n : ℝ := F.card + 1
  have hn : 1 ≤ n := by simp [n]
  let τ : ℝ := η / (2 * n * (1 + C))
  have hτ : 0 < τ := by positivity
  -- A self-adjoint element close to the projection onto ξ.
  let P : H →L[ℂ] H := (innerSL ℂ ξ).smulRight ξ
  have hPx (z : H) : P z = ⟪ξ, z⟫_ℂ • ξ := by simp [P]
  have hP : IsSelfAdjoint P := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x z
    change ⟪P x, z⟫_ℂ = ⟪x, P z⟫_ℂ
    rw [hPx, hPx, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
  obtain ⟨p, hp, hpv⟩ := hρ.exists_isSelfAdjoint_norm_sub_lt hP
    (fun i : Option F ↦ i.elim ξ fun x ↦ ρ x ξ) hτ
  have hp1 : ‖ρ p ξ - ξ‖ < τ := by
    have h1 := hpv none
    simp only [Option.elim_none] at h1
    rwa [hPx, inner_self_eq_norm_sq_to_K, hξ, RCLike.ofReal_one, one_pow, one_smul] at h1
  have hp2 {x : A} (hx : x ∈ F) : ‖ρ p (ρ x ξ) - φ x • ξ‖ < τ := by
    have h1 := hpv (some ⟨x, hx⟩)
    simp only [Option.elim_some] at h1
    rwa [hPx] at h1
  let h : Unitization ℂ A := excisionElement p φ F
  have hh : IsSelfAdjoint h := isSelfAdjoint_excisionElement p φ F
  let a : Unitization ℂ A := cfc (fun t : ℝ ↦ max (η ^ 2 - t) 0) h
  have ha : IsSelfAdjoint a := cfc_predicate _ h
  -- The value of the vector functional of ξ at h is small, so a does not vanish.
  have hsmall : (⟪ξ, Unitization.starLift ρ h ξ⟫_ℂ).re < η ^ 2 := by
    have h1 : (1 + C) * τ = η / (2 * n) := by
      simp only [τ]
      field_simp
    have h2 : ‖ξ - ρ p ξ‖ ^ 2 ≤ (η / (2 * n)) ^ 2 := by
      rw [← h1, norm_sub_rev]
      gcongr
      nlinarith
    have h3 : ∀ x ∈ F, ‖ρ p (ρ x ξ) - φ x • ρ p ξ‖ ^ 2 ≤ (η / (2 * n)) ^ 2 := by
      intro x hx
      rw [← h1]
      gcongr
      calc
        _ = ‖(ρ p (ρ x ξ) - φ x • ξ) - φ x • (ρ p ξ - ξ)‖ := by congr 1; module
        _ ≤ ‖ρ p (ρ x ξ) - φ x • ξ‖ + ‖φ x‖ * ‖ρ p ξ - ξ‖ := by
          rw [← norm_smul]
          exact norm_sub_le _ _
        _ ≤ τ + C * τ := by
          gcongr
          · exact (hp2 hx).le
          · exact (hφ x).trans (hCx hx)
        _ = (1 + C) * τ := by ring
    rw [re_inner_excisionElement]
    calc
      _ ≤ (η / (2 * n)) ^ 2 + F.card • (η / (2 * n)) ^ 2 :=
        add_le_add h2 (Finset.sum_le_card_nsmul _ _ _ h3)
      _ = η ^ 2 / (4 * n) := by
        rw [nsmul_eq_mul]
        simp only [n]
        field_simp
        ring
      _ < η ^ 2 := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [pow_pos hη 2]
  have ha0 : Unitization.starLift ρ a ≠ 0 := fun h0 ↦ by
    have h1 := le_re_inner_of_starLift_eq_zero ρ hh (η ^ 2) h0 ξ
    rw [hξ, one_pow, mul_one] at h1
    exact absurd hsmall (not_lt.mpr h1)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, Unitization.starLift ρ a ζ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact ha0 (ContinuousLinearMap.ext hcon)
  obtain ⟨d, hd⟩ : ∃ d, ρ d (Unitization.starLift ρ a ζ) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hζ (hρ.eq_zero hcon)
  -- The element b = da belongs to the algebra.
  let b : A := ((d : Unitization ℂ A) * a).snd
  have hb : (b : Unitization ℂ A) = d * a := by
    ext
    · simp
    · simp [b]
  have hρb : ρ b = ρ d * Unitization.starLift ρ a := by
    rw [← starLift_coe ρ b, hb, map_mul, starLift_coe]
  refine ⟨b, ?_, ?_⟩
  · intro h0
    have h1 : ρ b ζ = 0 := by
      have h2 : ⟪ζ, ρ (star b * b) ζ⟫_ℂ = ⟪ρ b ζ, ρ b ζ⟫_ℂ := by
        rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right]
      rw [h0, zero_apply, inner_zero_right] at h2
      exact inner_self_eq_zero.mp h2.symm
    rw [hρb] at h1
    exact hd h1
  · intro K _ _ _ σ v hv hvr x hx
    have h1 : v ∈ (LinearMap.range (Unitization.starLift σ a).toLinearMap).topologicalClosure := by
      refine Submodule.topologicalClosure_mono ?_ hvr
      rintro _ ⟨z, rfl⟩
      refine ⟨σ (star d * b) z, ?_⟩
      change Unitization.starLift σ a (σ (star d * b) z) = σ (star b * b) z
      rw [← mul_apply_eq_comp, ← starLift_coe σ (star d * b), ← starLift_coe σ (star b * b),
        ← map_mul]
      congr 2
      rw [Unitization.inr_mul, Unitization.inr_mul, Unitization.inr_star, Unitization.inr_star, hb,
        star_mul, ha.star_eq]
      noncomm_ring
    have h2 := re_inner_le_of_mem_closure_range σ hh (η ^ 2) h1
    rw [hv, one_pow, mul_one, re_inner_excisionElement] at h2
    have h3 : ‖v - σ p v‖ ≤ η := by
      refine le_of_sq_le_sq ?_ hη.le
      exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans h2
    have h4 : ‖σ p (σ x v) - φ x • σ p v‖ ≤ η := by
      refine le_of_sq_le_sq ?_ hη.le
      exact ((Finset.single_le_sum (f := fun x ↦ ‖σ p (σ x v) - φ x • σ p v‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) hx).trans (le_add_of_nonneg_left (sq_nonneg _))).trans h2
    have h5 : ‖σ x v‖ ≤ C := by
      refine ((σ x).le_opNorm v).trans ?_
      rw [hv, mul_one]
      exact (NonUnitalStarAlgHom.norm_apply_le σ x).trans (hCx hx)
    have h6 (y z : K) : ⟪y, σ p z⟫_ℂ = ⟪σ p y, z⟫_ℂ := by
      have h7 : IsSelfAdjoint (σ p) := hp.map σ
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        h7.star_eq]
    have h7 : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
    have h8 : φ x - ⟪v, σ x v⟫_ℂ = φ x * ⟪v, v - σ p v⟫_ℂ - ⟪v - σ p v, σ x v⟫_ℂ -
        ⟪v, σ p (σ x v) - φ x • σ p v⟫_ℂ := by
      rw [inner_sub_right v v, h7, inner_sub_left, inner_sub_right, inner_smul_right, h6 v (σ x v)]
      ring
    change ‖φ x - ⟪v, σ x v⟫_ℂ‖ < ε
    rw [h8]
    calc
      _ ≤ ‖φ x‖ * ‖⟪v, v - σ p v⟫_ℂ‖ + ‖⟪v - σ p v, σ x v⟫_ℂ‖ +
          ‖⟪v, σ p (σ x v) - φ x • σ p v⟫_ℂ‖ := by
        rw [← norm_mul]
        exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ C * (1 * η) + η * C + 1 * η := by
        gcongr
        · exact (hφ x).trans (hCx hx)
        · exact (norm_inner_le_norm _ _).trans (by rw [hv]; gcongr)
        · exact (norm_inner_le_norm _ _).trans (by gcongr)
        · exact (norm_inner_le_norm _ _).trans (by rw [hv]; gcongr)
      _ = η * (2 * C + 1) := by ring
      _ < η * (2 * C + 2) := by gcongr; norm_num
      _ = ε := by simp only [η]; field_simp

end Toolkit.Foundations.Operator
