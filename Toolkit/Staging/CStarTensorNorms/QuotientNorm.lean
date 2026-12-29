module

public import Toolkit.Staging.CStarTensorNorms.LeastNorm
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

/-!
# Quotient norms on tensor products

Let 0 → I → D → Q → 0 be an exact sequence of C*-algebras and A a C*-algebra. For a C*-seminorm p on
the algebraic tensor product A ⊗ D, the quotient seminorm on A ⊗ Q is a C*-seminorm; the proof uses
an approximate unit of I and the cross-norm property, and no completion. If the C*-norm on A ⊗ Q is
unique, then the least norm on A ⊗ Q is the quotient of the least norm on A ⊗ D.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator

open scoped CStarAlgebra

section Generic

variable {R S : Type*} [NonUnitalRing R] [Module ℂ R] [NonUnitalRing S] [Module ℂ S]
  {p : RingSeminorm R}

/-- [The infimum of a seminorm p over the preimages of an element under a map T](goal). -/
noncomputable def quotientSeminormValue (p : RingSeminorm R) (T : R →ₗ[ℂ] S) (y : S) : ℝ :=
  sInf (p '' (T ⁻¹' {y}))

lemma quotientSeminormValue_le (T : R →ₗ[ℂ] S) (x : R) :
    quotientSeminormValue p T (T x) ≤ p x :=
  csInf_le ⟨0, by rintro _ ⟨x, -, rfl⟩; exact apply_nonneg p x⟩ ⟨x, rfl, rfl⟩

lemma exists_lt_of_quotientSeminormValue_lt {T : R →ₗ[ℂ] S} (hT : Function.Surjective T) {y : S}
    {c : ℝ} (h : quotientSeminormValue p T y < c) : ∃ x, T x = y ∧ p x < c := by
  obtain ⟨x, hx⟩ := hT y
  have h1 : (p '' (T ⁻¹' {y})).Nonempty := ⟨p x, x, hx, rfl⟩
  obtain ⟨_, ⟨x', hx', rfl⟩, h'⟩ := exists_lt_of_csInf_lt h1 h
  exact ⟨x', hx', h'⟩

lemma quotientSeminormValue_nonneg {T : R →ₗ[ℂ] S} (y : S) : 0 ≤ quotientSeminormValue p T y :=
  Real.sInf_nonneg (by rintro _ ⟨x, -, rfl⟩; exact apply_nonneg p x)

/-- [The quotient seminorm of a ring seminorm p along a surjective multiplicative linear
map](goal). -/
noncomputable def quotientSeminorm (p : RingSeminorm R) (T : R →ₗ[ℂ] S)
    (hT : Function.Surjective T) (hmul : ∀ x y, T (x * y) = T x * T y) : RingSeminorm S where
  toFun := quotientSeminormValue p T
  map_zero' := by
    refine le_antisymm ?_ (quotientSeminormValue_nonneg 0)
    have h1 := quotientSeminormValue_le (p := p) T 0
    rwa [map_zero, map_zero] at h1
  add_le' x y := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨x', rfl, hx⟩ := exists_lt_of_quotientSeminormValue_lt hT
      (lt_add_of_pos_right (quotientSeminormValue p T x) (half_pos hε))
    obtain ⟨y', rfl, hy⟩ := exists_lt_of_quotientSeminormValue_lt hT
      (lt_add_of_pos_right (quotientSeminormValue p T y) (half_pos hε))
    rw [← map_add]
    refine (quotientSeminormValue_le T _).trans ((map_add_le_add p _ _).trans ?_)
    linarith
  neg' x := by
    have h1 (x : S) : quotientSeminormValue p T (-x) ≤ quotientSeminormValue p T x := by
      refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
      obtain ⟨x', rfl, hx⟩ := exists_lt_of_quotientSeminormValue_lt hT hc
      rw [← map_neg]
      exact (quotientSeminormValue_le T _).trans ((map_neg_eq_map p x').trans_le hx.le)
    refine le_antisymm (h1 x) ?_
    simpa only [neg_neg] using h1 (-x)
  mul_le' x y := by
    have h1 {a b : ℝ} (ha : quotientSeminormValue p T x < a)
        (hb : quotientSeminormValue p T y < b) : quotientSeminormValue p T (x * y) ≤ a * b := by
      obtain ⟨x', rfl, hx⟩ := exists_lt_of_quotientSeminormValue_lt hT ha
      obtain ⟨y', rfl, hy⟩ := exists_lt_of_quotientSeminormValue_lt hT hb
      rw [← hmul]
      exact (quotientSeminormValue_le T _).trans ((map_mul_le_mul p _ _).trans
        (mul_le_mul hx.le hy.le (apply_nonneg p _) ((apply_nonneg p _).trans hx.le)))
    have h2 : Filter.Tendsto (fun ε : ℝ ↦ (quotientSeminormValue p T x + ε) *
        (quotientSeminormValue p T y + ε)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((quotientSeminormValue p T x + 0) * (quotientSeminormValue p T y + 0))) :=
      ((continuous_const.add continuous_id).mul (continuous_const.add continuous_id)).continuousAt
        |>.tendsto.mono_left nhdsWithin_le_nhds
    rw [add_zero, add_zero] at h2
    refine ge_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact h1 (lt_add_of_pos_right _ hε) (lt_add_of_pos_right _ hε)

lemma quotientSeminorm_apply_le {T : R →ₗ[ℂ] S} (hT : Function.Surjective T)
    (hmul : ∀ x y, T (x * y) = T x * T y) (x : R) : quotientSeminorm p T hT hmul (T x) ≤ p x :=
  quotientSeminormValue_le T x

lemma exists_lt_of_quotientSeminorm_lt {T : R →ₗ[ℂ] S} (hT : Function.Surjective T)
    (hmul : ∀ x y, T (x * y) = T x * T y) {y : S} {c : ℝ}
    (h : quotientSeminorm p T hT hmul y < c) : ∃ x, T x = y ∧ p x < c :=
  exists_lt_of_quotientSeminormValue_lt hT h

variable [StarRing R] [StarRing S]

/-- Let [T be a surjective *-homomorphism](hyp:hT,hmul,hstar) and [p a C*-seminorm](hyp:hp) for
which [each x can be corrected by an element of the kernel so that the square of its seminorm is at
most the seminorm of a given lift of T(x x*)](hyp:hker). Then [the quotient seminorm is a
C*-seminorm](goal). -/
theorem isCStarSeminorm_quotientSeminorm (hp : IsCStarSeminorm p) {T : R →ₗ[ℂ] S}
    (hT : Function.Surjective T) (hmul : ∀ x y, T (x * y) = T x * T y)
    (hstar : ∀ x, T (star x) = star (T x))
    (hker : ∀ x w, T w = 0 → ∀ ε : ℝ, 0 < ε → ∃ w', T w' = 0 ∧
      p (x + w') * p (x + w') ≤ p (x * star x + w) + ε) :
    IsCStarSeminorm (quotientSeminorm p T hT hmul) := by
  let r := quotientSeminorm p T hT hmul
  have hstar' (y : S) : r (star y) = r y := by
    have h1 (y : S) : r (star y) ≤ r y := by
      refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
      obtain ⟨x, rfl, hx⟩ := exists_lt_of_quotientSeminorm_lt hT hmul hc
      rw [← hstar]
      exact (quotientSeminorm_apply_le hT hmul _).trans ((hp.map_star x).trans_le hx.le)
    refine le_antisymm (h1 y) ?_
    simpa only [star_star] using h1 (star y)
  have hsmul (c : ℂ) (y : S) : r (c • y) ≤ ‖c‖ * r y := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hc : 0 < ‖c‖ + 1 := by positivity
    obtain ⟨x, rfl, hx⟩ := exists_lt_of_quotientSeminorm_lt hT hmul
      (lt_add_of_pos_right (r y) (div_pos hε hc))
    rw [← map_smul]
    refine (quotientSeminorm_apply_le hT hmul _).trans ?_
    rw [hp.map_smul]
    calc ‖c‖ * p x ≤ ‖c‖ * (r (T x) + ε / (‖c‖ + 1)) :=
          mul_le_mul_of_nonneg_left hx.le (norm_nonneg c)
      _ = ‖c‖ * r (T x) + ε * (‖c‖ / (‖c‖ + 1)) := by ring
      _ ≤ ‖c‖ * r (T x) + ε * 1 := by
          gcongr
          exact (div_le_one hc).mpr (by linarith)
      _ = ‖c‖ * r (T x) + ε := by rw [mul_one]
  refine ⟨fun c y ↦ le_antisymm (hsmul c y) ?_, hstar', fun y ↦ le_antisymm ?_ ?_⟩
  · by_cases hc : c = 0
    · rw [hc, norm_zero, zero_mul]
      exact apply_nonneg r _
    · have h1 := hsmul c⁻¹ (c • y)
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h1
      have h2 : 0 < ‖c‖ := norm_pos_iff.mpr hc
      calc ‖c‖ * r y ≤ ‖c‖ * (‖c‖⁻¹ * r (c • y)) := mul_le_mul_of_nonneg_left h1 h2.le
        _ = r (c • y) := by rw [← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul]
  · exact (map_mul_le_mul r _ _).trans_eq (by rw [hstar'])
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨x, hx⟩ := hT (star y)
    obtain ⟨z, hz, hzp⟩ := exists_lt_of_quotientSeminorm_lt hT hmul
      (lt_add_of_pos_right (r (star y * y)) (half_pos hε))
    have h1 : T (z - x * star x) = 0 := by
      rw [map_sub, hmul, hstar, hx, hz, star_star, sub_self]
    obtain ⟨w', hw', h2⟩ := hker x (z - x * star x) h1 (ε / 2) (half_pos hε)
    have h3 : r y ≤ p (x + w') := by
      have h4 := quotientSeminorm_apply_le (p := p) hT hmul (x + w')
      rw [map_add, hx, hw', add_zero] at h4
      exact (hstar' y).symm.trans_le h4
    rw [add_sub_cancel] at h2
    calc r y * r y ≤ p (x + w') * p (x + w') :=
          mul_le_mul h3 h3 (apply_nonneg r y) (apply_nonneg p _)
      _ ≤ p z + ε / 2 := h2
      _ ≤ r (star y * y) + ε := by linarith

end Generic

namespace Nuclearity

open scoped TensorProduct

universe u v w

variable {A : Type u} {I D Q : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra I]
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra Q]

lemma map_starAlgHom_mul {A' : Type*} {D' : Type*} [NonUnitalCStarAlgebra A']
    [NonUnitalCStarAlgebra D'] (φ : A →⋆ₙₐ[ℂ] A') (ψ : D →⋆ₙₐ[ℂ] D') (x y : A ⊗[ℂ] D) :
    TensorProduct.map (φ : A →ₗ[ℂ] A') (ψ : D →ₗ[ℂ] D') (x * y) =
      TensorProduct.map (φ : A →ₗ[ℂ] A') (ψ : D →ₗ[ℂ] D') x *
        TensorProduct.map (φ : A →ₗ[ℂ] A') (ψ : D →ₗ[ℂ] D') y := by
  induction x with
  | zero => simp only [zero_mul, map_zero]
  | add x x' h h' => simp only [add_mul, map_add, h, h']
  | tmul a d =>
    induction y with
    | zero => simp only [mul_zero, map_zero]
    | add y y' h h' => simp only [mul_add, map_add, h, h']
    | tmul b e =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      exact congrArg₂ _ (map_mul φ a b) (map_mul ψ d e)

lemma map_starAlgHom_star {A' : Type*} {D' : Type*} [NonUnitalCStarAlgebra A']
    [NonUnitalCStarAlgebra D'] (φ : A →⋆ₙₐ[ℂ] A') (ψ : D →⋆ₙₐ[ℂ] D') (x : A ⊗[ℂ] D) :
    TensorProduct.map (φ : A →ₗ[ℂ] A') (ψ : D →ₗ[ℂ] D') (star x) =
      star (TensorProduct.map (φ : A →ₗ[ℂ] A') (ψ : D →ₗ[ℂ] D') x) := by
  induction x with
  | zero => simp only [star_zero, map_zero]
  | add x x' h h' => simp only [star_add, map_add, h, h']
  | tmul a d =>
    rw [TensorProduct.star_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.star_tmul]
    exact congrArg₂ _ (map_star φ a) (map_star ψ d)

lemma rightUnitizationAction_mul (c : Unitization ℂ D) (x y : A ⊗[ℂ] D) :
    rightUnitizationAction A D c (x * y) = rightUnitizationAction A D c x * y := by
  induction x with
  | zero => simp only [zero_mul, map_zero]
  | add x x' h h' => simp only [add_mul, map_add, h, h']
  | tmul a d =>
    induction y with
    | zero => simp only [mul_zero, map_zero]
    | add y y' h h' => simp only [mul_add, map_add, h, h']
    | tmul b e =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, rightUnitizationAction_tmul,
        rightUnitizationAction_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      congr 1
      refine Unitization.inr_injective (R := ℂ) ?_
      rw [inr_unitizationAction, Unitization.inr_mul, Unitization.inr_mul, inr_unitizationAction,
        mul_assoc]

/-- [For a positive element u of norm at most one](hyp:hu,hu1), [1 - u is a contraction in the
unitisation](goal). -/
lemma norm_one_sub_inr_le [PartialOrder D] [StarOrderedRing D] {u : D} (hu : 0 ≤ u)
    (hu1 : ‖u‖ ≤ 1) : ‖(1 : Unitization ℂ D) - (u : Unitization ℂ D)‖ ≤ 1 := by
  have h1 : (0 : Unitization ℂ D) ≤ u := Unitization.inr_nonneg_iff.mpr hu
  have h2 : (u : Unitization ℂ D) ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ h1).mp ((Unitization.norm_inr u).trans_le hu1)
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (sub_nonneg.mpr h2)).mpr
    (sub_le_self _ h1)

/-- **Quotient norms on tensor products**: for [an exact sequence I → D → Q](hyp:hq,hexact) and
[a C*-seminorm p on A ⊗ D](hyp:hp), [the quotient seminorm on A ⊗ Q is a C*-seminorm](goal). -/
theorem isCStarSeminorm_tensorQuotient {p : RingSeminorm (A ⊗[ℂ] D)} (hp : IsCStarSeminorm p)
    (i : I →⋆ₙₐ[ℂ] D) (q : D →⋆ₙₐ[ℂ] Q) (hq : Function.Surjective q)
    (hexact : ∀ d, q d = 0 ↔ d ∈ Set.range i)
    (hT : Function.Surjective (TensorProduct.map
      ((NonUnitalStarAlgHom.id ℂ A : A →⋆ₙₐ[ℂ] A) : A →ₗ[ℂ] A) (q : D →ₗ[ℂ] Q))) :
    IsCStarSeminorm
      (quotientSeminorm p _ hT (map_starAlgHom_mul (NonUnitalStarAlgHom.id ℂ A) q)) := by
  let _ := CStarAlgebra.spectralOrder I
  let _ := CStarAlgebra.spectralOrderedRing I
  let _ := CStarAlgebra.spectralOrder D
  let _ := CStarAlgebra.spectralOrderedRing D
  refine isCStarSeminorm_quotientSeminorm hp hT _
    (map_starAlgHom_star (NonUnitalStarAlgHom.id ℂ A) q) fun x w hw ε hε ↦ ?_
  -- The kernel is the image of A ⊗ I.
  have hexact' : Function.Exact (i : I →ₗ[ℂ] D) (q : D →ₗ[ℂ] Q) := hexact
  have h1 : Function.Exact (LinearMap.lTensor A (i : I →ₗ[ℂ] D))
      (LinearMap.lTensor A (q : D →ₗ[ℂ] Q)) := lTensor_exact A hexact' hq
  obtain ⟨w, rfl⟩ := (h1 w).mp hw
  -- An approximate unit of the ideal.
  have h2 (w : A ⊗[ℂ] I) : Filter.Tendsto (fun u : I ↦ p (rightUnitizationAction A D
      (1 - (i u : Unitization ℂ D)) (LinearMap.lTensor A (i : I →ₗ[ℂ] D) w)))
      (CStarAlgebra.approximateUnit I) (nhds 0) := by
    induction w with
    | zero => simp only [map_zero, tendsto_const_nhds_iff]
    | add w w' h h' =>
      have h3 := h.add h'
      rw [add_zero] at h3
      refine squeeze_zero (fun u ↦ apply_nonneg p _) (fun u ↦ ?_) h3
      rw [map_add, map_add]
      exact map_add_le_add p _ _
    | tmul a c =>
      have h3 : Filter.Tendsto (fun u : I ↦ ‖a‖ * ‖c - u * c‖) (CStarAlgebra.approximateUnit I)
          (nhds 0) := by
        have h4 := (tendsto_const_nhds (x := c)).sub
          ((CStarAlgebra.increasingApproximateUnit I).tendsto_mul_right c)
        simpa only [sub_self, norm_zero, mul_zero] using h4.norm.const_mul ‖a‖
      refine squeeze_zero (fun u ↦ apply_nonneg p _) (fun u ↦ ?_) h3
      have h5 : rightUnitizationAction A D (1 - (i u : Unitization ℂ D))
          (LinearMap.lTensor A (i : I →ₗ[ℂ] D) (a ⊗ₜ c)) = a ⊗ₜ i (c - u * c) := by
        rw [LinearMap.lTensor_tmul, rightUnitizationAction_tmul, map_sub, map_one,
          LinearMap.sub_apply, Module.End.one_apply]
        change a ⊗ₜ[ℂ] (i c - unitizationAction D (i u : Unitization ℂ D) (i c)) = _
        rw [unitizationAction_inr, map_sub, map_mul]
      rw [h5]
      exact (hp.tmul_le _ _).trans (mul_le_mul_of_nonneg_left
        (NonUnitalStarAlgHom.norm_apply_le i _) (norm_nonneg a))
  obtain ⟨u, hu, hu0, hu1⟩ := ((h2 w).eventually (gt_mem_nhds hε)).and
    ((CStarAlgebra.increasingApproximateUnit I).eventually_nonneg.and
      (CStarAlgebra.increasingApproximateUnit I).eventually_norm) |>.exists
  let c : Unitization ℂ D := 1 - (i u : Unitization ℂ D)
  have hc : ‖c‖ ≤ 1 := norm_one_sub_inr_le (map_nonneg i hu0)
    ((NonUnitalStarAlgHom.norm_apply_le i u).trans hu1)
  have hpc (z : A ⊗[ℂ] D) : p (rightUnitizationAction A D c z) ≤ p z :=
    (hp.right_le c z).trans ((mul_le_mul_of_nonneg_right hc (apply_nonneg p z)).trans_eq
      (one_mul _))
  refine ⟨rightUnitizationAction A D c x - x, ?_, ?_⟩
  · -- The correction belongs to the kernel.
    have h3 (x : A ⊗[ℂ] D) :
        TensorProduct.map ((NonUnitalStarAlgHom.id ℂ A : A →⋆ₙₐ[ℂ] A) : A →ₗ[ℂ] A) (q : D →ₗ[ℂ] Q)
          (rightUnitizationAction A D (i u : Unitization ℂ D) x) = 0 := by
      induction x with
      | zero => simp only [map_zero]
      | add x x' h h' => simp only [map_add, h, h', add_zero]
      | tmul a d =>
        rw [rightUnitizationAction_tmul, unitizationAction_inr, TensorProduct.map_tmul]
        change a ⊗ₜ[ℂ] q (i u * d) = 0
        rw [map_mul, (hexact _).mpr ⟨u, rfl⟩, zero_mul, TensorProduct.tmul_zero]
    have h4 : rightUnitizationAction A D c x - x =
        -rightUnitizationAction A D (i u : Unitization ℂ D) x := by
      rw [map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply, sub_sub_cancel_left]
    rw [h4, map_neg, h3, neg_zero]
  · rw [add_sub_cancel]
    let y := rightUnitizationAction A D c x
    let w₁ := LinearMap.lTensor A (i : I →ₗ[ℂ] D) w
    have h3 : p y * p y = p (y * star y) := by
      have h4 := hp.map_star_mul_self (star y)
      rw [star_star, hp.map_star] at h4
      exact h4.symm
    calc p y * p y = p (rightUnitizationAction A D c (x * star y)) := by
          rw [h3, rightUnitizationAction_mul]
      _ ≤ p (x * star y) := hpc _
      _ = p (y * star x) := by
          rw [← hp.map_star, star_mul, star_star]
      _ = p (rightUnitizationAction A D c (x * star x)) := by rw [rightUnitizationAction_mul]
      _ = p (rightUnitizationAction A D c (x * star x + w₁) - rightUnitizationAction A D c w₁) := by
          rw [map_add, add_sub_cancel_right]
      _ ≤ p (rightUnitizationAction A D c (x * star x + w₁)) +
            p (rightUnitizationAction A D c w₁) := map_sub_le_add p _ _
      _ ≤ p (x * star x + w₁) + ε := add_le_add (hpc _) hu.le

end Nuclearity

end Toolkit.Foundations.Operator
