module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Almost invariant vectors of an amenable group

Let Γ be a discrete group with a left invariant mean on its bounded real functions. For every finite
set of group elements and every ε > 0 the left regular representation has a unit vector in ℓ²(Γ)
that these elements move by less than ε. If a nonzero vector of ℓ²(Γ) is invariant, Γ is finite.
Hence an amenable discrete group with property (T) is finite (B. Bekka, P. de la Harpe and A.
Valette, *Kazhdan's Property (T)* (2008), Theorem 1.1.6).

The proof of the first statement is Day's. If no finitely supported probability is almost invariant
in ℓ¹(Γ), the Hahn–Banach theorem gives bounded functions φ_g for g in the finite set with
Σ_g (φ_g(gx) - φ_g(x)) ≥ c > 0 for every x. The invariant mean of the left-hand side is zero. The
square root of an almost invariant probability is an almost invariant unit vector.
-/

@[expose] public section

open scoped ENNReal

namespace Toolkit.Foundations.Operator

variable {Γ : Type*} [Group Γ]

/-- **Day's theorem**: if [a mean on the bounded functions of Γ](hyp:m,h1,hpos) is [left
invariant](hyp:hinv), then for [finitely many group elements](hyp:Q) and [ε > 0](hyp:hε) [some
finitely supported probability on Γ is moved by less than ε in ℓ¹ by each of them](goal). -/
theorem exists_almost_invariant_probability [DecidableEq Γ]
    (m : lp (fun _ : Γ ↦ ℝ) ∞ →L[ℝ] ℝ) (h1 : m 1 = 1)
    (hpos : ∀ f : lp (fun _ : Γ ↦ ℝ) ∞, (∀ g, 0 ≤ f g) → 0 ≤ m f)
    (hinv : ∀ (g : Γ) (f h : lp (fun _ : Γ ↦ ℝ) ∞), (∀ t, h t = f (g⁻¹ * t)) → m h = m f)
    (Q : Finset Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Γ → ℝ, (∀ x, 0 ≤ p x) ∧ p.support.Finite ∧ HasSum p 1 ∧
      ∀ g ∈ Q, Summable (fun x ↦ |p (g⁻¹ * x) - p x|) ∧ ∑' x, |p (g⁻¹ * x) - p x| < ε := by
  let E := Q → lp (fun _ : Γ ↦ ℝ) 1
  let v : Γ → E := fun x g ↦ lp.single 1 (g.1 * x) (1 : ℝ) - lp.single 1 x (1 : ℝ)
  -- Zero is a limit of convex combinations of the vectors v x.
  have h0 : (0 : E) ∈ closure (convexHull ℝ (Set.range v)) := by
    by_contra hn
    obtain ⟨L, u, hu, hL⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _).closure
      isClosed_closure hn
    rw [map_zero] at hu
    have hLv (x : Γ) : u < L (v x) := hL _ (subset_closure (subset_convexHull ℝ _ ⟨x, rfl⟩))
    -- The components of the functional are bounded functions.
    let φ₀ : Q → Γ → ℝ := fun g x ↦ L (Pi.single g (lp.single 1 x (1 : ℝ)))
    have hφ (g : Q) : Memℓp (φ₀ g) ∞ := by
      refine memℓp_infty ⟨‖L‖, ?_⟩
      rintro _ ⟨x, rfl⟩
      refine (L.le_opNorm _).trans ?_
      have h2 : ‖(Pi.single g (lp.single 1 x (1 : ℝ)) : E)‖ ≤ 1 := by
        rw [Pi.norm_single, lp.norm_single (by norm_num), norm_one]
      simpa using mul_le_mul_of_nonneg_left h2 (norm_nonneg L)
    let φ : Q → lp (fun _ : Γ ↦ ℝ) ∞ := fun g ↦ ⟨φ₀ g, hφ g⟩
    have htr (g : Q) : Memℓp (fun x ↦ φ₀ g (g.1 * x)) ∞ := by
      obtain ⟨C, hC⟩ := memℓp_infty_iff.mp (hφ g)
      refine memℓp_infty ⟨C, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact hC ⟨g.1 * x, rfl⟩
    let ψ : Q → lp (fun _ : Γ ↦ ℝ) ∞ := fun g ↦ ⟨fun x ↦ φ₀ g (g.1 * x), htr g⟩
    have hψ (g : Q) : m (ψ g) = m (φ g) := hinv g.1⁻¹ (φ g) (ψ g) fun t ↦ by
      rw [inv_inv]
    have hsum (x : Γ) : L (v x) = ∑ g, (φ₀ g (g.1 * x) - φ₀ g x) := by
      have h2 : v x = ∑ g, Pi.single g (v x g) := (Finset.univ_sum_single (v x)).symm
      rw [h2, map_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      simp only [φ₀, v, Pi.single_sub, map_sub]
    have h3 : 0 ≤ m (∑ g, (ψ g - φ g) - u • 1) := by
      refine hpos _ fun x ↦ ?_
      have h4 : (∑ g, (ψ g - φ g) - u • 1 : lp (fun _ : Γ ↦ ℝ) ∞) x = L (v x) - u := by
        rw [hsum, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
          Pi.smul_apply, lp.infty_coeFn_one, Pi.one_apply, smul_eq_mul, mul_one]
        rfl
      rw [h4]
      exact (sub_pos.mpr (hLv x)).le
    rw [map_sub, map_smul, h1, map_sum] at h3
    simp only [map_sub, hψ, sub_self, Finset.sum_const_zero, smul_eq_mul, mul_one, zero_sub] at h3
    linarith
  obtain ⟨y, hy, hyε⟩ := Metric.mem_closure_iff.mp h0 ε hε
  rw [convexHull_eq] at hy
  obtain ⟨ι, t, w, z, hw, hw1, hz, rfl⟩ := hy
  choose! x hx using hz
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, dist_zero_left] at hyε
  let p : Γ → ℝ := fun a ↦ ∑ i ∈ t, w i * if a = x i then 1 else 0
  have hp (g a : Γ) : p (g⁻¹ * a) = ∑ i ∈ t, w i * if a = g * x i then 1 else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [inv_mul_eq_iff_eq_mul]
  refine ⟨p, fun a ↦ Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (by split_ifs <;> simp),
    (t.image x).finite_toSet.subset fun a ha ↦ ?_, ?_, fun g hg ↦ ?_⟩
  · obtain ⟨i, hi, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    have h3 : a = x i := by
      by_contra h
      exact h2 (by rw [if_neg h, mul_zero])
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hi, h3.symm⟩)
  · have h2 : HasSum p (∑ i ∈ t, w i * 1) :=
      hasSum_sum fun i _ ↦ (hasSum_ite_eq (x i) (1 : ℝ)).mul_left (w i)
    simpa [hw1] using h2
  · let q : lp (fun _ : Γ ↦ ℝ) 1 := (∑ i ∈ t, w i • z i) ⟨g, hg⟩
    have hq (a : Γ) : q a = p (g⁻¹ * a) - p a := by
      have hq0 : q = ∑ i ∈ t, w i • z i ⟨g, hg⟩ :=
        Finset.sum_apply (⟨g, hg⟩ : Q) t fun i ↦ w i • z i
      rw [hp, ← Finset.sum_sub_distrib, hq0, lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← hx i hi, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub]
      simp only [v]
      rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply, lp.single_apply, Pi.single_apply,
        Pi.single_apply]
    have hq1 := lp.hasSum_norm (p := 1) (by norm_num) q
    simp only [ENNReal.toReal_one, Real.rpow_one, hq, Real.norm_eq_abs] at hq1
    refine ⟨hq1.summable, ?_⟩
    rw [hq1.tsum_eq]
    exact (norm_le_pi_norm _ (⟨g, hg⟩ : Q)).trans_lt hyε

/-- [Translation of the variable by g⁻¹](hyp:g), as [a linear isometry of ℓ²(Γ)](goal). -/
noncomputable def lTwoTranslate (g : Γ) : lp (fun _ : Γ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : Γ ↦ ℂ) 2 where
  toFun f := ⟨fun x ↦ f (g⁻¹ * x), by
    refine memℓp_gen ?_
    exact (Equiv.mulLeft g⁻¹).summable_iff.mpr ((lp.memℓp f).summable (by norm_num))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    change ‖(⟨_, _⟩ : lp (fun _ : Γ ↦ ℂ) 2)‖ = _
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1
    exact (Equiv.mulLeft g⁻¹).tsum_eq fun x ↦ ‖f x‖ ^ (2 : ℝ≥0∞).toReal

lemma lTwoTranslate_apply (g : Γ) (f : lp (fun _ : Γ ↦ ℂ) 2) (x : Γ) :
    lTwoTranslate g f x = f (g⁻¹ * x) := rfl

variable (Γ) in
/-- The [left regular representation](goal) of [a discrete group](hyp:Γ) on ℓ²(Γ). -/
noncomputable def lTwoRegular :
    Γ →* (lp (fun _ : Γ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : Γ ↦ ℂ) 2) where
  toFun g := LinearIsometryEquiv.ofSurjective (lTwoTranslate g) fun f ↦
    ⟨lTwoTranslate g⁻¹ f, by ext x; simp [lTwoTranslate_apply]⟩
  map_one' := by
    ext f x
    change f (1⁻¹ * x) = f x
    rw [inv_one, one_mul]
  map_mul' g h := by
    ext f x
    change f ((g * h)⁻¹ * x) = f (h⁻¹ * (g⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]

lemma lTwoRegular_apply (g : Γ) (f : lp (fun _ : Γ ↦ ℂ) 2) (x : Γ) :
    lTwoRegular Γ g f x = f (g⁻¹ * x) := rfl

/-- If [a nonzero vector of ℓ²(Γ)](hyp:h0) is [invariant under the left regular
representation](hyp:h), then [the group is finite](goal). -/
theorem finite_of_invariant_lTwo {f : lp (fun _ : Γ ↦ ℂ) 2} (h0 : f ≠ 0)
    (h : ∀ g, lTwoRegular Γ g f = f) : Finite Γ := by
  have h1 (x : Γ) : f x = f 1 := by
    have h2 := congrArg (fun u : lp (fun _ : Γ ↦ ℂ) 2 ↦ u x) (h x)
    simpa [lTwoRegular_apply] using h2.symm
  have h2 : f 1 ≠ 0 := fun h3 ↦ h0 (lp.ext (funext fun x ↦ (h1 x).trans h3))
  have h3 : Summable fun _ : Γ ↦ ‖f 1‖ ^ (2 : ℝ≥0∞).toReal := by
    simpa only [h1] using (lp.memℓp f).summable (p := 2) (by norm_num)
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  have h4 := (summable_const_iff _).mp h3
  rw [Real.rpow_eq_zero (norm_nonneg _) (by norm_num), norm_eq_zero] at h4
  exact h2 h4

/-- **Almost invariant vectors**: if [a mean on the bounded functions of Γ](hyp:m,h1,hpos) is [left
invariant](hyp:hinv), then for [finitely many group elements](hyp:Q) and [ε > 0](hyp:hε) [some unit
vector of ℓ²(Γ) is moved by less than ε by each of them](goal). -/
theorem exists_almost_invariant_unit_vector
    (m : lp (fun _ : Γ ↦ ℝ) ∞ →L[ℝ] ℝ) (h1 : m 1 = 1)
    (hpos : ∀ f : lp (fun _ : Γ ↦ ℝ) ∞, (∀ g, 0 ≤ f g) → 0 ≤ m f)
    (hinv : ∀ (g : Γ) (f h : lp (fun _ : Γ ↦ ℝ) ∞), (∀ t, h t = f (g⁻¹ * t)) → m h = m f)
    (Q : Finset Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : lp (fun _ : Γ ↦ ℂ) 2, ‖ξ‖ = 1 ∧ ∀ g ∈ Q, ‖lTwoRegular Γ g ξ - ξ‖ < ε := by
  classical
  obtain ⟨p, hp0, _, hp1, hp⟩ :=
    exists_almost_invariant_probability m h1 hpos hinv Q (by positivity : 0 < ε ^ 2)
  have hsq (x : Γ) : ‖((√(p x) : ℝ) : ℂ)‖ ^ (2 : ℝ≥0∞).toReal = p x := by
    rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hp0 x)]
  let ξ : lp (fun _ : Γ ↦ ℂ) 2 := ⟨fun x ↦ ((√(p x) : ℝ) : ℂ), memℓp_gen (by
    simpa only [hsq] using hp1.summable)⟩
  have hξ (x : Γ) : ξ x = ((√(p x) : ℝ) : ℂ) := rfl
  refine ⟨ξ, ?_, fun g hg ↦ ?_⟩
  · have h2 := lp.hasSum_norm (p := 2) (by norm_num) ξ
    simp only [hξ, hsq] at h2
    have h3 := h2.unique hp1
    rw [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h3
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ξ) two_ne_zero).mp h3
  · have h2 := lp.hasSum_norm (p := 2) (by norm_num) (lTwoRegular Γ g ξ - ξ)
    obtain ⟨h3, h4⟩ := hp g hg
    have h5 : ‖lTwoRegular Γ g ξ - ξ‖ ^ (2 : ℝ≥0∞).toReal ≤ ∑' x, |p (g⁻¹ * x) - p x| := by
      refine hasSum_le (fun x ↦ ?_) h2 h3.hasSum
      rw [lp.coeFn_sub, Pi.sub_apply, lTwoRegular_apply, hξ, hξ, ← Complex.ofReal_sub,
        ENNReal.toReal_ofNat, Real.rpow_ofNat, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      -- (√a - √b)² ≤ |a - b|
      have h6 := Real.sq_sqrt (hp0 (g⁻¹ * x))
      have h7 := Real.sq_sqrt (hp0 x)
      have h8 := Real.sqrt_nonneg (p (g⁻¹ * x))
      have h9 := Real.sqrt_nonneg (p x)
      rcases le_total (√(p x)) (√(p (g⁻¹ * x))) with h10 | h10
      · refine le_trans ?_ (le_abs_self _)
        nlinarith
      · refine le_trans ?_ (neg_le_abs (p (g⁻¹ * x) - p x))
        nlinarith
    rw [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h5
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (h5.trans_lt h4)

end Toolkit.Foundations.Operator
