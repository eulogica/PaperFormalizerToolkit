module

public import Papers.DixmierSpectra260926319v2.Certificate.RegularCrossedExactness
public import Toolkit.Foundations.Operator.SchurMultiplier
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

/-!
# Exactness from kernels of positive type with finite support

Let Γ be a discrete group with finite kernels of positive type. Multiplication of the entries by
such a kernel k defines a contraction θ on each reduced crossed product by Γ. It takes an element x
with the coefficients a(g) to a finite sum of operators D(g) a(g) u(g), so it depends only on
finitely many coefficients, and θ(x) is close to x if k is close to 1 on a large finite set. If the
image of x in the crossed product of a quotient vanishes, then its coefficients lie in the ideal, so
x is a limit of the products of x with elements of the ideal. Hence the reduced crossed products by
Γ preserve exact sequences. -/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator
open scoped CStarAlgebra

universe u v w

namespace FaithfulRegularSystem

variable {Γ A : Type*} [Group Γ] [DecidableEq Γ] [NonUnitalCStarAlgebra A]
  (s : FaithfulRegularSystem Γ A)

/-- The coefficients of a finite sum are bounded by its norm. -/
lemma norm_apply_le_norm_finite (a : Γ →₀ A) (g : Γ) : ‖a g‖ ≤ ‖s.finite a‖ := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  let K : Finset Γ := {1, g⁻¹}
  have h1 : coefficientSection s.action a K ⟨1, by simp [K]⟩ ⟨g⁻¹, by simp [K]⟩ = a g := by
    change s.action (1 : Γ)⁻¹ (a (1 * (g⁻¹)⁻¹)) = a g
    rw [inv_one, map_one, one_mul, inv_inv]
    rfl
  rw [← h1]
  exact (CStarMatrix.norm_entry_le_norm).trans
    (norm_coefficientSection_le s.action s.faithful a K)

/-- The coefficient at a group element, as a contraction of the reduced crossed product. -/
def coefficient (g : Γ) : s.Algebra →L[ℂ] A :=
  (Finsupp.lapply g : (Γ →₀ A) →ₗ[ℂ] A).extendOfNorm s.finite

lemma coefficient_finite (g : Γ) (a : Γ →₀ A) : s.coefficient g (s.finite a) = a g :=
  LinearMap.extendOfNorm_eq s.denseRange_finite ⟨1, fun a ↦ by
    rw [one_mul]
    exact s.norm_apply_le_norm_finite a g⟩ a

section Kernel

variable {k : Γ → Γ → ℝ} (hk : IsPositiveKernelOn k Set.univ) (hk1 : ∀ s, k s s = 1)

/-- The diagonal operator with the entries k(t, g⁻¹t). -/
def kernelDiagonal (g : Γ) : RegularHilbertL2 Γ s.H →L[ℂ] RegularHilbertL2 Γ s.H :=
  regularOperatorDiagonal (fun t : Γ ↦ (k t (g⁻¹ * t) : ℂ) • ContinuousLinearMap.id ℂ s.H) 1
    zero_le_one fun t ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_one₀ (hk.abs_le_one (fun p _ ↦ hk1 p) (Set.mem_univ _) (Set.mem_univ _))
        (norm_nonneg _) ContinuousLinearMap.norm_id_le

/-- Multiplication of the entries of a finite sum by the kernel. -/
def kernelMul : (Γ →₀ A) →ₗ[ℂ] (RegularHilbertL2 Γ s.H →L[ℂ] RegularHilbertL2 Γ s.H) :=
  Finsupp.lsum ℂ fun g ↦ (LinearMap.mulLeft ℂ (s.kernelDiagonal hk hk1 g)).comp
    ((regularHilbertFiniteOperator s.action s.representation).comp (Finsupp.lsingle g))

lemma kernelMul_apply (a : Γ →₀ A) : s.kernelMul hk hk1 a =
    ∑ g ∈ a.support, s.kernelDiagonal hk hk1 g * (s.monomial g (a g)).val := by
  rw [kernelMul, Finsupp.lsum_apply]
  exact Finset.sum_congr rfl fun g _ ↦ congrArg (fun T ↦ s.kernelDiagonal hk hk1 g * T)
    (regularHilbertFiniteOperator_single s.action s.representation g (a g))

lemma kernelMul_eval (a : Γ →₀ A) (F : RegularHilbertL2 Γ s.H) (t : Γ) :
    regularEval t (s.kernelMul hk hk1 a F) = ∑ g ∈ a.support,
      ((k t (g⁻¹ * t) : ℂ) • regularEntry s.action s.representation a t g)
        (regularEval (g⁻¹ * t) F) := by
  rw [kernelMul_apply, sum_apply, map_sum]
  rfl

/-- **Multiplication by the kernel is contractive.** -/
theorem norm_kernelMul_le (a : Γ →₀ A) : ‖s.kernelMul hk hk1 a‖ ≤ ‖s.finite a‖ := by
  have h1 := s.kernelMul_eval hk hk1 a
  have h2 : ∀ t g, g ∉ a.support →
      ((k t (g⁻¹ * t) : ℂ) • regularEntry s.action s.representation a t g) = 0 := fun t g hg ↦ by
    rw [regularEntry_eq_zero s.action s.representation a t g hg, smul_zero]
  generalize s.kernelMul hk hk1 a = T at h1 ⊢
  refine norm_le_of_sectionMatrix (V := RegularHilbertL2 Γ s.H) (val := regularEval) (T := T)
    (S := a.support)
    (b := fun t g ↦ (k t (g⁻¹ * t) : ℂ) • regularEntry s.action s.representation a t g)
    hasSum_norm_regularEval h2 h1 (norm_nonneg _) fun K ↦ ?_
  let M : CStarMatrix K K (s.H →L[ℂ] s.H) :=
    sectionMatrix (regularEntry s.action s.representation a) K
  let k' : Matrix K K ℝ := Matrix.of fun x y ↦ k x y
  have hk' : k'.PosSemidef := hk.posSemidef (fun x : K ↦ (x : Γ)) fun _ ↦ Set.mem_univ _
  have h3 : sectionMatrix (fun t g ↦ (k t (g⁻¹ * t) : ℂ) •
      regularEntry s.action s.representation a t g) K =
      CStarMatrix.ofMatrix fun x y : K ↦ (k' x y : ℂ) • M x y := by
    refine CStarMatrix.ext fun x y ↦ ?_
    change (k x ((x * (y : Γ)⁻¹)⁻¹ * x) : ℂ) • M x y = (k x y : ℂ) • M x y
    rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
  rw [h3]
  refine (norm_schurMul_le hk' (fun x ↦ hk1 x) M).trans ?_
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  rw [norm_matrixOperatorFun_regularEntry s.action s.faithful]
  exact norm_coefficientSection_le s.action s.faithful a K

/-- Multiplication of the entries of an element of the reduced crossed product by the kernel. -/
def kernelMap : s.Algebra →L[ℂ] (RegularHilbertL2 Γ s.H →L[ℂ] RegularHilbertL2 Γ s.H) :=
  (s.kernelMul hk hk1).extendOfNorm s.finite

lemma kernelMap_finite (a : Γ →₀ A) :
    s.kernelMap hk hk1 (s.finite a) = s.kernelMul hk hk1 a :=
  LinearMap.extendOfNorm_eq s.denseRange_finite ⟨1, fun a ↦ by
    rw [one_mul]
    exact s.norm_kernelMul_le hk hk1 a⟩ a

lemma norm_kernelMap_le (x : s.Algebra) : ‖s.kernelMap hk hk1 x‖ ≤ ‖x‖ := by
  refine DenseRange.induction_on (p := fun x ↦ ‖s.kernelMap hk hk1 x‖ ≤ ‖x‖) s.denseRange_finite x
    (isClosed_le (ContinuousLinearMap.continuous _).norm continuous_norm) fun a ↦ ?_
  rw [kernelMap_finite]
  exact s.norm_kernelMul_le hk hk1 a

/-- **A kernel with finite support depends on finitely many coefficients.** -/
theorem kernelMap_eq_sum {F : Finset Γ} (hF : ∀ t g, k t (g⁻¹ * t) ≠ 0 → g ∈ F) (x : s.Algebra) :
    s.kernelMap hk hk1 x =
      ∑ g ∈ F, s.kernelDiagonal hk hk1 g * (s.monomial g (s.coefficient g x)).val := by
  have hD (g : Γ) (hg : g ∉ F) : s.kernelDiagonal hk hk1 g = 0 := by
    refine ContinuousLinearMap.ext fun F' ↦ lp.ext (funext fun t ↦ ?_)
    change (k t (g⁻¹ * t) : ℂ) • F' t = 0
    rw [not_not.mp fun h ↦ hg (hF t g h), Complex.ofReal_zero, zero_smul]
  refine DenseRange.induction_on (p := fun x ↦ s.kernelMap hk hk1 x =
    ∑ g ∈ F, s.kernelDiagonal hk hk1 g * (s.monomial g (s.coefficient g x)).val)
    s.denseRange_finite x (isClosed_eq (ContinuousLinearMap.continuous _) ?_) fun a ↦ ?_
  · exact continuous_finsetSum _ fun g _ ↦ continuous_const.mul (continuous_subtype_val.comp
      ((s.continuous_monomial g).comp (ContinuousLinearMap.continuous _)))
  · rw [kernelMap_finite, kernelMul_apply]
    simp only [coefficient_finite]
    have h0 (g : Γ) : (s.monomial g 0).val = 0 := by
      rw [← finite_single, Finsupp.single_zero, map_zero]
      rfl
    calc ∑ g ∈ a.support, s.kernelDiagonal hk hk1 g * (s.monomial g (a g)).val
        = ∑ g ∈ a.support ∪ F, s.kernelDiagonal hk hk1 g * (s.monomial g (a g)).val :=
          Finset.sum_subset Finset.subset_union_left fun g _ hg ↦ by
            rw [Finsupp.notMem_support_iff.mp hg, h0, mul_zero]
      _ = _ := (Finset.sum_subset Finset.subset_union_right fun g _ hg ↦ by
            rw [hD g hg, zero_mul]).symm

lemma norm_monomial_le (g : Γ) (a : A) : ‖s.monomial g a‖ ≤ ‖a‖ := by
  change ‖regularHilbertCoefficient s.action s.representation a * regularHilbertShift g‖ ≤ ‖a‖
  refine (norm_mul_le _ _).trans ((mul_le_mul (norm_regularOperatorDiagonal_le _ _ _ _) ?_
    (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _))
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun F ↦ ?_
  rw [one_mul]
  exact ((regularHilbertL2ReindexIso (H := s.H) (Equiv.mulLeft g⁻¹)).norm_map F).le

/-- A kernel which is close to 1 on the support of a finite sum almost preserves it. -/
lemma norm_finite_sub_kernelMul_le (a : Γ →₀ A) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ t, ∀ g ∈ a.support, 1 - ε ≤ k t (g⁻¹ * t)) :
    ‖(s.finite a).val - s.kernelMul hk hk1 a‖ ≤ ε * ∑ g ∈ a.support, ‖a g‖ := by
  have h1 : (s.finite a).val - s.kernelMul hk hk1 a = ∑ g ∈ a.support,
      (1 - s.kernelDiagonal hk hk1 g) * (s.monomial g (a g)).val := by
    rw [kernelMul_apply, finite_eq_sum, AddSubmonoidClass.coe_finsetSum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [sub_mul, one_mul]
  rw [h1, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun g hg ↦ (norm_mul_le _ _).trans
    (mul_le_mul ?_ (s.norm_monomial_le g (a g)) (norm_nonneg _) hε)
  have h2 (t : Γ) : ‖((1 - k t (g⁻¹ * t) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ s.H‖ ≤ ε := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans ?_
    have h3 := (abs_le.mp (hk.abs_le_one (fun p _ ↦ hk1 p) (Set.mem_univ t)
      (Set.mem_univ (g⁻¹ * t)))).2
    rw [abs_of_nonneg (by linarith)]
    linarith [h t g hg]
  have h3 : 1 - s.kernelDiagonal hk hk1 g = regularOperatorDiagonal (fun t : Γ ↦
      ((1 - k t (g⁻¹ * t) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ s.H) ε hε h2 := by
    refine ContinuousLinearMap.ext fun F ↦ lp.ext (funext fun t ↦ ?_)
    change F t - (k t (g⁻¹ * t) : ℂ) • F t = ((1 - k t (g⁻¹ * t) : ℝ) : ℂ) • F t
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  rw [h3]
  exact norm_regularOperatorDiagonal_le _ _ _ _

end Kernel

/-- For a group with finite kernels, the contractions given by the kernels approximate the elements
of the reduced crossed product. -/
theorem exists_kernelMap_sub_lt (hΓ : HasFiniteKernels Γ) (x : s.Algebra) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : Γ → Γ → ℝ) (hk : IsPositiveKernelOn k Set.univ) (hk1 : ∀ s, k s s = 1) (F : Finset Γ),
      (∀ t g, k t (g⁻¹ * t) ≠ 0 → g ∈ F) ∧ ‖x.val - s.kernelMap hk hk1 x‖ < ε := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp (s.denseRange_finite x) _ hε3
  rw [dist_eq_norm] at ha
  let c := ∑ g ∈ a.support, ‖a g‖
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hδ : 0 < ε / 3 / (c + 1) := by positivity
  obtain ⟨k, F, hk, hk1, hkE, hkF⟩ := hΓ a.support _ hδ
  refine ⟨k, hk, hk1, F, hkF, ?_⟩
  have h1 := s.norm_finite_sub_kernelMul_le hk hk1 a hδ.le hkE
  have h2 : ε / 3 / (c + 1) * c ≤ ε / 3 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  have h3 := s.norm_kernelMap_le hk hk1 (s.finite a - x)
  rw [map_sub, kernelMap_finite, norm_sub_rev (s.finite a) x] at h3
  have h4 : x.val - s.kernelMap hk hk1 x = (x - s.finite a).val +
      ((s.finite a).val - s.kernelMul hk hk1 a) +
      (s.kernelMul hk hk1 a - s.kernelMap hk hk1 x) := by
    rw [AddSubgroupClass.coe_sub]
    abel
  rw [h4]
  have h5 : ‖(x - s.finite a).val‖ < ε / 3 := ha
  calc _ ≤ ‖(x - s.finite a).val‖ + ‖(s.finite a).val - s.kernelMul hk hk1 a‖ +
        ‖s.kernelMul hk hk1 a - s.kernelMap hk hk1 x‖ := norm_add₃_le
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

variable {s} {B : Type*} [NonUnitalCStarAlgebra B] {t : FaithfulRegularSystem Γ B}
  {f : A →⋆ₙₐ[ℂ] B}

/-- The coefficients of the image under an induced map. -/
lemma coefficient_map {F : s.Algebra →⋆ₙₐ[ℂ] t.Algebra}
    (hF : ∀ a, F (s.finite a) = t.finite (a.mapRange f (map_zero f))) (g : Γ) (x : s.Algebra) :
    t.coefficient g (F x) = f (s.coefficient g x) := by
  refine DenseRange.induction_on (p := fun x ↦ t.coefficient g (F x) = f (s.coefficient g x))
    s.denseRange_finite x (isClosed_eq ?_ ?_) fun a ↦ ?_
  · exact (ContinuousLinearMap.continuous _).comp (map_continuous F)
  · exact (map_continuous f).comp (ContinuousLinearMap.continuous _)
  · rw [hF, coefficient_finite, coefficient_finite, Finsupp.mapRange_apply]

omit [DecidableEq Γ] in
/-- The translates of an approximate unit are approximate units. -/
lemma tendsto_mul_action [PartialOrder A] [StarOrderedRing A] (α : Γ →* (A →⋆ₙₐ[ℂ] A)) (g : Γ)
    (b : A) : Filter.Tendsto (fun e ↦ b * α g e) (CStarAlgebra.approximateUnit A) (nhds b) := by
  have h2 (a : A) : α g (α g⁻¹ a) = a := by
    change (α g * α g⁻¹) a = a
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  have h3 := ((map_continuous (α g)).tendsto _).comp
    ((CStarAlgebra.increasingApproximateUnit A).tendsto_mul_left (α g⁻¹ b))
  rw [h2] at h3
  refine h3.congr fun e ↦ ?_
  change α g (α g⁻¹ b * e) = _
  rw [map_mul, h2]

/-- A finite sum of monomials with coefficients in the ideal is almost fixed by the approximate unit
of the ideal. -/
lemma tendsto_sum_mul [PartialOrder A] [StarOrderedRing A] (hf : s.Equivariant t f)
    {F : s.Algebra →⋆ₙₐ[ℂ] t.Algebra} (hF : s.IsInducedMap t f F) (E : Finset Γ) (b : Γ → A)
    (D : Γ → RegularHilbertL2 Γ t.H →L[ℂ] RegularHilbertL2 Γ t.H) :
    Filter.Tendsto (fun e ↦ (∑ g ∈ E, D g * (t.monomial g (f (b g))).val) *
      (F (s.monomial 1 e)).val) (CStarAlgebra.approximateUnit A)
      (nhds (∑ g ∈ E, D g * (t.monomial g (f (b g))).val)) := by
  have h3 (e : A) : (∑ g ∈ E, D g * (t.monomial g (f (b g))).val) * (F (s.monomial 1 e)).val =
      ∑ g ∈ E, D g * (t.monomial g (f (b g * s.action g e))).val := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [mul_assoc]
    refine congrArg (D g * ·) ?_
    have h4 : t.monomial g (f (b g)) * F (s.monomial 1 e) =
        t.monomial g (f (b g * s.action g e)) := by
      rw [hF, monomial_mul, mul_one, map_mul, hf]
    exact congrArg Subtype.val h4
  simp only [h3]
  refine tendsto_finsetSum _ fun g _ ↦ tendsto_const_nhds.mul ?_
  exact ((continuous_subtype_val.comp ((t.continuous_monomial g).comp
    (map_continuous f))).tendsto _).comp (tendsto_mul_action s.action g (b g))

/-- The estimate for an element which is close to a sum almost fixed by an approximate unit. -/
lemma norm_sub_mul_lt {W : Type*} [NormedRing W] {x θ T : W} {ε : ℝ} (h1 : ‖x - θ‖ < ε / 3)
    (h2 : ‖θ * T - θ‖ < ε / 3) (hT : ‖T‖ ≤ 1) : ‖x - x * T‖ < ε := by
  have h3 : x - x * T = (x - θ) - (x - θ) * T - (θ * T - θ) := by
    rw [sub_mul]
    abel
  rw [h3]
  have h4 : ‖(x - θ) * T‖ ≤ ‖x - θ‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hT)
  have h5 := norm_sub_le (x - θ - (x - θ) * T) (θ * T - θ)
  have h6 := norm_sub_le (x - θ) ((x - θ) * T)
  linarith

/-- **Elements with coefficients in an ideal**: for a group with finite kernels, an element of the
reduced crossed product whose coefficients lie in an invariant ideal belongs to the crossed product
of the ideal. -/
theorem mem_range_of_coefficients (hΓ : HasFiniteKernels Γ) (hf : s.Equivariant t f)
    {F : s.Algebra →⋆ₙₐ[ℂ] t.Algebra} (hF : s.IsInducedMap t f F)
    (hideal : ∀ y z, y * F z ∈ Set.range F) (x : t.Algebra)
    (hx : ∀ g, t.coefficient g x ∈ Set.range f) : x ∈ Set.range F := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  choose b hb using hx
  have hcl : closure (Set.range F) = Set.range F := (isClosed_range_starHom F).closure_eq
  rw [← hcl]
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨k, hk, hk1, E, hkE, hkx⟩ := t.exists_kernelMap_sub_lt hΓ x hε3
  have hθ : t.kernelMap hk hk1 x =
      ∑ g ∈ E, t.kernelDiagonal hk hk1 g * (t.monomial g (f (b g))).val := by
    rw [t.kernelMap_eq_sum hk hk1 hkE]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [hb]
  rw [hθ] at hkx
  obtain ⟨e, he1, he2⟩ := ((CStarAlgebra.increasingApproximateUnit A).eventually_norm.and
    (Metric.tendsto_nhds.mp (tendsto_sum_mul hf hF E b (t.kernelDiagonal hk hk1)) _ hε3)).exists
  rw [dist_eq_norm] at he2
  have hT1 : ‖(F (s.monomial 1 e)).val‖ ≤ 1 :=
    (NonUnitalStarAlgHom.norm_apply_le F _).trans ((s.norm_monomial_le 1 e).trans he1)
  exact ⟨_, hideal x (s.monomial 1 e), (dist_eq_norm _ _).trans_lt (norm_sub_mul_lt hkx he2 hT1)⟩

end FaithfulRegularSystem

/-- **Exactness from finite kernels**: if a discrete group has finite kernels of positive type, then
the reduced crossed products by the group preserve short exact sequences. -/
theorem regularDiscreteGroupExact_of_hasFiniteKernels {Γ : Type u} [Group Γ] [DecidableEq Γ]
    (hΓ : HasFiniteKernels Γ) : RegularDiscreteGroupExact.{u, v, w} Γ := by
  intro I D Q _ _ _ sI sD sQ i q hi hq ⟨hinj, hsurj, hker⟩
  obtain ⟨iR, hiR⟩ := hi.exists_map
  obtain ⟨qR, hqR⟩ := hq.exists_map
  refine ⟨iR, qR, .of_finite hiR, .of_finite hqR, hi.injective_map hinj hiR,
    sD.surjective_map hsurj hqR, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · refine FaithfulRegularSystem.mem_range_of_coefficients hΓ hi (.of_finite hiR) (fun y z ↦ ?_) x
      fun g ↦ (hker _).mp ?_
    · refine CovariantMonomials.mul_mem_range (n := sI.monomials) (m := sD.monomials) ?_ ?_
        (fun g b ↦ ?_) hi hker y z
      · rw [sI.finiteSum_monomials]
        exact sI.denseRange_finite
      · rw [sD.finiteSum_monomials]
        exact sD.denseRange_finite
      · rw [sI.monomials_toLinear, sD.monomials_toLinear]
        exact FaithfulRegularSystem.IsInducedMap.of_finite hiR g b
    · rw [← FaithfulRegularSystem.coefficient_map hqR, hx, map_zero]
  · rintro ⟨y, rfl⟩
    refine DenseRange.induction_on (p := fun y ↦ qR (iR y) = 0) sI.denseRange_finite y ?_
      fun a ↦ ?_
    · exact isClosed_eq ((map_continuous qR).comp (map_continuous iR)) continuous_const
    · rw [hiR, hqR]
      have h1 : (a.mapRange i (map_zero i)).mapRange q (map_zero q) = 0 := Finsupp.ext fun g ↦ by
        rw [Finsupp.mapRange_apply, Finsupp.mapRange_apply]
        exact (hker _).mpr ⟨_, rfl⟩
      rw [h1, map_zero]

end Papers.DixmierSpectra260926319v2.Certificate
