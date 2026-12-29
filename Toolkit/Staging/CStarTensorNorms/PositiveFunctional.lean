module

public import Toolkit.Staging.CStarTensorNorms.FaithfulRepresentation
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WeakDual

/-!
# Positive functionals on the algebraic tensor product

Each continuous linear functional on a C*-algebra is a linear combination of quasi-states. The proof
separates a functional from a compact convex set of combinations of quasi-states. So each finite sum
of products of continuous functionals on A and D is bounded for every C*-norm on A ⊗ D. If such a
functional is positive, and at most ‖a‖ ‖d‖ at the elementary tensors a ⊗ d, then it is bounded by
the C*-norm itself. -/

@[expose] public section

namespace Toolkit.Foundations.Operator.Nuclearity

open Toolkit.Tricks.Analysis.Normed Filter Topology
open scoped TensorProduct InnerProductSpace ComplexConjugate ComplexOrder

universe u v

section Decomposition

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- [An element at which all quasi-states are bounded by C](hyp:h) [has norm at most 2C](goal). -/
lemma norm_le_two_mul_of_quasiState {a : A} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f ∈ quasiStateSpace A, ‖f a‖ ≤ C) : ‖a‖ ≤ 2 * C := by
  obtain ⟨π, hπ⟩ := exists_faithful_hilbertRepresentation A
  rw [← NonUnitalStarAlgHom.norm_map π.hom hπ a]
  refine opNorm_le_two_mul_of_inner_le _ hC fun η ↦ ?_
  by_cases h0 : η = 0
  · rw [h0, inner_zero_right, norm_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
  have h1 : ‖((‖η‖⁻¹ : ℝ) : ℂ) • η‖ = 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have h2 := h _ (vectorFunctional_mem π.hom h1.le)
  rw [vectorFunctional_apply, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    norm_mul, norm_mul, Complex.norm_real, norm_inv, norm_norm, norm_inner_symm] at h2
  have h3 : 0 < ‖η‖ := norm_pos_iff.mpr h0
  calc ‖⟪π.hom a η, η⟫_ℂ‖ = ‖η‖⁻¹ * (‖η‖⁻¹ * ‖⟪π.hom a η, η⟫_ℂ‖) * ‖η‖ ^ 2 := by field_simp
    _ ≤ C * ‖η‖ ^ 2 := by gcongr

/-- [The set of combinations f₁ - f₂ + i f₃ - i f₄ of quasi-states](goal). -/
def quasiStateCombinations (A : Type u) [NonUnitalCStarAlgebra A] : Set (WeakDual ℂ A) :=
  (fun f : (WeakDual ℂ A × WeakDual ℂ A) × (WeakDual ℂ A × WeakDual ℂ A) ↦
    (f.1.1 - f.1.2) + Complex.I • (f.2.1 - f.2.2)) ''
      ((quasiStateSpace A ×ˢ quasiStateSpace A) ×ˢ (quasiStateSpace A ×ˢ quasiStateSpace A))

lemma quasiStateCombinations_subset_span :
    quasiStateCombinations A ⊆ Submodule.span ℂ (quasiStateSpace A) := by
  rintro _ ⟨f, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
  exact add_mem (sub_mem (Submodule.subset_span h1) (Submodule.subset_span h2))
    (Submodule.smul_mem _ _ (sub_mem (Submodule.subset_span h3) (Submodule.subset_span h4)))

lemma isCompact_quasiStateCombinations : IsCompact (quasiStateCombinations A) := by
  have h := isCompact_quasiStateSpace (A := A)
  refine ((h.prod h).prod (h.prod h)).image ?_
  fun_prop

lemma convex_quasiStateCombinations : Convex ℝ (quasiStateCombinations A) := by
  have h := convex_quasiStateSpace (A := A)
  rintro _ ⟨f, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩ _ ⟨g, ⟨⟨k1, k2⟩, ⟨k3, k4⟩⟩, rfl⟩ r s hr hs hrs
  refine ⟨((r • f.1.1 + s • g.1.1, r • f.1.2 + s • g.1.2),
    (r • f.2.1 + s • g.2.1, r • f.2.2 + s • g.2.2)),
    ⟨⟨h h1 k1 hr hs hrs, h h2 k2 hr hs hrs⟩, ⟨h h3 k3 hr hs hrs, h h4 k4 hr hs hrs⟩⟩, ?_⟩
  refine DFunLike.ext _ _ fun a ↦ ?_
  change (r • f.1.1 a + s • g.1.1 a - (r • f.1.2 a + s • g.1.2 a)) +
    Complex.I • (r • f.2.1 a + s • g.2.1 a - (r • f.2.2 a + s • g.2.2 a)) =
      r • ((f.1.1 a - f.1.2 a) + Complex.I • (f.2.1 a - f.2.2 a)) +
        s • ((g.1.1 a - g.1.2 a) + Complex.I • (g.2.1 a - g.2.2 a))
  simp only [Complex.real_smul, smul_eq_mul]
  ring

lemma zero_mem_quasiStateSpace : (0 : WeakDual ℂ A) ∈ quasiStateSpace A := by
  refine ⟨fun a ↦ ?_, ?_⟩
  · change 0 ≤ (0 : ℂ).re ∧ (0 : ℂ).im = 0
    exact ⟨le_rfl, rfl⟩
  · change ‖(0 : StrongDual ℂ A)‖ ≤ 1
    rw [norm_zero]
    exact zero_le_one

/-- **Functionals and quasi-states**: [each continuous linear functional on a C*-algebra](hyp:g) [is
a linear combination of quasi-states](goal). -/
theorem mem_span_quasiStateSpace (g : WeakDual ℂ A) :
    g ∈ Submodule.span ℂ (quasiStateSpace A) := by
  have : IsScalarTower ℝ ℂ (WeakDual ℂ A) := inferInstanceAs (IsScalarTower ℝ ℂ (StrongDual ℂ A))
  let : LocallyConvexSpace ℝ (WeakDual ℂ A) := (WeakDual.withSeminorms ℂ A).toLocallyConvexSpace
  -- Functionals of small norm.
  have h1 (g : WeakDual ℂ A) (hg : ‖g.toStrongDual‖ ≤ 1 / 4) : g ∈ quasiStateCombinations A := by
    by_contra hg'
    have h0 := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) (E := WeakDual ℂ A)
      convex_quasiStateCombinations isCompact_quasiStateCombinations.isClosed hg'
    obtain ⟨φ, r, h2, h3⟩ := h0
    obtain ⟨a, rfl⟩ := LinearMap.dualEmbedding_surjective _ φ
    replace h2 : ∀ f ∈ quasiStateCombinations A, (f a).re < r := h2
    replace h3 : r < (g a).re := h3
    have h0 := zero_mem_quasiStateSpace (A := A)
    have hr : 0 < r := by
      have h4 := h2 _ ⟨((0, 0), (0, 0)), ⟨⟨h0, h0⟩, ⟨h0, h0⟩⟩, rfl⟩
      replace h4 : ((0 - 0 : ℂ) + Complex.I * (0 - 0)).re < r := h4
      simpa using h4
    have h4 (f : WeakDual ℂ A) (hf : f ∈ quasiStateSpace A) : ‖f a‖ ≤ 2 * r := by
      have k1 := h2 _ ⟨((f, 0), (0, 0)), ⟨⟨hf, h0⟩, ⟨h0, h0⟩⟩, rfl⟩
      have k2 := h2 _ ⟨((0, f), (0, 0)), ⟨⟨h0, hf⟩, ⟨h0, h0⟩⟩, rfl⟩
      have k3 := h2 _ ⟨((0, 0), (f, 0)), ⟨⟨h0, h0⟩, ⟨hf, h0⟩⟩, rfl⟩
      have k4 := h2 _ ⟨((0, 0), (0, f)), ⟨⟨h0, h0⟩, ⟨h0, hf⟩⟩, rfl⟩
      replace k1 : ((f a - 0) + Complex.I * (0 - 0)).re < r := k1
      replace k2 : ((0 - f a) + Complex.I * (0 - 0)).re < r := k2
      replace k3 : ((0 - 0) + Complex.I * (f a - 0)).re < r := k3
      replace k4 : ((0 - 0) + Complex.I * (0 - f a)).re < r := k4
      simp only [sub_zero, zero_sub, mul_zero, add_zero, zero_add, Complex.neg_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, Complex.neg_im,
        sub_neg_eq_add] at k1 k2 k3 k4
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have k5 : |(f a).re| ≤ r := abs_le.mpr ⟨by linarith, k1.le⟩
      have k6 : |(f a).im| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have h5 : ‖a‖ ≤ 2 * (2 * r) := norm_le_two_mul_of_quasiState (by linarith) h4
    have h6 : (g a).re ≤ 1 / 4 * ‖a‖ :=
      (Complex.re_le_norm _).trans (g.toStrongDual.le_of_opNorm_le hg a)
    linarith
  -- The general case.
  let c : ℝ := 4 * ‖g.toStrongDual‖ + 1
  have hc : 0 < c := by positivity
  have h2 : ((c⁻¹ : ℝ) : ℂ) • g ∈ quasiStateCombinations A := by
    refine h1 _ ?_
    change ‖((c⁻¹ : ℝ) : ℂ) • g.toStrongDual‖ ≤ _
    rw [norm_smul, Complex.norm_real, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_le_iff₀ hc]
    simp only [c]
    linarith
  have h3 : g = (c : ℂ) • ((c⁻¹ : ℝ) : ℂ) • g := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
  rw [h3]
  exact Submodule.smul_mem _ _ (quasiStateCombinations_subset_span h2)

end Decomposition

section Tensor

variable {A : Type u} {D : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]

/-- [The product of two linear functionals](hyp:f,g), [as a functional on the tensor
product](goal). -/
noncomputable def functionalTensor (f : A →ₗ[ℂ] ℂ) (g : D →ₗ[ℂ] ℂ) : A ⊗[ℂ] D →ₗ[ℂ] ℂ :=
  f.comp (sliceRight A g)

lemma functionalTensor_tmul (f : A →ₗ[ℂ] ℂ) (g : D →ₗ[ℂ] ℂ) (a : A) (d : D) :
    functionalTensor f g (a ⊗ₜ d) = g d * f a := by
  change f (sliceRight A g (a ⊗ₜ d)) = _
  rw [sliceRight_tmul, map_smul, smul_eq_mul]

/-- For [a C*-seminorm on A ⊗ D which vanishes only at zero](hyp:hp,h0), [the product of two
continuous functionals is bounded](goal). -/
theorem functionalTensor_mem {p : RingSeminorm (A ⊗[ℂ] D)} (hp : IsCStarSeminorm p)
    (h0 : ∀ x, p x = 0 → x = 0) (f : WeakDual ℂ A) (g : WeakDual ℂ D) :
    functionalTensor (weakDualLinear f) (weakDualLinear g) ∈ boundedFunctionals p := by
  -- Both variables are linear, so quasi-states suffice.
  let B : WeakDual ℂ A →ₗ[ℂ] WeakDual ℂ D →ₗ[ℂ] (A ⊗[ℂ] D →ₗ[ℂ] ℂ) :=
    LinearMap.mk₂ ℂ (fun f g ↦ functionalTensor (weakDualLinear f) (weakDualLinear g))
      (fun f f' g ↦ rfl) (fun c f g ↦ rfl)
      (fun f g g' ↦ TensorProduct.ext' fun a d ↦ by
        rw [LinearMap.add_apply, functionalTensor_tmul, functionalTensor_tmul,
          functionalTensor_tmul, ← add_mul]
        rfl)
      (fun c f g ↦ TensorProduct.ext' fun a d ↦ by
        rw [LinearMap.smul_apply, functionalTensor_tmul, functionalTensor_tmul, smul_eq_mul,
          ← mul_assoc]
        rfl)
  have h1 : Submodule.span ℂ (quasiStateSpace A) ≤
      (⨅ g ∈ quasiStateSpace D, (boundedFunctionals p).comap (B.flip g)) := by
    refine Submodule.span_le.mpr fun f hf ↦ ?_
    simp only [SetLike.mem_coe, Submodule.mem_iInf, Submodule.mem_comap]
    exact fun g hg ↦ ⟨1, fun z ↦ (norm_quasiState_tensor_le hp h0 hf hg z).trans_eq
      (one_mul _).symm⟩
  have h2 : Submodule.span ℂ (quasiStateSpace D) ≤ (boundedFunctionals p).comap (B f) := by
    refine Submodule.span_le.mpr fun g hg ↦ ?_
    have h3 := h1 (mem_span_quasiStateSpace f)
    simp only [Submodule.mem_iInf, Submodule.mem_comap] at h3
    exact h3 g hg
  exact h2 (mem_span_quasiStateSpace g)

/-- [A positive linear functional on A ⊗ D](hyp:hpos) [satisfies the inequality of Cauchy and
Schwarz](goal). -/
lemma norm_sq_le_of_positive {F : A ⊗[ℂ] D →ₗ[ℂ] ℂ} (hpos : ∀ y, 0 ≤ F (star y * y))
    (x y : A ⊗[ℂ] D) :
    ‖F (star x * y)‖ ^ 2 ≤ (F (star x * x)).re * (F (star y * y)).re := by
  have him (y : A ⊗[ℂ] D) : (F (star y * y)).im = 0 := (Complex.nonneg_iff.mp (hpos y)).2.symm
  -- The form is hermitian.
  have hsymm (x y : A ⊗[ℂ] D) : conj (F (star y * x)) = F (star x * y) := by
    have h1 := him (x + y)
    have h2 := him (x + Complex.I • y)
    simp only [star_add, star_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add,
      map_smul, smul_eq_mul, Complex.add_im, Complex.mul_im, him, Complex.star_def, Complex.conj_I,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.mul_re] at h1 h2
    apply Complex.ext
    · rw [Complex.conj_re]
      linarith
    · rw [Complex.conj_im]
      linarith
  let c : PreInnerProductSpace.Core ℂ (A ⊗[ℂ] D) :=
    { inner := fun x y ↦ F (star x * y)
      conj_inner_symm := fun x y ↦ hsymm x y
      re_inner_nonneg := fun x ↦ (Complex.nonneg_iff.mp (hpos x)).1
      add_left := fun x y z ↦ by rw [star_add, add_mul, map_add]
      smul_left := fun x y r ↦ by
        rw [star_smul, smul_mul_assoc, map_smul, smul_eq_mul]
        rfl }
  have h1 := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℂ) x y
  replace h1 : ‖F (star x * y)‖ * ‖F (star y * x)‖ ≤
    (F (star x * x)).re * (F (star y * y)).re := h1
  rw [← hsymm x y, RCLike.norm_conj] at h1 ⊢
  rwa [sq]

/-- [The products of the elements of approximate units of A and D](goal) form an approximate unit
for each C*-seminorm on A ⊗ D. -/
lemma tendsto_approximateUnit_tensor {p : RingSeminorm (A ⊗[ℂ] D)} (hp : IsCStarSeminorm p)
    {l : Filter A} {m : Filter D} (hl : ∀ a, Tendsto (fun u ↦ u * a) l (𝓝 a))
    (hm : ∀ d, Tendsto (fun v ↦ v * d) m (𝓝 d)) (hm1 : ∀ᶠ v in m, ‖v‖ ≤ 1) (y : A ⊗[ℂ] D) :
    Tendsto (fun e : A × D ↦ p ((e.1 ⊗ₜ[ℂ] e.2) * y - y)) (l ×ˢ m) (𝓝 0) := by
  induction y with
  | zero => simp only [mul_zero, sub_zero, map_zero]; exact tendsto_const_nhds
  | add y y' h h' =>
    refine squeeze_zero (fun _ ↦ apply_nonneg p _) (fun e ↦ ?_) (by simpa using h.add h')
    have h1 : (e.1 ⊗ₜ[ℂ] e.2) * (y + y') - (y + y') =
        ((e.1 ⊗ₜ[ℂ] e.2) * y - y) + ((e.1 ⊗ₜ[ℂ] e.2) * y' - y') := by
      rw [mul_add]
      abel
    rw [h1]
    exact map_add_le_add p _ _
  | tmul a d =>
    have h1 : Tendsto (fun e : A × D ↦ ‖e.1 * a - a‖ * ‖d‖ + ‖a‖ * ‖e.2 * d - d‖) (l ×ˢ m)
        (𝓝 0) := by
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp (hl a)).comp
        (tendsto_fst (f := l) (g := m))
      have h3 := (tendsto_iff_norm_sub_tendsto_zero.mp (hm d)).comp
        (tendsto_snd (f := l) (g := m))
      simpa using (h2.mul_const ‖d‖).add (h3.const_mul ‖a‖)
    refine squeeze_zero' (.of_forall fun _ ↦ apply_nonneg p _) ?_ h1
    refine (tendsto_snd.eventually hm1).mono fun e he ↦ ?_
    have h2 : (e.1 ⊗ₜ[ℂ] e.2) * (a ⊗ₜ[ℂ] d) - a ⊗ₜ[ℂ] d =
        (e.1 * a - a) ⊗ₜ[ℂ] (e.2 * d) + a ⊗ₜ[ℂ] (e.2 * d - d) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
    rw [h2]
    refine (map_add_le_add p _ _).trans (add_le_add ((hp.tmul_le _ _).trans ?_) (hp.tmul_le _ _))
    refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
    exact mul_le_of_le_one_left (norm_nonneg d) he

/-- **Positive functionals**: let [F be a positive linear functional on A ⊗ D](hyp:hpos) that is
[bounded for a C*-seminorm p](hyp:hp,hb) and [at most ‖a‖ ‖d‖ at a ⊗ d](hyp:hF). Then [F is at most
p](goal). -/
theorem norm_le_of_positive {p : RingSeminorm (A ⊗[ℂ] D)} (hp : IsCStarSeminorm p)
    {F : A ⊗[ℂ] D →ₗ[ℂ] ℂ} (hpos : ∀ y, 0 ≤ F (star y * y)) (hb : F ∈ boundedFunctionals p)
    (hF : ∀ a d, ‖F (a ⊗ₜ d)‖ ≤ ‖a‖ * ‖d‖) (y : A ⊗[ℂ] D) : ‖F y‖ ≤ p y := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  let _ := CStarAlgebra.spectralOrder D
  let _ := CStarAlgebra.spectralOrderedRing D
  obtain ⟨C, hC⟩ := hb
  -- The inequality of Kadison and Schwarz.
  have h1 (y : A ⊗[ℂ] D) : ‖F y‖ ^ 2 ≤ ‖F (star y * y)‖ := by
    have hu := CStarAlgebra.increasingApproximateUnit A
    have hv := CStarAlgebra.increasingApproximateUnit D
    let l := CStarAlgebra.approximateUnit A
    let m := CStarAlgebra.approximateUnit D
    have h2 := tendsto_approximateUnit_tensor hp hu.tendsto_mul_right hv.tendsto_mul_right
      hv.eventually_norm y
    have h3 : Tendsto (fun e : A × D ↦ F ((e.1 ⊗ₜ[ℂ] e.2) * y)) (l ×ˢ m) (𝓝 (F y)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun e ↦ ?_) (by simpa using h2.const_mul C)
      rw [← map_sub]
      exact hC _
    refine le_of_tendsto (h3.norm.pow 2) ?_
    have h4 := (tendsto_fst (f := l) (g := m)).eventually
      (hu.eventually_nonneg.and hu.eventually_norm)
    have h5 := (tendsto_snd (f := l) (g := m)).eventually
      (hv.eventually_nonneg.and hv.eventually_norm)
    refine (h4.and h5).mono fun e he ↦ ?_
    obtain ⟨⟨he1, he2⟩, he3, he4⟩ := he
    have h6 := norm_sq_le_of_positive hpos (e.1 ⊗ₜ[ℂ] e.2) y
    have h7 : star (e.1 ⊗ₜ[ℂ] e.2) = e.1 ⊗ₜ[ℂ] e.2 := by
      rw [TensorProduct.star_tmul, (IsSelfAdjoint.of_nonneg he1).star_eq,
        (IsSelfAdjoint.of_nonneg he3).star_eq]
    rw [h7] at h6
    refine h6.trans ?_
    have h8 : (F ((e.1 ⊗ₜ[ℂ] e.2) * (e.1 ⊗ₜ[ℂ] e.2))).re ≤ 1 := by
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      refine (Complex.re_le_norm _).trans ((hF _ _).trans ?_)
      exact mul_le_one₀ ((norm_mul_le _ _).trans (mul_le_one₀ he2 (norm_nonneg _) he2))
        (norm_nonneg _) ((norm_mul_le _ _).trans (mul_le_one₀ he4 (norm_nonneg _) he4))
    have h9 : 0 ≤ (F (star y * y)).re := (Complex.nonneg_iff.mp (hpos y)).1
    calc _ ≤ 1 * (F (star y * y)).re := mul_le_mul_of_nonneg_right h8 h9
      _ ≤ ‖F (star y * y)‖ := by rw [one_mul]; exact Complex.re_le_norm _
  -- The iterated squares of y* y.
  let s : ℕ → A ⊗[ℂ] D := fun n ↦ Nat.rec (star y * y) (fun _ x ↦ x * x) n
  have hs (n : ℕ) : star (s n) = s n := by
    induction n with
    | zero => exact (star_mul _ _).trans (by rw [star_star]; rfl)
    | succ n ih =>
      change star (s n * s n) = s n * s n
      rw [star_mul, ih]
  have hps (n : ℕ) : p (s n) = p y ^ 2 ^ (n + 1) := by
    induction n with
    | zero => exact (hp.map_star_mul_self y).trans (by rw [zero_add, pow_one, sq])
    | succ n ih =>
      have h1 : s (n + 1) = star (s n) * s n := by rw [hs]
      rw [h1, hp.map_star_mul_self, ih, ← sq, ← pow_mul, ← pow_succ]
  have hFs (n : ℕ) : ‖F y‖ ^ 2 ^ (n + 1) ≤ ‖F (s n)‖ := by
    induction n with
    | zero =>
      rw [zero_add, pow_one]
      exact h1 y
    | succ n ih =>
      have h2 : s (n + 1) = star (s n) * s n := by rw [hs]
      rw [h2, pow_succ, pow_mul]
      exact (pow_le_pow_left₀ (by positivity) ih 2).trans (h1 (s n))
  have h2 (n : ℕ) : ‖F y‖ ^ 2 ^ n ≤ max C 1 * p y ^ 2 ^ n := by
    have h3 : 0 ≤ p y := apply_nonneg p y
    rcases n with _ | n
    · rw [pow_zero, pow_one, pow_one]
      exact (hC y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h3)
    · refine (hFs n).trans ((hC _).trans ?_)
      rw [hps]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  exact le_of_pow_two_pow_le (apply_nonneg p y) h2

end Tensor

end Toolkit.Foundations.Operator.Nuclearity
