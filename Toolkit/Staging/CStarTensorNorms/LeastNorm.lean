module

public import Toolkit.Staging.CStarTensorNorms.NormExcision
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.PureStateRepresentation
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStateTopology
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.LocallyConvex.WeakDual

/-!
# The spatial norm is the least C*-norm on the tensor product

Let p be a C*-norm on the algebraic tensor product of two C*-algebras A and D. The product of two
vector functionals of irreducible representations is bounded by p, by excision. By the Krein–Milman
theorem, so is the product of two quasi-states, and by polarisation each vector functional of a
representation π ⊗ ρ is bounded for p. Hence the spatial seminorm of each pair of representations is
at most p. The supremum of these seminorms is the least C*-norm, and it is attained at each pair of
faithful representations.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.Nuclearity

open Toolkit.Tricks.Analysis.Normed
open scoped TensorProduct InnerProductSpace ComplexConjugate

universe u v w x

variable {A : Type u} {D : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]

section Irreducible

variable {H : Type w} {K : Type x} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} {ρ : D →⋆ₙₐ[ℂ] (K →L[ℂ] K)}

/-- For [a C*-seminorm on A ⊗ D which vanishes only at zero](hyp:hp,h0) and [unit vectors of two
irreducible representations](hyp:hπ,hρ,hξ,hη), [the product of the two vector functionals is
bounded by the seminorm](goal). -/
theorem norm_inner_tensorAction_le_of_unit {p : RingSeminorm (A ⊗[ℂ] D)} (hp : IsCStarSeminorm p)
    (h0 : ∀ x, p x = 0 → x = 0) (hπ : IsIrreducibleAction π) (hρ : IsIrreducibleAction ρ)
    {ξ : H} {η : K} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) (z : A ⊗[ℂ] D) :
    ‖⟪ξ ⊗ₜ[ℂ] η, tensorAction π ρ z (ξ ⊗ₜ η)⟫_ℂ‖ ≤ p z := by
  classical
  obtain ⟨n, a, d, hz⟩ := TensorProduct.exists_sum_tmul_eq z
  let φ : A → ℂ := fun x ↦ ⟪ξ, π x ξ⟫_ℂ
  let ψ : D → ℂ := fun x ↦ ⟪η, ρ x η⟫_ℂ
  have hφψ : ⟪ξ ⊗ₜ[ℂ] η, tensorAction π ρ z (ξ ⊗ₜ η)⟫_ℂ = ∑ i, φ (a i) * ψ (d i) := by
    rw [hz, map_sum, sum_apply, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [tensorAction_tmul_tmul, TensorProduct.inner_tmul]
  let C : ℝ := ∑ i, (‖d i‖ + ‖φ (a i)‖)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ by positivity
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := δ / (C + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨e, he1, hes, he⟩ := exists_norm_excision hπ hξ (Finset.univ.image a) hε
  obtain ⟨f, hf1, hfs, hf⟩ := exists_norm_excision hρ hη (Finset.univ.image d) hε
  have hee : ‖e * e‖ = 1 := by
    have := CStarRing.norm_star_mul_self (x := e)
    rw [hes.star_eq, he1, one_mul] at this
    exact this
  have hff : ‖f * f‖ = 1 := by
    have := CStarRing.norm_star_mul_self (x := f)
    rw [hfs.star_eq, hf1, one_mul] at this
    exact this
  -- The compression of z.
  let q : A ⊗[ℂ] D := e ⊗ₜ f
  have hq : p q = 1 := by rw [hp.tmul_eq h0, he1, hf1, one_mul]
  have h1 : q * z * q - (∑ i, φ (a i) * ψ (d i)) • ((e * e) ⊗ₜ[ℂ] (f * f)) =
      ∑ i, ((e * a i * e - φ (a i) • (e * e)) ⊗ₜ[ℂ] (f * d i * f) +
        φ (a i) • ((e * e) ⊗ₜ[ℂ] (f * d i * f - ψ (d i) • (f * f)))) := by
    rw [hz, Finset.mul_sum, Finset.sum_mul, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub, smul_sub, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', smul_smul, sub_add_sub_cancel]
  have h2 : p (∑ i, ((e * a i * e - φ (a i) • (e * e)) ⊗ₜ[ℂ] (f * d i * f) +
      φ (a i) • ((e * e) ⊗ₜ[ℂ] (f * d i * f - ψ (d i) • (f * f))))) ≤ ε * C := by
    refine (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine (map_add_le_add p _ _).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · refine (hp.tmul_le _ _).trans (mul_le_mul
        (he _ (Finset.mem_image_of_mem a (Finset.mem_univ i))) ?_ (norm_nonneg _) hε.le)
      calc ‖f * d i * f‖ ≤ ‖f‖ * ‖d i‖ * ‖f‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ = ‖d i‖ := by rw [hf1, one_mul, mul_one]
    · rw [hp.map_smul, mul_comm ε]
      refine mul_le_mul_of_nonneg_left ((hp.tmul_le _ _).trans ?_) (norm_nonneg _)
      rw [hee, one_mul]
      exact hf _ (Finset.mem_image_of_mem d (Finset.mem_univ i))
  have h3 : p (q * z * q) ≤ p z := by
    refine (map_mul_le_mul p _ _).trans ?_
    rw [hq, mul_one]
    refine (map_mul_le_mul p _ _).trans ?_
    rw [hq, one_mul]
  have h4 : ‖∑ i, φ (a i) * ψ (d i)‖ =
      p ((∑ i, φ (a i) * ψ (d i)) • ((e * e) ⊗ₜ[ℂ] (f * f))) := by
    rw [hp.map_smul, hp.tmul_eq h0, hee, hff, mul_one, mul_one]
  rw [hφψ, h4]
  have h5 : (∑ i, φ (a i) * ψ (d i)) • ((e * e) ⊗ₜ[ℂ] (f * f)) = q * z * q -
      (q * z * q - (∑ i, φ (a i) * ψ (d i)) • ((e * e) ⊗ₜ[ℂ] (f * f))) := by
    rw [sub_sub_cancel]
  rw [h5]
  refine (map_sub_le_add p _ _).trans (add_le_add h3 ?_)
  rw [h1]
  refine h2.trans ?_
  calc ε * C ≤ ε * (C + 1) := by gcongr; linarith
    _ = δ := div_mul_cancel₀ _ (by positivity)

/-- For [a C*-seminorm on A ⊗ D which vanishes only at zero](hyp:hp,h0) and [vectors of norm at most
one of two irreducible representations](hyp:hπ,hρ,hξ,hη), [the product of the two vector
functionals is bounded by the seminorm](goal). -/
theorem norm_inner_tensorAction_le {p : RingSeminorm (A ⊗[ℂ] D)} (hp : IsCStarSeminorm p)
    (h0 : ∀ x, p x = 0 → x = 0) (hπ : IsIrreducibleAction π) (hρ : IsIrreducibleAction ρ)
    {ξ : H} {η : K} (hξ : ‖ξ‖ ≤ 1) (hη : ‖η‖ ≤ 1) (z : A ⊗[ℂ] D) :
    ‖⟪ξ ⊗ₜ[ℂ] η, tensorAction π ρ z (ξ ⊗ₜ η)⟫_ℂ‖ ≤ p z := by
  by_cases h1 : ξ = 0
  · rw [h1, TensorProduct.zero_tmul, inner_zero_left, norm_zero]
    exact apply_nonneg p z
  by_cases h2 : η = 0
  · rw [h2, TensorProduct.tmul_zero, inner_zero_left, norm_zero]
    exact apply_nonneg p z
  have h3 : ‖((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ‖ = 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h1)]
  have h4 : ‖((‖η‖⁻¹ : ℝ) : ℂ) • η‖ = 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h2)]
  have h5 : ξ ⊗ₜ[ℂ] η = ((‖ξ‖ * ‖η‖ : ℝ) : ℂ) •
      ((((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ) ⊗ₜ[ℂ] (((‖η‖⁻¹ : ℝ) : ℂ) • η)) := by
    rw [TensorProduct.smul_tmul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have h6 : ‖ξ‖ * ‖η‖ * (‖ξ‖⁻¹ * ‖η‖⁻¹) = 1 := by
      have := norm_ne_zero_iff.mpr h1
      have := norm_ne_zero_iff.mpr h2
      field_simp
    rw [h6, Complex.ofReal_one, one_smul]
  have h6 := norm_inner_tensorAction_le_of_unit hp h0 hπ hρ h3 h4 z
  have h7 : ‖ξ‖ * ‖η‖ ≤ 1 := mul_le_one₀ hξ (norm_nonneg _) hη
  rw [h5, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc ‖ξ‖ * ‖η‖ * (‖ξ‖ * ‖η‖ * _) ≤ 1 * (1 * p z) := by gcongr
    _ = p z := by rw [one_mul, one_mul]

end Irreducible

section QuasiStates

/-- [The slice of A ⊗ D at a functional on A](goal), with values in D. -/
noncomputable def sliceLeft (D : Type v) [NonUnitalCStarAlgebra D] (φ : A →ₗ[ℂ] ℂ) :
    A ⊗[ℂ] D →ₗ[ℂ] D :=
  (TensorProduct.lid ℂ D).toLinearMap.comp (LinearMap.rTensor D φ)

/-- [The slice of A ⊗ D at a functional on D](goal), with values in A. -/
noncomputable def sliceRight (A : Type u) [NonUnitalCStarAlgebra A] (ψ : D →ₗ[ℂ] ℂ) :
    A ⊗[ℂ] D →ₗ[ℂ] A :=
  (TensorProduct.rid ℂ A).toLinearMap.comp (LinearMap.lTensor A ψ)

lemma sliceLeft_tmul (φ : A →ₗ[ℂ] ℂ) (a : A) (d : D) : sliceLeft D φ (a ⊗ₜ d) = φ a • d := rfl

lemma sliceRight_tmul (ψ : D →ₗ[ℂ] ℂ) (a : A) (d : D) : sliceRight A ψ (a ⊗ₜ d) = ψ d • a := rfl

/-- [The two iterated slices agree](goal). -/
lemma apply_sliceLeft (φ : A →ₗ[ℂ] ℂ) (ψ : D →ₗ[ℂ] ℂ) (z : A ⊗[ℂ] D) :
    ψ (sliceLeft D φ z) = φ (sliceRight A ψ z) := by
  induction z with
  | zero => simp only [map_zero]
  | add z z' h h' => simp only [map_add, h, h']
  | tmul a d => rw [sliceLeft_tmul, sliceRight_tmul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_comm]

/-- [An element at which all pure states are bounded by C](hyp:h) [is bounded by C at all
quasi-states](goal). -/
theorem norm_apply_le_of_isPureState {a : A} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : WeakDual ℂ A, IsPureState f → ‖f a‖ ≤ C) {f : WeakDual ℂ A}
    (hf : f ∈ quasiStateSpace A) : ‖f a‖ ≤ C := by
  have : IsScalarTower ℝ ℂ (WeakDual ℂ A) := inferInstanceAs (IsScalarTower ℝ ℂ (StrongDual ℂ A))
  let : LocallyConvexSpace ℝ (WeakDual ℂ A) := (WeakDual.withSeminorms ℂ A).toLocallyConvexSpace
  have h1 := closure_convexHull_extremePoints (isCompact_quasiStateSpace (A := A))
    convex_quasiStateSpace
  have h2 : closure (convexHull ℝ ((quasiStateSpace A).extremePoints ℝ)) ⊆
      {f : WeakDual ℂ A | ‖f a‖ ≤ C} := by
    refine closure_minimal (convexHull_min (fun g hg ↦ ?_) ?_) ?_
    · by_cases hg0 : g = 0
      · change ‖g a‖ ≤ C
        rw [hg0]
        change ‖(0 : ℂ)‖ ≤ C
        rwa [norm_zero]
      · exact h g ⟨hg0, hg⟩
    · intro g hg k hk r s hr hs hrs
      change ‖r • g a + s • k a‖ ≤ C
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hr, Real.norm_of_nonneg hs]
      calc r * ‖g a‖ + s * ‖k a‖ ≤ r * C + s * C :=
            add_le_add (mul_le_mul_of_nonneg_left hg hr) (mul_le_mul_of_nonneg_left hk hs)
        _ = C := by rw [← add_mul, hrs, one_mul]
    · exact isClosed_le (WeakDual.eval_continuous a).norm continuous_const
  rw [h1] at h2
  exact h2 hf

/-- [A pure state](hyp:hf) [is the functional of a vector of norm at most one in an irreducible
representation](goal). -/
theorem exists_irreducibleAction_of_isPureState {f : WeakDual ℂ A} (hf : IsPureState f) :
    ∃ (π : HilbertRepresentation A) (ξ : π.H), IsIrreducibleAction π.hom ∧ ‖ξ‖ ≤ 1 ∧
      ∀ a, ⟪ξ, π.hom a ξ⟫_ℂ = f a := by
  obtain ⟨π, ξ, h1, h2, h3⟩ := exists_cyclicRepresentation_of_quasiState f hf.2.1
  have h4 := π.isIrreducible_of_isPureState f ξ hf h2 h3
  refine ⟨π, ξ, ⟨h4.1, fun V hV hinv ↦ ?_⟩, ?_, h2⟩
  · refine (h4.2 ⟨V, hV⟩ hinv).imp (fun h ↦ ?_) fun h ↦ ?_
    · exact congrArg ClosedSubmodule.toSubmodule h
    · exact congrArg ClosedSubmodule.toSubmodule h
  · rw [← sq_le_one_iff₀ (norm_nonneg ξ), h1]
    exact hf.2.1.2

/-- [The linear functional underlying an element of the weak-star dual](goal). -/
noncomputable def weakDualLinear (f : WeakDual ℂ A) : A →ₗ[ℂ] ℂ := f.toStrongDual.toLinearMap

lemma weakDualLinear_apply (f : WeakDual ℂ A) (a : A) : weakDualLinear f a = f a := rfl

/-- For [a C*-seminorm on A ⊗ D which vanishes only at zero](hyp:hp,h0), [the product of two
quasi-states](hyp:hf,hg) [is bounded by the seminorm](goal). -/
theorem norm_quasiState_tensor_le {p : RingSeminorm (A ⊗[ℂ] D)} (hp : IsCStarSeminorm p)
    (h0 : ∀ x, p x = 0 → x = 0) {f : WeakDual ℂ A} {g : WeakDual ℂ D} (hf : f ∈ quasiStateSpace A)
    (hg : g ∈ quasiStateSpace D) (z : A ⊗[ℂ] D) :
    ‖f (sliceRight A (weakDualLinear g) z)‖ ≤ p z := by
  refine norm_apply_le_of_isPureState (apply_nonneg p z) (fun f hf ↦ ?_) hf
  have h1 : f (sliceRight A (weakDualLinear g) z) = g (sliceLeft D (weakDualLinear f) z) :=
    (apply_sliceLeft (weakDualLinear f) (weakDualLinear g) z).symm
  rw [h1]
  refine norm_apply_le_of_isPureState (apply_nonneg p z) (fun g hg ↦ ?_) hg
  obtain ⟨π, ξ, hπ, hξ, hπf⟩ := exists_irreducibleAction_of_isPureState hf
  obtain ⟨ρ, η, hρ, hη, hρg⟩ := exists_irreducibleAction_of_isPureState hg
  refine (le_of_eq (congrArg norm ?_)).trans (norm_inner_tensorAction_le hp h0 hπ hρ hξ hη z)
  clear h1
  induction z with
  | zero => simp only [map_zero, zero_apply, inner_zero_right]
  | add z z' h h' => simp only [map_add, add_apply, inner_add_right, h, h']
  | tmul a d =>
    rw [tensorAction_tmul_tmul, TensorProduct.inner_tmul, hπf, hρg, sliceLeft_tmul, map_smul,
      smul_eq_mul, weakDualLinear_apply]

end QuasiStates

section Bounded

variable {H : Type w} {K : Type x} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

lemma norm_inner_apply_le (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (a : A) :
    ‖⟪ξ, π a ξ⟫_ℂ‖ ≤ ‖ξ‖ * ‖ξ‖ * ‖a‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_assoc, mul_comm ‖ξ‖ ‖a‖]
  exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le π a) (norm_nonneg ξ)))
    (norm_nonneg ξ)

/-- [The vector functional a ↦ ⟨ξ, π(a)ξ⟩](goal), as an element of the weak-star dual. -/
noncomputable def vectorFunctional (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H) : WeakDual ℂ A :=
  StrongDual.toWeakDual (LinearMap.mkContinuous
    ((innerSL ℂ ξ).toLinearMap.comp ((ContinuousLinearMap.apply ℂ H ξ).toLinearMap.comp
      (π : A →ₗ[ℂ] (H →L[ℂ] H)))) (‖ξ‖ * ‖ξ‖) (norm_inner_apply_le π ξ))

lemma vectorFunctional_apply (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (a : A) :
    vectorFunctional π ξ a = ⟪ξ, π a ξ⟫_ℂ :=
  rfl

/-- [The vector functional of a vector of norm at most one](hyp:hξ) [is a quasi-state](goal). -/
lemma vectorFunctional_mem (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {ξ : H} (hξ : ‖ξ‖ ≤ 1) :
    vectorFunctional π ξ ∈ quasiStateSpace A := by
  refine ⟨fun a ↦ ?_, ?_⟩
  · have h1 : vectorFunctional π ξ (star a * a) = ((‖π a ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [vectorFunctional_apply, map_mul, map_star, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      exact (Complex.ofReal_pow _ _).symm
    rw [h1, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨sq_nonneg _, rfl⟩
  · exact (LinearMap.mkContinuous_norm_le _ (by positivity) (norm_inner_apply_le π ξ)).trans
      (mul_le_one₀ hξ (norm_nonneg _) hξ)

/-- [The linear functionals on A ⊗ D which are bounded for a seminorm p](goal). -/
def boundedFunctionals (p : RingSeminorm (A ⊗[ℂ] D)) :
    Submodule ℂ (A ⊗[ℂ] D →ₗ[ℂ] ℂ) where
  carrier := {f | ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C * p z}
  zero_mem' := ⟨0, fun z ↦ by rw [LinearMap.zero_apply, norm_zero, zero_mul]⟩
  add_mem' := by
    rintro f g ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨C + C', fun z ↦ (norm_add_le _ _).trans ?_⟩
    rw [add_mul]
    exact add_le_add (hC z) (hC' z)
  smul_mem' := by
    rintro c f ⟨C, hC⟩
    refine ⟨‖c‖ * C, fun z ↦ ?_⟩
    rw [LinearMap.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC z) (norm_nonneg c)

/-- **Polarisation**: [a sesquilinear map all of whose diagonal values belong to a complex
subspace](hyp:h) [takes all its values in this subspace](goal). -/
lemma mem_of_diagonal_mem {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] M) (S : Submodule ℂ M) (h : ∀ v, B v v ∈ S) (v w : V) : B v w ∈ S := by
  have h1 (v w : V) : B v w + B w v ∈ S := by
    have h2 : B v w + B w v = B (v + w) (v + w) - B v v - B w w := by
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
      abel
    rw [h2]
    exact S.sub_mem (S.sub_mem (h _) (h _)) (h _)
  have h3 : B v w - B w v ∈ S := by
    have h4 : B v w - B w v = -Complex.I • (B v (Complex.I • w) + B (Complex.I • w) v) := by
      rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, Complex.conj_I, smul_add, smul_smul,
        smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_mul_neg, Complex.I_mul_I,
        neg_one_smul, sub_eq_add_neg]
    rw [h4]
    exact S.smul_mem _ (h1 _ _)
  have h5 : B v w = (2⁻¹ : ℂ) • ((B v w + B w v) + (B v w - B w v)) := by
    rw [add_add_sub_cancel, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [h5]
  exact S.smul_mem _ (S.add_mem (h1 _ _) h3)

/-- [The sesquilinear map sending two vectors u, v to the functional z ↦ ⟨u, (π ⊗ ρ)(z) v⟩](goal).
-/
noncomputable def tensorCoefficient (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : D →⋆ₙₐ[ℂ] (K →L[ℂ] K)) :
    (H ⊗[ℂ] K) →ₗ⋆[ℂ] (H ⊗[ℂ] K) →ₗ[ℂ] (A ⊗[ℂ] D →ₗ[ℂ] ℂ) :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun u v ↦ (innerSL ℂ u).toLinearMap.comp
      ((ContinuousLinearMap.apply ℂ (H ⊗[ℂ] K) v).toLinearMap.comp (tensorAction π ρ)))
    (fun u u' v ↦ LinearMap.ext fun z ↦ inner_add_left u u' (tensorAction π ρ z v))
    (fun c u v ↦ LinearMap.ext fun z ↦ inner_smul_left u (tensorAction π ρ z v) c)
    (fun u v v' ↦ LinearMap.ext fun z ↦ by
      change ⟪u, tensorAction π ρ z (v + v')⟫_ℂ = _
      rw [map_add, inner_add_right]
      rfl)
    (fun c u v ↦ LinearMap.ext fun z ↦ by
      change ⟪u, tensorAction π ρ z (c • v)⟫_ℂ = _
      rw [map_smul, inner_smul_right]
      rfl)

lemma tensorCoefficient_apply (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : D →⋆ₙₐ[ℂ] (K →L[ℂ] K))
    (u v : H ⊗[ℂ] K) (z : A ⊗[ℂ] D) :
    tensorCoefficient π ρ u v z = ⟪u, tensorAction π ρ z v⟫_ℂ :=
  rfl

/-- For [a C*-seminorm on A ⊗ D which vanishes only at zero](hyp:hp,h0), [every coefficient of a
representation π ⊗ ρ is bounded](goal). -/
theorem tensorCoefficient_mem {p : RingSeminorm (A ⊗[ℂ] D)} (hp : IsCStarSeminorm p)
    (h0 : ∀ x, p x = 0 → x = 0) (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : D →⋆ₙₐ[ℂ] (K →L[ℂ] K))
    (u v : H ⊗[ℂ] K) : tensorCoefficient π ρ u v ∈ boundedFunctionals p := by
  let G := tensorCoefficient π ρ
  -- Diagonal coefficients at elementary tensors of vectors in the unit balls.
  have h1 {ξ : H} {η : K} (hξ : ‖ξ‖ ≤ 1) (hη : ‖η‖ ≤ 1) :
      G (ξ ⊗ₜ η) (ξ ⊗ₜ η) ∈ boundedFunctionals p := by
    refine ⟨1, fun z ↦ ?_⟩
    rw [one_mul]
    refine (le_of_eq (congrArg norm ?_)).trans
      (norm_quasiState_tensor_le hp h0 (vectorFunctional_mem π hξ) (vectorFunctional_mem ρ hη) z)
    induction z with
    | zero => simp only [map_zero]
    | add z z' h h' => simp only [map_add, h, h']
    | tmul a d =>
      rw [tensorCoefficient_apply, tensorAction_tmul_tmul, TensorProduct.inner_tmul,
        sliceRight_tmul, map_smul, smul_eq_mul, weakDualLinear_apply, vectorFunctional_apply,
        vectorFunctional_apply, mul_comm]
  -- Diagonal coefficients at elementary tensors.
  have h2 (ξ : H) (η : K) : G (ξ ⊗ₜ η) (ξ ⊗ₜ η) ∈ boundedFunctionals p := by
    obtain ⟨r, hr, hrξ⟩ : ∃ r : ℝ, 0 < r ∧ ‖ξ‖ ≤ r := ⟨‖ξ‖ + 1, by positivity, by linarith⟩
    obtain ⟨s, hs, hsη⟩ : ∃ s : ℝ, 0 < s ∧ ‖η‖ ≤ s := ⟨‖η‖ + 1, by positivity, by linarith⟩
    have hr' : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hs' : ((s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have h3 : ‖((r : ℝ) : ℂ)⁻¹ • ξ‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr,
        mul_one]
      exact hrξ
    have h4 : ‖((s : ℝ) : ℂ)⁻¹ • η‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs,
        mul_one]
      exact hsη
    have h5 : ξ ⊗ₜ[ℂ] η = (((r : ℝ) : ℂ) * ((s : ℝ) : ℂ)) •
        ((((r : ℝ) : ℂ)⁻¹ • ξ) ⊗ₜ[ℂ] (((s : ℝ) : ℂ)⁻¹ • η)) := by
      rw [TensorProduct.smul_tmul_smul, smul_smul, mul_mul_mul_comm, mul_inv_cancel₀ hr',
        mul_inv_cancel₀ hs', one_mul, one_smul]
    rw [h5, map_smul, map_smulₛₗ, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (h1 h3 h4))
  -- Polarisation in the two variables.
  have h3 (ξ ξ' : H) (η : K) : G (ξ ⊗ₜ η) (ξ' ⊗ₜ η) ∈ boundedFunctionals p :=
    mem_of_diagonal_mem
      ((G.compl₂ ((TensorProduct.mk ℂ H K).flip η)).comp ((TensorProduct.mk ℂ H K).flip η))
      (boundedFunctionals p) (fun ξ ↦ h2 ξ η) ξ ξ'
  have h4 (ξ ξ' : H) (η η' : K) : G (ξ ⊗ₜ η) (ξ' ⊗ₜ η') ∈ boundedFunctionals p :=
    mem_of_diagonal_mem
      ((G.compl₂ (TensorProduct.mk ℂ H K ξ')).comp (TensorProduct.mk ℂ H K ξ))
      (boundedFunctionals p) (fun η ↦ h3 ξ ξ' η) η η'
  change G u v ∈ _
  induction u with
  | zero =>
    rw [map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | add u u' h h' =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ h h'
  | tmul ξ η =>
    induction v with
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add v v' h h' =>
      rw [map_add]
      exact Submodule.add_mem _ h h'
    | tmul ξ' η' => exact h4 ξ ξ' η η'

/-- **The spatial seminorms are the least**: for [a C*-seminorm p on A ⊗ D which vanishes only at
zero](hyp:hp,h0), [the spatial seminorm of each pair of representations is at most p](goal). -/
theorem spatialSeminorm_le_of_isCStarSeminorm {p : RingSeminorm (A ⊗[ℂ] D)}
    (hp : IsCStarSeminorm p) (h0 : ∀ x, p x = 0 → x = 0) (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (ρ : D →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (z : A ⊗[ℂ] D) : spatialSeminorm π ρ z ≤ p z :=
  spatialSeminorm_le π ρ hp (fun ξ ↦ tensorCoefficient_mem hp h0 π ρ ξ ξ) z

/-- [A C*-norm on the tensor product](hyp:hp) [dominates the spatial seminorms](goal). -/
theorem IsCStarTensorNorm.spatialSeminorm_le {p : RingNorm (A ⊗[ℂ] D)} (hp : IsCStarTensorNorm p)
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : D →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (z : A ⊗[ℂ] D) :
    spatialSeminorm π ρ z ≤ p z :=
  spatialSeminorm_le_of_isCStarSeminorm hp.isCStarSeminorm (fun _ h ↦ p.eq_zero_of_map_eq_zero' _ h)
    π ρ z

/-- [The spatial norm of two faithful representations](hyp:hπ,hρ) [is the least C*-norm on the
tensor product](goal). -/
theorem isLeast_spatialNorm {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} {ρ : D →⋆ₙₐ[ℂ] (K →L[ℂ] K)}
    (hπ : Function.Injective π) (hρ : Function.Injective ρ) :
    IsLeastCStarTensorNorm (spatialNorm π ρ hπ hρ) := by
  have h1 := isCStarSeminorm_spatialSeminorm π ρ
  exact ⟨⟨h1.1, h1.2, h1.3⟩, fun q hq x ↦ hq.spatialSeminorm_le π ρ x⟩

end Bounded

section Existence

/-- [The pairs of representations of A and D on Hilbert spaces in the universes of the
algebras](goal). -/
abbrev RepresentationPair (A : Type u) (D : Type v) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra D] :=
  HilbertRepresentation A × HilbertRepresentation D

/-- [The supremum of the spatial seminorms of all pairs of representations](goal). -/
noncomputable def leastTensorNormValue (z : A ⊗[ℂ] D) : ℝ :=
  ⨆ P : RepresentationPair A D, spatialSeminorm P.1.hom P.2.hom z

lemma bddAbove_spatialSeminorm (z : A ⊗[ℂ] D) :
    BddAbove (Set.range fun P : RepresentationPair A D ↦ spatialSeminorm P.1.hom P.2.hom z) := by
  suffices h : ∃ C : ℝ, ∀ P : RepresentationPair A D, spatialSeminorm P.1.hom P.2.hom z ≤ C by
    obtain ⟨C, hC⟩ := h
    exact ⟨C, by rintro _ ⟨P, rfl⟩; exact hC P⟩
  induction z with
  | zero => exact ⟨0, fun P ↦ (map_zero _).le⟩
  | add z z' h h' =>
    obtain ⟨C, hC⟩ := h
    obtain ⟨C', hC'⟩ := h'
    exact ⟨C + C', fun P ↦ (map_add_le_add _ _ _).trans (add_le_add (hC P) (hC' P))⟩
  | tmul a d => exact ⟨‖a‖ * ‖d‖, fun P ↦ norm_tensorAction_tmul_le P.1.hom P.2.hom a d⟩

lemma spatialSeminorm_le_leastTensorNormValue (P : RepresentationPair A D) (z : A ⊗[ℂ] D) :
    spatialSeminorm P.1.hom P.2.hom z ≤ leastTensorNormValue z :=
  le_ciSup (bddAbove_spatialSeminorm z) P

/-- [The representations of a C*-algebra separate its points](goal). -/
lemma eq_zero_of_forall_hom_eq_zero (a : A) (h : ∀ π : HilbertRepresentation A, π.hom a = 0) :
    a = 0 := by
  obtain ⟨f, hf, hfa⟩ := exists_quasiState_apply_star_mul_self_eq_sq_norm a
  obtain ⟨π, v, -, hv, -⟩ := exists_cyclicRepresentation_of_quasiState f hf
  rw [← hv, map_mul, h π, mul_zero, zero_apply, inner_zero_right] at hfa
  have h1 : ‖a‖ = 0 := by
    have h2 : ((‖a‖ : ℝ) : ℂ) = 0 := pow_eq_zero_iff two_ne_zero |>.mp hfa.symm
    exact_mod_cast h2
  exact norm_eq_zero.mp h1

instance : Nonempty (HilbertRepresentation A) :=
  let ⟨π, _⟩ := exists_cyclicRepresentation_of_quasiState (A := A) 0 (by
    refine ⟨fun a ↦ ?_, ?_⟩
    · change 0 ≤ (0 : ℂ).re ∧ (0 : ℂ).im = 0
      exact ⟨le_rfl, rfl⟩
    · rw [map_zero, norm_zero]
      exact zero_le_one)
  ⟨π⟩

/-- [The least C*-norm on the algebraic tensor product of two C*-algebras](goal), defined as a
supremum of spatial seminorms. -/
noncomputable def leastTensorNorm (A : Type u) (D : Type v) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra D] : RingNorm (A ⊗[ℂ] D) where
  toFun := leastTensorNormValue
  map_zero' := by
    refine (iSup_congr fun P ↦ map_zero _).trans ?_
    exact ciSup_const
  add_le' x y := ciSup_le fun P ↦ (map_add_le_add _ _ _).trans (add_le_add
    (spatialSeminorm_le_leastTensorNormValue P x) (spatialSeminorm_le_leastTensorNormValue P y))
  neg' x := iSup_congr fun P ↦ map_neg_eq_map _ x
  mul_le' x y := ciSup_le fun P ↦ (map_mul_le_mul _ _ _).trans (mul_le_mul
    (spatialSeminorm_le_leastTensorNormValue P x) (spatialSeminorm_le_leastTensorNormValue P y)
    (apply_nonneg _ _) ((apply_nonneg _ _).trans (spatialSeminorm_le_leastTensorNormValue P x)))
  eq_zero_of_map_eq_zero' z hz := by
    have h1 (P : RepresentationPair A D) : tensorAction P.1.hom P.2.hom z = 0 :=
      norm_le_zero_iff.mp ((spatialSeminorm_le_leastTensorNormValue P z).trans_eq hz)
    refine eq_zero_of_vectorSlice (π := fun π : HilbertRepresentation A ↦ π.hom)
      eq_zero_of_forall_hom_eq_zero fun π ξ' ξ ↦ ?_
    exact eq_zero_of_forall_hom_eq_zero _ fun ρ ↦
      apply_vectorSlice_eq_zero π.hom ρ.hom (h1 (π, ρ)) ξ' ξ

lemma leastTensorNorm_apply (z : A ⊗[ℂ] D) : leastTensorNorm A D z = leastTensorNormValue z := rfl

/-- [The least norm is a C*-norm](goal). -/
theorem isCStarTensorNorm_leastTensorNorm : IsCStarTensorNorm (leastTensorNorm A D) := by
  have h1 (P : RepresentationPair A D) := isCStarSeminorm_spatialSeminorm P.1.hom P.2.hom
  refine ⟨fun c x ↦ ?_, fun x ↦ iSup_congr fun P ↦ (h1 P).map_star x, fun x ↦ ?_⟩
  · refine (iSup_congr fun P ↦ (h1 P).map_smul c x).trans ?_
    exact (Real.mul_iSup_of_nonneg (norm_nonneg c) _).symm
  · refine le_antisymm (ciSup_le fun P ↦ ?_) ?_
    · rw [(h1 P).map_star_mul_self]
      exact mul_self_le_mul_self (apply_nonneg _ _) (spatialSeminorm_le_leastTensorNormValue P x)
    · have h2 : leastTensorNormValue x ≤ √(leastTensorNormValue (star x * x)) := by
        refine ciSup_le fun P ↦ Real.le_sqrt_of_sq_le ?_
        rw [sq, ← (h1 P).map_star_mul_self]
        exact spatialSeminorm_le_leastTensorNormValue P _
      have h3 : 0 ≤ leastTensorNormValue (star x * x) := apply_nonneg (leastTensorNorm A D) _
      calc leastTensorNormValue x * leastTensorNormValue x
          ≤ √(leastTensorNormValue (star x * x)) * √(leastTensorNormValue (star x * x)) :=
            mul_self_le_mul_self (apply_nonneg (leastTensorNorm A D) x) h2
        _ = leastTensorNormValue (star x * x) := Real.mul_self_sqrt h3

/-- **Existence of the least C*-norm** (Takesaki): [there is a least C*-norm on the algebraic tensor
product of two C*-algebras](goal). -/
theorem isLeast_leastTensorNorm : IsLeastCStarTensorNorm (leastTensorNorm A D) :=
  ⟨isCStarTensorNorm_leastTensorNorm, fun _ hq x ↦
    ciSup_le fun P ↦ hq.spatialSeminorm_le P.1.hom P.2.hom x⟩

/-- **Functoriality of the least norm**: for [*-homomorphisms φ and ψ](hyp:φ,ψ) and [least C*-norms
on the two tensor products](hyp:hp,hq), [φ ⊗ ψ is contractive](goal). -/
theorem IsLeastCStarTensorNorm.map_le {A' : Type*} {D' : Type*} [NonUnitalCStarAlgebra A']
    [NonUnitalCStarAlgebra D'] {p : RingNorm (A ⊗[ℂ] D)} {q : RingNorm (A' ⊗[ℂ] D')}
    (hp : IsLeastCStarTensorNorm p) (hq : IsLeastCStarTensorNorm q) (φ : A →⋆ₙₐ[ℂ] A')
    (ψ : D →⋆ₙₐ[ℂ] D') (z : A ⊗[ℂ] D) :
    q (TensorProduct.map (φ : A →ₗ[ℂ] A') (ψ : D →ₗ[ℂ] D') z) ≤ p z := by
  rw [eq_of_isLeastCStarTensorNorm hq isLeast_leastTensorNorm]
  refine ciSup_le fun P ↦ ?_
  have h1 (z : A ⊗[ℂ] D) : tensorAction P.1.hom P.2.hom
      (TensorProduct.map (φ : A →ₗ[ℂ] A') (ψ : D →ₗ[ℂ] D') z) =
        tensorAction (P.1.hom.comp φ) (P.2.hom.comp ψ) z := by
    induction z with
    | zero => simp only [map_zero]
    | add z z' h h' => simp only [map_add, h, h']
    | tmul a d => rfl
  exact (congrArg norm (h1 z)).trans_le (hp.1.spatialSeminorm_le _ _ z)

end Existence

end Toolkit.Foundations.Operator.Nuclearity
