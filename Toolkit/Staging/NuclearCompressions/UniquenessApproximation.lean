module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Toolkit.Staging.CStarTensorNorms.CommutantFunctionals
public import Toolkit.Staging.CStarTensorNorms.CommutantMultiplication
public import Toolkit.Staging.NuclearCompressions.ApproximationUniqueness
public import Toolkit.Staging.NuclearCompressions.MatrixFactorization

/-!
# Nuclearity and the completely positive approximation property

A C*-algebra A has a unique C*-norm on its tensor product with each C*-algebra if and only if the
identity of A is approximated on finite sets by compositions of contractive completely positive maps
through matrix algebras. This is a theorem of Choi and Effros and of Kirchberg.

Suppose that the C*-norms are unique, and that the identity is not approximated on a finite set by
the maps which factor through matrix algebras. A functional separates it from the cone of these
maps. Its components have the form a ↦ ⟨ξ, y π(a) ξ⟩ for one cyclic representation π and operators y
in the commutant of π(A). So the functional is the value at ξ of the operator of an element z of the
tensor product of A and the commutant. On the cone it gives the values of the operator (λ ⊗ id)(z),
for a faithful representation λ, at a dense set of vectors. So this operator has a nonnegative real
part. By the uniqueness of the C*-norm, the same holds for the first operator, a contradiction. -/

@[expose] public section

namespace Toolkit.Staging.NuclearCompressions

open Toolkit.Tricks.Analysis.Normed Toolkit.Foundations.Operator
  Toolkit.Foundations.Operator.Nuclearity Filter Topology
open scoped TensorProduct CStarAlgebra ComplexOrder InnerProductSpace

universe u v w

variable {A : Type u} [NonUnitalCStarAlgebra A]

section Vectors

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- [The vectors ∑ k_s ⊗ π(b_s) ξ](goal), as the image of a linear map on K ⊗ A. -/
noncomputable def cyclicVectorMap (K : Type w) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H) : K ⊗[ℂ] A →ₗ[ℂ] K ⊗[ℂ] H :=
  LinearMap.lTensor K
    ((ContinuousLinearMap.apply ℂ H ξ).toLinearMap.comp (π : A →ₗ[ℂ] (H →L[ℂ] H)))

omit [CompleteSpace K] in
lemma cyclicVectorMap_tmul (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (k : K) (b : A) :
    cyclicVectorMap K π ξ (k ⊗ₜ b) = k ⊗ₜ π b ξ := rfl

omit [CompleteSpace K] in
/-- [For a cyclic vector ξ](hyp:hd), [the vectors ∑ k_s ⊗ π(b_s) ξ are dense in K ⊗ H](goal). -/
lemma denseRange_cyclicVectorMap {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} {ξ : H}
    (hd : DenseRange fun a ↦ π a ξ) : DenseRange (cyclicVectorMap K π ξ) := by
  let V := (LinearMap.range (cyclicVectorMap K π ξ)).topologicalClosure
  suffices h : ∀ W, W ∈ V from h
  intro W
  induction W with
  | zero => exact V.zero_mem
  | add W W' h h' => exact V.add_mem h h'
  | tmul k v =>
    have h1 : Continuous fun v : H ↦ k ⊗ₜ[ℂ] v := by
      refine AddMonoidHomClass.continuous_of_bound (TensorProduct.mk ℂ K H k) ‖k‖ fun v ↦ ?_
      exact (TensorProduct.norm_tmul k v).le
    refine map_mem_closure h1 (hd v) ?_
    rintro _ ⟨b, rfl⟩
    exact ⟨k ⊗ₜ b, rfl⟩

/-- **The form of an element of A ⊗ D**: let [y_i be operators in the commutant of
π(A)](hyp:d) with [g_i(a) = ⟨ξ, y_i π(a) ξ⟩](hyp:hg). For the vector W = ∑ k_s ⊗ π(b_s) ξ and the
element z = ∑ a_i ⊗ y_i, [⟨W, (λ ⊗ id)(z) W⟩ is the sum of the numbers g_i(S(a_i))](goal), where
S(a) = ∑ ⟨k_s, λ(a) k_t⟩ b_s* b_t. -/
lemma inner_cyclicVectorMap (l : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    {ι : Type*} [Fintype ι] (a : ι → A) (d : ι → commutantAlgebra π) (g : ι → WeakDual ℂ A)
    (hg : ∀ i a, ⟪ξ, (d i : H →L[ℂ] H) (π a ξ)⟫_ℂ = g i a) {n : ℕ} (x : Fin n → K)
    (b : Fin n → A) :
    ⟪cyclicVectorMap K π ξ (∑ s, x s ⊗ₜ b s), tensorAction l (commutantInclusion π)
      (∑ i, a i ⊗ₜ d i) (cyclicVectorMap K π ξ (∑ s, x s ⊗ₜ b s))⟫_ℂ =
        ∑ i, g i (∑ s, ∑ t, ⟪x s, l (a i) (x t)⟫_ℂ • (star (b s) * b t)) := by
  have h1 (i : ι) (s t : Fin n) : ⟪π (b s) ξ, (d i : H →L[ℂ] H) (π (b t) ξ)⟫_ℂ =
      g i (star (b s) * b t) := by
    rw [← hg, map_mul, map_star, mul_apply_eq_comp, ← mul_apply_eq_comp,
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
      ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← mul_assoc,
      commutantAlgebra_comm]
  have h2 (i : ι) (s t : Fin n) : ⟪x s ⊗ₜ[ℂ] π (b s) ξ, tensorAction l (commutantInclusion π)
      (a i ⊗ₜ d i) (x t ⊗ₜ π (b t) ξ)⟫_ℂ = g i (⟪x s, l (a i) (x t)⟫_ℂ • (star (b s) * b t)) := by
    rw [tensorAction_tmul_tmul, TensorProduct.inner_tmul, map_smul, smul_eq_mul, ← h1]
    rfl
  simp only [map_sum, cyclicVectorMap_tmul, sum_apply, sum_inner, inner_sum, h2]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

end Vectors

variable [PartialOrder A] [StarOrderedRing A]

/-- [If the C*-norm on each tensor product with A is unique](hyp:hA), then [the identity of A is
approximated on finite sets by maps which factor through matrix algebras](goal). -/
theorem exists_factorsThroughMatrices (hA : HasUniqueCStarTensorNorm.{u, u} A) (F : Finset A)
    {ε : ℝ} (hε : 0 < ε) : ∃ S : A → A, FactorsThroughMatrices S ∧ ∀ a ∈ F, ‖S a - a‖ < ε := by
  classical
  -- The cone of the maps, restricted to the finite set.
  let C : Set (F → A) := {v | ∃ S : A → A, FactorsThroughMatrices S ∧ ∀ i, v i = S i}
  let v₀ : F → A := fun i ↦ i
  by_cases hv : v₀ ∈ closure C
  · obtain ⟨v, ⟨S, hS, hvS⟩, hd⟩ := Metric.mem_closure_iff.mp hv ε hε
    refine ⟨S, hS, fun a ha ↦ ?_⟩
    have h1 := (norm_le_pi_norm (v₀ - v) ⟨a, ha⟩).trans_lt (by rwa [← dist_eq_norm])
    rw [Pi.sub_apply, hvS, norm_sub_rev] at h1
    exact h1
  exfalso
  have hsmul {v : F → A} (hv : v ∈ C) {r : ℝ} (hr : 0 ≤ r) : (r : ℂ) • v ∈ C := by
    obtain ⟨S, hS, hvS⟩ := hv
    exact ⟨_, hS.smul hr, fun i ↦ congrArg ((r : ℂ) • ·) (hvS i)⟩
  have hconv : Convex ℝ C := by
    intro v hv w hw r s hr hs _
    obtain ⟨S, hS, hvS⟩ := hsmul hv hr
    obtain ⟨S', hS', hwS⟩ := hsmul hw hs
    exact ⟨_, hS.add hS', fun i ↦ congrArg₂ (· + ·) (hvS i) (hwS i)⟩
  have h0 := RCLike.geometric_hahn_banach_point_closed (𝕜 := ℂ) (E := F → A) hconv.closure
    isClosed_closure hv
  obtain ⟨f, r, hf0, hfC⟩ := h0
  replace hf0 : (f v₀).re < r := hf0
  replace hfC : ∀ v ∈ C, r < (f v).re := fun v hv ↦ hfC v (subset_closure hv)
  have hr : r < 0 := by
    have h1 := hfC 0 ⟨_, factorsThroughMatrices_zero, fun _ ↦ rfl⟩
    rwa [map_zero, Complex.zero_re] at h1
  -- The functional is nonnegative on the cone.
  have hpos {v : F → A} (hv : v ∈ C) : 0 ≤ (f v).re := by
    by_contra! hneg
    have h1 := hfC _ (hsmul hv (div_nonneg_of_nonpos hr.le hneg.le))
    rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul, div_mul_cancel₀ _ hneg.ne] at h1
    exact lt_irrefl _ h1
  -- The components of the functional.
  let g : F → WeakDual ℂ A := fun i ↦
    StrongDual.toWeakDual (f.comp (ContinuousLinearMap.single ℂ (fun _ : F ↦ A) i))
  have hg (v : F → A) : f v = ∑ i, g i (v i) := by
    conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
    rfl
  obtain ⟨π, ξ, y, hd, hy, hyg⟩ := exists_cyclic_commutant g
  let d : F → commutantAlgebra π.hom := fun i ↦ ⟨y i, mem_commutantAlgebra (hy i)⟩
  let z : A ⊗[ℂ] commutantAlgebra π.hom := ∑ i : F, (i : A) ⊗ₜ d i
  obtain ⟨l, hl⟩ := exists_faithful_hilbertRepresentation A
  -- The operator of z has a nonnegative real part.
  have hz (W : l.H ⊗[ℂ] π.H) :
      0 ≤ (⟪W, tensorAction l.hom (commutantInclusion π.hom) z W⟫_ℂ).re := by
    refine DenseRange.induction_on (denseRange_cyclicVectorMap (K := l.H) hd) W ?_ fun w ↦ ?_
    · refine isClosed_le continuous_const (Complex.continuous_re.comp ?_)
      exact continuous_id.inner (ContinuousLinearMap.continuous _)
    · obtain ⟨n, x, b, rfl⟩ : ∃ (n : ℕ) (x : Fin n → l.H) (b : Fin n → A),
          w = ∑ i, x i ⊗ₜ[ℂ] b i := by
        obtain ⟨F, hF⟩ := TensorProduct.exists_finset w
        refine ⟨F.card, fun i ↦ (F.equivFin.symm i).1.1, fun i ↦ (F.equivFin.symm i).1.2, ?_⟩
        rw [hF, ← Finset.sum_coe_sort F fun x ↦ x.1 ⊗ₜ[ℂ] x.2]
        exact (Equiv.sum_comp F.equivFin.symm fun x : F ↦ x.1.1 ⊗ₜ[ℂ] x.1.2).symm
      rw [inner_cyclicVectorMap l.hom π.hom ξ (fun i : F ↦ (i : A)) d g hyg x b]
      have h1 := hpos (v := fun i ↦ ∑ s, ∑ t, ⟪x s, l.hom i (x t)⟫_ℂ • (star (b s) * b t))
        ⟨_, factorsThroughMatrices_coefficient l.hom x b, fun _ ↦ rfl⟩
      rwa [hg] at h1
  have h1 := re_inner_commutantMul_nonneg π.hom hA hl hd hz
  have h2 : ⟪ξ, commutantMul π.hom z ξ⟫_ℂ = f v₀ := by
    rw [hg, map_sum, sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hyg, commutantMul_tmul, ← mul_apply_eq_comp, hy]
  rw [h2] at h1
  linarith

/-- [If the C*-norm on each tensor product with A is unique](hyp:hA), then [A has the completely
positive approximation property](goal). -/
theorem completelyPositiveApproximation_of_hasUniqueCStarTensorNorm
    (hA : HasUniqueCStarTensorNorm.{u, u} A) : CompletelyPositiveApproximationProperty A :=
  completelyPositiveApproximation_of_factorization fun F _ hε ↦
    exists_factorsThroughMatrices hA F hε

/-- **The theorem of Choi and Effros and of Kirchberg**: [a C*-algebra has a unique C*-norm on its
tensor product with each C*-algebra if and only if it has the completely positive approximation
property](goal). -/
theorem hasUniqueCStarTensorNorm_iff_completelyPositiveApproximation :
    HasUniqueCStarTensorNorm.{u, u} A ↔ CompletelyPositiveApproximationProperty A :=
  ⟨completelyPositiveApproximation_of_hasUniqueCStarTensorNorm,
    hasUniqueCStarTensorNorm_of_completelyPositiveApproximation⟩

omit [PartialOrder A] [StarOrderedRing A] in
/-- [The uniqueness of the C*-norm on the tensor products with the C*-algebras in the universe of
A](hyp:hA) implies [the uniqueness on the tensor products with all C*-algebras](goal). -/
theorem _root_.Toolkit.Foundations.Operator.Nuclearity.HasUniqueCStarTensorNorm.lift_universe
    (hA : HasUniqueCStarTensorNorm.{u, u} A) : HasUniqueCStarTensorNorm.{u, v} A := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  exact hasUniqueCStarTensorNorm_of_completelyPositiveApproximation
    (completelyPositiveApproximation_of_hasUniqueCStarTensorNorm hA)

end Toolkit.Staging.NuclearCompressions
