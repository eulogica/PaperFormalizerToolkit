module

public import Papers.DixmierSpectra260926319v2.Certificate.ExactnessLifting

/-!
# Exactness passes to subalgebras

Let A be a C*-subalgebra of B, and let q : D → Q be a surjective *-homomorphism with kernel I. A
bounded lift in B ⊗ D of a tensor in A ⊗ Q differs from an arbitrary lift in A ⊗ D by a tensor in
B ⊗ I. Multiplication by 1 - e in the second factor, for an approximate unit e of I, removes the
difference and gives a bounded lift in A ⊗ D.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator Toolkit.Foundations.Operator.Nuclearity Filter Topology
open scoped CStarAlgebra TensorProduct

universe u v w

variable {A : Type u} {B : Type w} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {I D Q : Type v} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra Q]

local notation "ν" => minimalCStarTensorNorm

/-- Multiplication by 1 - d in the second factor. -/
private noncomputable def cut (A : Type u) [NonUnitalCStarAlgebra A] (d : D) :
    A ⊗[ℂ] D →ₗ[ℂ] A ⊗[ℂ] D :=
  LinearMap.lTensor A (LinearMap.id - LinearMap.mulLeft ℂ d)

private theorem cut_tmul (d : D) (a : A) (x : D) :
    cut A d (a ⊗ₜ[ℂ] x) = a ⊗ₜ[ℂ] (x - d * x) := rfl

private theorem norm_cut_le {d : D} (hd : ‖d‖ ≤ 1) (x : A ⊗[ℂ] D) :
    ν A D (cut A d x) ≤ 2 * ν A D x := by
  have hp : IsCStarSeminorm (ν A D).toRingSeminorm :=
    (isLeast_minimalCStarTensorNorm A D).1.isCStarSeminorm
  have h1 : cut A d x = rightUnitizationAction A D (1 - (d : Unitization ℂ D)) x := by
    induction x with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a x =>
      rw [cut_tmul, rightUnitizationAction_tmul, map_sub, map_one, LinearMap.sub_apply,
        unitizationAction_inr]
      rfl
  rw [h1]
  refine (hp.right_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _))
  refine (norm_sub_le _ _).trans ?_
  rw [Unitization.norm_inr, norm_one]
  linarith

private theorem tendsto_cut_range [PartialOrder I] [StarOrderedRing I] (i : I →⋆ₙₐ[ℂ] D)
    (z : B ⊗[ℂ] I) :
    Tendsto (fun e ↦ ν B D (cut B (i e) (LinearMap.lTensor B (i : I →ₗ[ℂ] D) z)))
      (CStarAlgebra.approximateUnit I) (𝓝 0) := by
  induction z with
  | zero => simp only [map_zero, tendsto_const_nhds]
  | add x y hx hy =>
    refine squeeze_zero (fun e ↦ apply_nonneg _ _) (fun e ↦ ?_) (by simpa using hx.add hy)
    rw [map_add, map_add]
    exact map_add_le_add _ _ _
  | tmul b c =>
    have hp : IsCStarSeminorm (ν B D).toRingSeminorm :=
      (isLeast_minimalCStarTensorNorm B D).1.isCStarSeminorm
    have h1 : Tendsto (fun e : I ↦ ‖b‖ * ‖c - e * c‖) (CStarAlgebra.approximateUnit I) (𝓝 0) := by
      have h2 := (CStarAlgebra.increasingApproximateUnit I).tendsto_mul_right c
      simpa using ((tendsto_const_nhds.sub h2).norm.const_mul ‖b‖ :
        Tendsto (fun e : I ↦ ‖b‖ * ‖c - e * c‖) _ (𝓝 (‖b‖ * ‖c - c‖)))
    refine squeeze_zero (fun e ↦ apply_nonneg _ _) (fun e ↦ ?_) h1
    change ν B D (b ⊗ₜ[ℂ] (i c - i e * i c)) ≤ _
    refine (hp.tmul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← map_mul, ← map_sub]
    exact NonUnitalStarAlgHom.norm_apply_le _ _

/-- **Exactness passes to subalgebras**: if [B is exact](hyp:hB) and [A embeds in B](hyp:hf), then
[A is exact](goal). -/
theorem CStarExact.of_injective (hB : CStarExact.{w, v} B) {f : A →⋆ₙₐ[ℂ] B}
    (hf : Function.Injective f) : CStarExact.{u, v} A := by
  refine (cstarExact_iff_hasBoundedLifts A).mpr fun I D Q _ _ _ i q hex ↦ ?_
  let _ := CStarAlgebra.spectralOrder I
  let _ := CStarAlgebra.spectralOrderedRing I
  obtain ⟨K, hK0, hK⟩ := (cstarExact_iff_hasBoundedLifts B).mp hB I D Q i q hex
  obtain ⟨-, hq, hker⟩ := hex
  let fD : A ⊗[ℂ] D →ₗ[ℂ] B ⊗[ℂ] D := LinearMap.rTensor D (f : A →ₗ[ℂ] B)
  let fQ : A ⊗[ℂ] Q →ₗ[ℂ] B ⊗[ℂ] Q := LinearMap.rTensor Q (f : A →ₗ[ℂ] B)
  have hnD (x : A ⊗[ℂ] D) : ν B D (fD x) = ν A D x :=
    (isLeast_minimalCStarTensorNorm A D).map_eq (isLeast_minimalCStarTensorNorm B D)
      (ψ := NonUnitalStarAlgHom.id ℂ D) hf Function.injective_id x
  have hnQ (y : A ⊗[ℂ] Q) : ν B Q (fQ y) = ν A Q y :=
    (isLeast_minimalCStarTensorNorm A Q).map_eq (isLeast_minimalCStarTensorNorm B Q)
      (ψ := NonUnitalStarAlgHom.id ℂ Q) hf Function.injective_id y
  have hqf (x : A ⊗[ℂ] D) : LinearMap.lTensor B (q : D →ₗ[ℂ] Q) (fD x) =
      fQ (LinearMap.lTensor A (q : D →ₗ[ℂ] Q) x) := by
    induction x with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a x => rfl
  have hcut (d : D) (x : A ⊗[ℂ] D) : fD (cut A d x) = cut B d (fD x) := by
    induction x with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a x => rfl
  have hqcut (e : I) (x : A ⊗[ℂ] D) : LinearMap.lTensor A (q : D →ₗ[ℂ] Q) (cut A (i e) x) =
      LinearMap.lTensor A (q : D →ₗ[ℂ] Q) x := by
    induction x with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a x =>
      change a ⊗ₜ[ℂ] q (x - i e * x) = a ⊗ₜ[ℂ] q x
      rw [map_sub, map_mul, (hker (i e)).mpr ⟨e, rfl⟩, zero_mul, sub_zero]
  have hexB : Function.Exact (LinearMap.lTensor B (i : I →ₗ[ℂ] D))
      (LinearMap.lTensor B (q : D →ₗ[ℂ] Q)) :=
    lTensor_exact B (f := (i : I →ₗ[ℂ] D)) (g := (q : D →ₗ[ℂ] Q)) hker hq
  refine ⟨2 * K + 1, by positivity, fun y ↦ ?_⟩
  by_cases hy : y = 0
  · exact ⟨0, by rw [map_zero, hy], by rw [hy, map_zero, map_zero, mul_zero]⟩
  have hypos : 0 < ν A Q y := lt_of_le_of_ne (apply_nonneg _ _) fun h ↦
    hy ((ν A Q).eq_zero_of_map_eq_zero' y h.symm)
  obtain ⟨x₀, hx₀⟩ := LinearMap.lTensor_surjective A (g := (q : D →ₗ[ℂ] Q)) hq y
  obtain ⟨b, hb, hbn⟩ := hK (fQ y)
  rw [hnQ] at hbn
  obtain ⟨z, hz⟩ : fD x₀ - b ∈ Set.range (LinearMap.lTensor B (i : I →ₗ[ℂ] D)) := by
    refine (hexB _).mp ?_
    rw [map_sub, hqf, hx₀, hb, sub_self]
  obtain ⟨e, he, he1⟩ := (((tendsto_cut_range i z).eventually (gt_mem_nhds hypos)).and
    (CStarAlgebra.increasingApproximateUnit I).eventually_norm).exists
  refine ⟨cut A (i e) x₀, (hqcut e x₀).trans hx₀, ?_⟩
  have h1 : fD x₀ = b + LinearMap.lTensor B (i : I →ₗ[ℂ] D) z := by rw [hz]; abel
  rw [← hnD, hcut, h1, map_add]
  calc ν B D (cut B (i e) b + cut B (i e) (LinearMap.lTensor B (i : I →ₗ[ℂ] D) z))
      ≤ ν B D (cut B (i e) b) + ν B D (cut B (i e) (LinearMap.lTensor B (i : I →ₗ[ℂ] D) z)) :=
        map_add_le_add _ _ _
    _ ≤ 2 * (K * ν A Q y) + ν A Q y := by
        refine add_le_add ((norm_cut_le ((NonUnitalStarAlgHom.norm_apply_le i e).trans he1) b).trans
          ?_) he.le
        exact mul_le_mul_of_nonneg_left hbn (by norm_num)
    _ = (2 * K + 1) * ν A Q y := by ring

end Papers.DixmierSpectra260926319v2.Certificate
