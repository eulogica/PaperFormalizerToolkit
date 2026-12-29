module

public import Toolkit.Staging.CStarTensorNorms.ToeplitzNorm
public import Toolkit.Staging.NuclearTensorPowers.CommutingSystem

/-!
# Tensor norms on tensor powers of nuclear algebras

Let E be the tensor product of a unital C*-algebra A with a tensor power of a simple nuclear
C*-algebra N. A C*-seminorm on E ⊗ D which is bounded on A ⊗ D by a multiple of the least C*-norm is
bounded by the least C*-norm. So E is nuclear if A is nuclear, and exact if A is exact. The proof
compares the seminorms on the finite stages of E, where a further copy of N is added in each
step. -/

@[expose] public section

noncomputable section

namespace Toolkit.Staging.NuclearTensorPowers

open Toolkit.Foundations.Operator Toolkit.Foundations.Operator.Nuclearity
  Toolkit.Staging.NuclearCompressions
open scoped CStarAlgebra TensorProduct

universe a n e i v

variable {A : Type a} {N : Type n} {E : Type e} {I : Type i} [CStarAlgebra A] [CStarAlgebra N]
  [CStarAlgebra E] {D : Type v} [NonUnitalCStarAlgebra D]

variable (D) in
/-- [The action of N on E ⊗ D by left multiplication of the first factor](goal). -/
def leftTensorAction (τ : N →⋆ₐ[ℂ] E) : N →ₐ[ℂ] Module.End ℂ (E ⊗[ℂ] D) :=
  (Module.End.rTensorAlgHom ℂ E D).comp (leftAction τ)

lemma leftTensorAction_apply (τ : N →⋆ₐ[ℂ] E) (m : N) (z : E ⊗[ℂ] D) :
    leftTensorAction D τ m z = LinearMap.rTensor D (LinearMap.mulLeft ℂ (τ m)) z := rfl

lemma leftTensorAction_tmul (τ : N →⋆ₐ[ℂ] E) (m : N) (x : E) (d : D) :
    leftTensorAction D τ m (x ⊗ₜ[ℂ] d) = (τ m * x) ⊗ₜ[ℂ] d := rfl

variable (D) in
/-- [The *-subalgebra S ⊗ D of E ⊗ D](goal). -/
def tensorSubalgebra (S : StarSubalgebra ℂ E) : NonUnitalStarSubalgebra ℂ (E ⊗[ℂ] D) where
  __ := tensorSubspace D (Subalgebra.toSubmodule S.toSubalgebra)
  mul_mem' hx hy := mul_mem_tensorSubspace (fun _ ha _ hb ↦ S.mul_mem ha hb) hx hy
  star_mem' hx := star_mem_tensorSubspace (fun _ ha ↦ star_mem (s := S) ha) hx

variable {τ : N →⋆ₐ[ℂ] E} {S : StarSubalgebra ℂ E}

/-- If [S commutes with the image of τ](hyp:h), then [N acts on E ⊗ D by multipliers that commute
with S ⊗ D](goal). -/
lemma isCommutingMultiplier_tensor (h : ∀ m, ∀ x ∈ S, Commute (τ m) x) :
    IsCommutingMultiplier (leftTensorAction D τ) (tensorSubalgebra D S) where
  map_mul m x y := by
    induction x with
    | zero => simp only [zero_mul, map_zero]
    | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
    | tmul a d =>
      induction y with
      | zero => simp only [mul_zero, map_zero]
      | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
      | tmul b d' =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, leftTensorAction_tmul, leftTensorAction_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
  star_mul m x y := by
    induction x with
    | zero => simp only [map_zero, star_zero, zero_mul]
    | add x x' hx hx' => simp only [add_mul, map_add, star_add, hx, hx']
    | tmul a d =>
      induction y with
      | zero => simp only [mul_zero, map_zero]
      | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
      | tmul b d' =>
        rw [leftTensorAction_tmul, leftTensorAction_tmul, TensorProduct.star_tmul,
          TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, star_mul, map_star, mul_assoc]
  comm m x hx y := by
    refine (tensorSubspace_le (U := LinearMap.eqLocus
      (LinearMap.mulRight ℂ (leftTensorAction D τ m y))
      ((leftTensorAction D τ m).comp (LinearMap.mulRight ℂ y))) fun a ha d ↦ ?_) hx
    change a ⊗ₜ[ℂ] d * leftTensorAction D τ m y = leftTensorAction D τ m (a ⊗ₜ[ℂ] d * y)
    induction y with
    | zero => simp only [mul_zero, map_zero]
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | tmul b d' =>
      rw [leftTensorAction_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, leftTensorAction_tmul, ← mul_assoc, ← mul_assoc,
        (h m a ha).eq]
  map_star m x hx := by
    let U : Submodule ℂ (E ⊗[ℂ] D) :=
      { carrier := {x | star (leftTensorAction D τ m x) = leftTensorAction D τ (star m) (star x)}
        zero_mem' := by
          change star (leftTensorAction D τ m 0) = leftTensorAction D τ (star m) (star 0)
          simp only [star_zero, map_zero]
        add_mem' := fun {x y} hx hy ↦ by
          change star (leftTensorAction D τ m (x + y)) =
            leftTensorAction D τ (star m) (star (x + y))
          rw [map_add, star_add, star_add, map_add, show _ = _ from hx, show _ = _ from hy]
        smul_mem' := fun c x hx ↦ by
          change star (leftTensorAction D τ m (c • x)) =
            leftTensorAction D τ (star m) (star (c • x))
          rw [map_smul, star_smul, star_smul, map_smul, show _ = _ from hx] }
    refine (tensorSubspace_le (U := U) fun b hb d ↦ ?_) hx
    change star (leftTensorAction D τ m (b ⊗ₜ[ℂ] d)) =
      leftTensorAction D τ (star m) (star (b ⊗ₜ[ℂ] d))
    rw [leftTensorAction_tmul, TensorProduct.star_tmul, TensorProduct.star_tmul,
      leftTensorAction_tmul, star_mul, ← map_star,
      (h (star m) (star b) (star_mem (s := S) hb)).eq]

/-- [The tensor product of the span of the products τ(m) x with D](hyp:hz) is [spanned by the
products of the elements of S ⊗ D with N](goal). -/
lemma mem_span_of_mem_products {z : E ⊗[ℂ] D} (hz : z ∈ tensorSubspace D (products τ S)) :
    z ∈ Submodule.span ℂ {y | ∃ m, ∃ x ∈ tensorSubalgebra D S, leftTensorAction D τ m x = y} := by
  refine (tensorSubspace_le fun b hb d ↦ ?_) hz
  rw [products] at hb
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨m, x, hx, rfl⟩ := hb
    exact Submodule.subset_span ⟨m, x ⊗ₜ d, tmul_mem_tensorSubspace hx d,
      leftTensorAction_tmul τ m x d⟩
  | zero =>
    rw [TensorProduct.zero_tmul]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [TensorProduct.add_tmul]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [← TensorProduct.smul_tmul']
    exact Submodule.smul_mem _ _ hx

variable [PartialOrder N] [StarOrderedRing N] {p q : RingSeminorm (E ⊗[ℂ] D)}

/-- Let [N be simple with the completely positive approximation property](hyp:hNs,hN), and let [S
commute with the image of τ](hyp:h). If [two C*-seminorms](hyp:hp,hq) satisfy [q ≤ p on S ⊗
D](hyp:hpq), then [q ≤ p](goal) on the tensor product of D with [the closed algebra generated by
elements of S and of the image of τ](hyp:hT). -/
theorem le_on_tensor_closure (hNs : IsSimpleRing N)
    (hN : CompletelyPositiveApproximationProperty N) (h : ∀ m, ∀ x ∈ S, Commute (τ m) x)
    (hp : IsCStarSeminorm p) (hq : IsCStarSeminorm q)
    (hpq : ∀ z ∈ tensorSubspace D (Subalgebra.toSubmodule S.toSubalgebra), q z ≤ p z) {T : Set E}
    (hT : T ⊆ S ∪ Set.range τ) : ∀ z ∈ tensorSubspace D (Subalgebra.toSubmodule
      (StarAlgebra.adjoin ℂ T).topologicalClosure.toSubalgebra), q z ≤ p z :=
  le_on_tensorSubspace_closure (N := Subalgebra.toSubmodule
    (StarAlgebra.adjoin ℂ T).toSubalgebra) hp hq fun _ hz ↦
      le_on_products hNs hN hp hq (isCommutingMultiplier_tensor h) hpq
        (mem_span_of_mem_products (tensorSubspace_mono (adjoin_subset_products h hT) hz))

variable {α : A →⋆ₐ[ℂ] E} {σ : I → N →⋆ₐ[ℂ] E}

/-- **Tensor powers and tensor norms**: let [E be the tensor product of A and a tensor power of
N](hyp:h), where [N is simple with the completely positive approximation property](hyp:hNs,hN).
Then [the inclusion of A in E controls the tensor norms](goal). -/
theorem IsTensorPower.controlsTensorNorms (hNs : IsSimpleRing N)
    (hN : CompletelyPositiveApproximationProperty N) (h : IsTensorPower α σ) :
    ControlsTensorNorms.{a, v, e} α.toNonUnitalStarAlgHom := by
  classical
  intro D _ q hq ⟨c, hc⟩ z
  have hp : IsCStarSeminorm (leastTensorNorm E D).toRingSeminorm :=
    (isCStarTensorNorm_leastTensorNorm (A := E) (D := D)).isCStarSeminorm
  -- The comparison on the finite stages.
  have h1 (s : Finset I) : ∀ z ∈ tensorSubspace D (Subalgebra.toSubmodule
      (stage α σ s).toSubalgebra), q z ≤ (leastTensorNorm E D).toRingSeminorm z := by
    induction s using Finset.induction_on with
    | empty =>
      intro z hz
      refine hp.le_of_le_mul hq (s := tensorSubalgebra D (stage α σ ∅)) (C := c)
        (fun x hx y hy ↦ mul_mem hx hy) (fun x hx ↦ star_mem hx) (fun x hx ↦ ?_) hz
      obtain ⟨y, rfl⟩ : ∃ y : A ⊗[ℂ] D, TensorProduct.map
          ((α.toNonUnitalStarAlgHom : A →⋆ₙₐ[ℂ] E) : A →ₗ[ℂ] E)
            ((NonUnitalStarAlgHom.id ℂ D : D →⋆ₙₐ[ℂ] D) : D →ₗ[ℂ] D) y = x := by
        refine (tensorSubspace_le (U := LinearMap.range (TensorProduct.map
          ((α.toNonUnitalStarAlgHom : A →⋆ₙₐ[ℂ] E) : A →ₗ[ℂ] E)
            ((NonUnitalStarAlgHom.id ℂ D : D →⋆ₙₐ[ℂ] D) : D →ₗ[ℂ] D))) fun b hb d ↦ ?_) hx
        obtain ⟨a, rfl⟩ := stage_empty_subset h.injective hb
        exact ⟨a ⊗ₜ d, rfl⟩
      refine (hc y).trans_eq (congrArg (c * ·) ?_)
      exact (isLeast_leastTensorNorm.map_eq isLeast_leastTensorNorm (φ := α.toNonUnitalStarAlgHom)
        h.injective Function.injective_id y).symm
    | insert k s hk ih =>
      exact le_on_tensor_closure hNs hN (fun m x hx ↦ h.commute_stage hk m hx) hp hq ih
        (stage_insert_subset s k)
  -- The union of the finite stages is dense.
  let M (s : Finset I) : Submodule ℂ E := Subalgebra.toSubmodule (stage α σ s).toSubalgebra
  have hM : Directed (· ≤ ·) M := directed_of_isDirected_le fun s t hst ↦ stage_mono hst
  have h2 : ∀ z ∈ tensorSubspace D (⨆ s, M s), q z ≤ (leastTensorNorm E D).toRingSeminorm z := by
    intro z hz
    obtain ⟨s, hs⟩ := mem_tensorSubspace_iSup hM hz
    exact h1 s z hs
  refine le_on_tensorSubspace_closure hp hq h2 z ?_
  have h3 : (⨆ s, M s).topologicalClosure = ⊤ := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top]
    refine (dense_stages h.generates).mono (Set.iUnion_subset fun s x hx ↦ ?_)
    exact (le_iSup M s) hx
  rw [h3]
  exact mem_tensorSubspace_top z

/-- **Nuclearity of tensor powers**: [the tensor product of A and a tensor power of N](hyp:h) [is
nuclear](goal) if [A is nuclear](hyp:hA) and [N is simple with the completely positive approximation
property](hyp:hNs,hN). -/
theorem IsTensorPower.nuclear (hNs : IsSimpleRing N)
    (hN : CompletelyPositiveApproximationProperty N) (h : IsTensorPower α σ)
    (hA : HasUniqueCStarTensorNorm.{a, v} A) : HasUniqueCStarTensorNorm.{e, v} E :=
  hA.of_controls (j := α.toNonUnitalStarAlgHom) h.injective (h.controlsTensorNorms hNs hN)

end Toolkit.Staging.NuclearTensorPowers
