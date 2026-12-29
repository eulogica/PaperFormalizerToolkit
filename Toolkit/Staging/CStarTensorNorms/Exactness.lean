module

public import Toolkit.Staging.CStarTensorNorms.QuotientNorm
public import Mathlib.Analysis.Normed.Group.HomCompletion
public import Mathlib.Analysis.Normed.Group.ControlledClosure
public import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Tensor products with a nuclear C*-algebra preserve exact sequences

The least C*-norm is compatible with injective *-homomorphisms. If the C*-norm on A ⊗ Q is unique,
it is the quotient of the least norm on A ⊗ D along each surjective *-homomorphism D → Q. Therefore
the completed sequence 0 → A ⊗ I → A ⊗ D → A ⊗ Q → 0 is exact. -/

@[expose] public section

namespace Toolkit.Foundations.Operator.Nuclearity

open UniformSpace
open scoped TensorProduct

universe u v w x

section Injective

variable {A : Type u} {D : Type v} {A' : Type w} {D' : Type x} [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra D']

lemma map_starAlgHom_injective {φ : A →⋆ₙₐ[ℂ] A'} {ψ : D →⋆ₙₐ[ℂ] D'} (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) :
    Function.Injective (TensorProduct.map (φ : A →ₗ[ℂ] A') (ψ : D →ₗ[ℂ] D')) :=
  TensorProduct.map_injective_of_flat_flat _ _ hφ hψ

/-- [The restriction of a C*-norm](hyp:hq) along [the tensor product of two injective
*-homomorphisms](hyp:hφ,hψ), [as a norm](goal). -/
noncomputable def pullbackNorm (q : RingNorm (A' ⊗[ℂ] D')) {φ : A →⋆ₙₐ[ℂ] A'} {ψ : D →⋆ₙₐ[ℂ] D'}
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ) : RingNorm (A ⊗[ℂ] D) where
  toFun z := q (TensorProduct.map (φ : A →ₗ[ℂ] A') (ψ : D →ₗ[ℂ] D') z)
  map_zero' := by rw [map_zero, map_zero]
  add_le' x y := by
    rw [map_add]
    exact map_add_le_add q _ _
  neg' x := by rw [map_neg, map_neg_eq_map]
  mul_le' x y := by
    rw [map_starAlgHom_mul]
    exact map_mul_le_mul q _ _
  eq_zero_of_map_eq_zero' x hx :=
    map_starAlgHom_injective hφ hψ ((q.eq_zero_of_map_eq_zero' _ hx).trans (map_zero _).symm)

lemma pullbackNorm_apply (q : RingNorm (A' ⊗[ℂ] D')) {φ : A →⋆ₙₐ[ℂ] A'} {ψ : D →⋆ₙₐ[ℂ] D'}
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (z : A ⊗[ℂ] D) :
    pullbackNorm q hφ hψ z = q (TensorProduct.map (φ : A →ₗ[ℂ] A') (ψ : D →ₗ[ℂ] D') z) :=
  rfl

/-- [The restriction of a C*-norm](hyp:hq) [is a C*-norm](goal). -/
lemma IsCStarTensorNorm.pullbackNorm {q : RingNorm (A' ⊗[ℂ] D')} (hq : IsCStarTensorNorm q)
    {φ : A →⋆ₙₐ[ℂ] A'} {ψ : D →⋆ₙₐ[ℂ] D'} (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) : IsCStarTensorNorm (pullbackNorm q hφ hψ) := by
  refine ⟨fun c x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [pullbackNorm_apply, pullbackNorm_apply, map_smul, hq.1]
  · rw [pullbackNorm_apply, pullbackNorm_apply, map_starAlgHom_star, hq.2.1]
  · rw [pullbackNorm_apply, pullbackNorm_apply, map_starAlgHom_mul, map_starAlgHom_star, hq.2.2]

/-- **The least norm is injective**: for [least C*-norms](hyp:hp,hq) and [injective
*-homomorphisms φ and ψ](hyp:hφ,hψ), [φ ⊗ ψ is isometric](goal). -/
theorem IsLeastCStarTensorNorm.map_eq {p : RingNorm (A ⊗[ℂ] D)} {q : RingNorm (A' ⊗[ℂ] D')}
    (hp : IsLeastCStarTensorNorm p) (hq : IsLeastCStarTensorNorm q) {φ : A →⋆ₙₐ[ℂ] A'}
    {ψ : D →⋆ₙₐ[ℂ] D'} (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (z : A ⊗[ℂ] D) :
    q (TensorProduct.map (φ : A →ₗ[ℂ] A') (ψ : D →ₗ[ℂ] D') z) = p z :=
  le_antisymm (hp.map_le hq φ ψ z) (hp.2 _ (hq.1.pullbackNorm hφ hψ) z)

end Injective

section Quotient

variable {A : Type u} {I D Q : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra I]
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra Q]

/-- **Lifting without increase of the norm**: let [A ⊗ Q have only one C*-norm](hyp:hunique) and
[I → D → Q be exact](hyp:hq,hexact). For [the least norms](hyp:hp,hr), [each element y of A ⊗ Q with
norm less than c is the image of an element of A ⊗ D with norm less than c](goal). -/
theorem exists_lift_lt {p : RingNorm (A ⊗[ℂ] D)} {r : RingNorm (A ⊗[ℂ] Q)}
    (hp : IsLeastCStarTensorNorm p) (hr : IsLeastCStarTensorNorm r)
    (hunique : ∃! s : RingNorm (A ⊗[ℂ] Q), IsCStarTensorNorm s) (i : I →⋆ₙₐ[ℂ] D)
    (q : D →⋆ₙₐ[ℂ] Q) (hq : Function.Surjective q) (hexact : ∀ d, q d = 0 ↔ d ∈ Set.range i)
    {y : A ⊗[ℂ] Q} {c : ℝ} (hc : r y < c) :
    ∃ x : A ⊗[ℂ] D, TensorProduct.map ((NonUnitalStarAlgHom.id ℂ A : A →⋆ₙₐ[ℂ] A) : A →ₗ[ℂ] A)
      (q : D →ₗ[ℂ] Q) x = y ∧ p x < c := by
  have hT : Function.Surjective (TensorProduct.map
      ((NonUnitalStarAlgHom.id ℂ A : A →⋆ₙₐ[ℂ] A) : A →ₗ[ℂ] A) (q : D →ₗ[ℂ] Q)) :=
    LinearMap.lTensor_surjective A hq
  let s := quotientSeminorm p.toRingSeminorm _ hT
    (map_starAlgHom_mul (NonUnitalStarAlgHom.id ℂ A) q)
  have hs : IsCStarSeminorm s :=
    isCStarSeminorm_tensorQuotient hp.1.isCStarSeminorm i q hq hexact hT
  have hrs (y : A ⊗[ℂ] Q) : r y ≤ s y := by
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    obtain ⟨x, rfl, hx⟩ := exists_lt_of_quotientSeminorm_lt hT _ hc
    exact (hp.map_le hr (NonUnitalStarAlgHom.id ℂ A) q x).trans hx.le
  let s' : RingNorm (A ⊗[ℂ] Q) :=
    { s with
      eq_zero_of_map_eq_zero' := fun y hy ↦ r.eq_zero_of_map_eq_zero' y
        (le_antisymm ((hrs y).trans_eq hy) (apply_nonneg r y)) }
  have h1 : r = s' := hunique.unique hr.1 ⟨hs.1, hs.2, hs.3⟩
  rw [h1] at hc
  exact exists_lt_of_quotientSeminorm_lt hT
    (map_starAlgHom_mul (NonUnitalStarAlgHom.id ℂ A) q) (show s y < c from hc)

end Quotient

section Completion

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- [The completion of an isometric linear map](hyp:hj) [is isometric](goal). -/
lemma norm_completion_apply {j : E →L[ℂ] F} (hj : ∀ x, ‖j x‖ = ‖x‖) (x : Completion E) :
    ‖j.completion x‖ = ‖x‖ := by
  refine Completion.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
  rw [ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe, hj]

/-- **Completion of exact sequences**: let [j be isometric](hyp:hj), [q lift elements with a uniform
bound on the norm](hyp:hq) and [the kernel of q be the range of j](hyp:hex). Then [the completed
sequence is short exact](goal). -/
theorem completion_shortExact_of_bounded_lift {j : E →L[ℂ] F} {q : F →L[ℂ] G}
    (hj : ∀ x, ‖j x‖ = ‖x‖) {K : ℝ} (hq : ∀ y, ∃ x, q x = y ∧ ‖x‖ ≤ K * ‖y‖)
    (hex : ∀ x, q x = 0 ↔ x ∈ Set.range j) :
    Function.Injective j.completion ∧ Function.Surjective q.completion ∧
      ∀ x, q.completion x = 0 ↔ x ∈ Set.range j.completion := by
  have hiso : Isometry j.completion :=
    AddMonoidHomClass.isometry_of_norm _ (norm_completion_apply hj)
  let f : NormedAddGroupHom F G := q.toLinearMap.toAddMonoidHom.mkNormedAddGroupHom ‖q‖ q.le_opNorm
  have hf (x : Completion F) : f.completion x = q.completion x := rfl
  have hlift (y : G) : ∃ x, f x = y ∧ ‖x‖ ≤ max K 1 * ‖y‖ := by
    obtain ⟨x, hx, hxn⟩ := hq y
    exact ⟨x, hx, hxn.trans (by gcongr; exact le_max_left _ _)⟩
  refine ⟨hiso.injective, fun y ↦ ?_, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · have h1 := controlled_closure_range_of_complete (f := f.completion)
      (j := NormedAddCommGroup.toCompl (G := G)) NormedAddCommGroup.norm_toCompl
      (lt_max_of_lt_right one_pos) one_pos
      (fun k ↦ by
        obtain ⟨x, hx, hxn⟩ := hlift k
        refine ⟨(x : Completion F), ?_, ?_⟩
        · rw [NormedAddGroupHom.completion_coe, hx]
          rfl
        · rwa [Completion.norm_coe])
    have h2 : y ∈ (NormedAddCommGroup.toCompl (G := G)).range.topologicalClosure :=
      NormedAddCommGroup.denseRange_toCompl y
    obtain ⟨x, hx, -⟩ := h1 y h2
    exact ⟨x, (hf x).symm.trans hx⟩
  · have h1 := NormedAddGroupHom.ker_completion (f := f) (C := max K 1) fun y _ ↦ hlift y
    have h2 : x ∈ (f.completion.ker : Set (Completion F)) := hx
    rw [h1] at h2
    have h3 : IsClosed (Set.range j.completion) := hiso.isClosedEmbedding.isClosed_range
    refine closure_minimal ?_ h3 h2
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨z, rfl⟩ := (hex x).mp hx
    exact ⟨(z : Completion E), j.completion_apply_coe z⟩
  · rintro ⟨z, rfl⟩
    refine Completion.induction_on z (isClosed_eq (by fun_prop) continuous_const) fun z ↦ ?_
    rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
      (hex _).mpr ⟨z, rfl⟩]
    rfl

/-- **Completion of exact sequences**: let [j be isometric](hyp:hj), [q lift elements without
increase of the norm](hyp:hq) and [the kernel of q be the range of j](hyp:hex). Then [the completed
sequence is short exact](goal). -/
theorem completion_shortExact {j : E →L[ℂ] F} {q : F →L[ℂ] G} (hj : ∀ x, ‖j x‖ = ‖x‖)
    (hq : ∀ y c, ‖y‖ < c → ∃ x, q x = y ∧ ‖x‖ < c) (hex : ∀ x, q x = 0 ↔ x ∈ Set.range j) :
    Function.Injective j.completion ∧ Function.Surjective q.completion ∧
      ∀ x, q.completion x = 0 ↔ x ∈ Set.range j.completion := by
  refine completion_shortExact_of_bounded_lift (K := 2) hj (fun y ↦ ?_) hex
  obtain hy | hy := (norm_nonneg y).eq_or_lt
  · refine ⟨0, ?_, ?_⟩
    · rw [map_zero, norm_eq_zero.mp hy.symm]
    · rw [norm_zero, ← hy, mul_zero]
  · obtain ⟨x, hx, hxn⟩ := hq y (2 * ‖y‖) (by linarith)
    exact ⟨x, hx, hxn.le⟩

/-- **Lifts with a uniform bound**: let [j be isometric](hyp:hj), [q be surjective](hyp:hq) and [q
vanish on the range of j](hyp:hqj). If [the completed map of q is surjective](hyp:hsurj) and [its
kernel is contained in the range of the completed map of j](hyp:hker), then [the elements of G lift
to F with a uniform bound on the norm](goal). This is the open mapping theorem. -/
theorem exists_bounded_lift_of_completion {j : E →L[ℂ] F} {q : F →L[ℂ] G}
    (hj : ∀ x, ‖j x‖ = ‖x‖) (hq : Function.Surjective q) (hqj : ∀ x, q (j x) = 0)
    (hsurj : Function.Surjective q.completion)
    (hker : ∀ x, q.completion x = 0 → x ∈ Set.range j.completion) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y, ∃ x, q x = y ∧ ‖x‖ ≤ K * ‖y‖ := by
  obtain ⟨C, hC, hlift⟩ := q.completion.exists_preimage_norm_le hsurj
  refine ⟨C + 1, by positivity, fun y ↦ ?_⟩
  obtain hy | hy := (norm_nonneg y).eq_or_lt
  · refine ⟨0, ?_, ?_⟩
    · rw [map_zero, norm_eq_zero.mp hy.symm]
    · rw [norm_zero, ← hy, mul_zero]
  obtain ⟨x, rfl⟩ := hq y
  obtain ⟨z, hz, hzn⟩ := hlift (q x : Completion G)
  rw [Completion.norm_coe] at hzn
  obtain ⟨w, hw⟩ := hker ((x : Completion F) - z) (by
    rw [map_sub, hz, ContinuousLinearMap.completion_apply_coe, sub_self])
  obtain ⟨_, ⟨w', rfl⟩, hw'⟩ := Metric.mem_closure_iff.mp
    (Completion.denseRange_coe (α := E) w) _ hy
  refine ⟨x - j w', by rw [map_sub, hqj, sub_zero], ?_⟩
  have h1 : ((x - j w' : F) : Completion F) = z + j.completion (w - (w' : Completion E)) := by
    rw [map_sub, hw, ContinuousLinearMap.completion_apply_coe, Completion.coe_sub]
    abel
  rw [← Completion.norm_coe, h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_completion_apply hj, ← dist_eq_norm]
  linarith

end Completion

end Toolkit.Foundations.Operator.Nuclearity
