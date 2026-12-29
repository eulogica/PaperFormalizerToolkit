module

public import Toolkit.Foundations.Operator.DenseStarHom
public import Toolkit.Foundations.Operator.StarHomLift
public import Toolkit.Staging.CStarTensorNorms.Exactness
public import Toolkit.Staging.CStarTensorNorms.LeastNorm
public import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# The spatial tensor product as a C*-algebra of operators

Two representations of C*-algebras A and D on Hilbert spaces H and K define a representation of the
algebraic tensor product of A and D on the completed tensor product of H and K. The norm closure of
its range is a C*-algebra. For faithful representations its norm restricts to the least C*-norm, so
*-homomorphisms of the factors extend to the closures. -/

@[expose] public section

namespace Toolkit.Foundations.Operator.Nuclearity

open UniformSpace
open scoped CStarAlgebra TensorProduct InnerProductSpace

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- [The operator on the completion](goal) has the same norm. -/
lemma norm_completion_operator (T : E →L[ℂ] E) : ‖T.completion‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    refine Completion.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun x ↦ ?_
    rw [ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe]
    exact T.le_opNorm x
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have h1 := T.completion.le_opNorm (x : Completion E)
    rwa [ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe] at h1

/-- Continuous linear maps on a completion which [agree on the original space](hyp:h) are
[equal](goal). -/
lemma completion_operator_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {S T : Completion E →L[ℂ] F} (h : ∀ x : E, S x = T x) : S = T :=
  ContinuousLinearMap.ext fun x ↦ Completion.induction_on x
    (isClosed_eq S.continuous T.continuous) h

end Operators

section Representation

variable {A D : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
  {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : D →⋆ₙₐ[ℂ] (K →L[ℂ] K))

/-- **The tensor product of two representations**, [as a representation of the algebraic tensor
product on the completed tensor product of the Hilbert spaces](goal). -/
noncomputable def spatialRepresentation :
    A ⊗[ℂ] D →⋆ₙₐ[ℂ] (Completion (H ⊗[ℂ] K) →L[ℂ] Completion (H ⊗[ℂ] K)) where
  toFun z := (tensorAction π ρ z).completion
  map_smul' c z := completion_operator_ext fun x ↦ by
    rw [map_smul, ContinuousLinearMap.completion_apply_coe, smul_apply, Completion.coe_smul]
    exact congrArg _ (ContinuousLinearMap.completion_apply_coe _ _).symm
  map_zero' := completion_operator_ext fun x ↦ by
    rw [map_zero, ContinuousLinearMap.completion_apply_coe]
    rfl
  map_add' y z := completion_operator_ext fun x ↦ by
    rw [map_add, ContinuousLinearMap.completion_apply_coe, add_apply, add_apply,
      ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
      Completion.coe_add]
  map_mul' y z := completion_operator_ext fun x ↦ by
    change _ = (tensorAction π ρ y).completion ((tensorAction π ρ z).completion x)
    rw [tensorAction_mul]
    simp only [ContinuousLinearMap.completion_apply_coe]
    rfl
  map_star' z := by
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_
    refine Completion.induction_on₂ x y (isClosed_eq ?_ ?_) fun x y ↦ ?_
    · exact ((ContinuousLinearMap.continuous _).comp continuous_fst).inner continuous_snd
    · exact continuous_fst.inner ((ContinuousLinearMap.continuous _).comp continuous_snd)
    · rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
        Completion.inner_coe, Completion.inner_coe, inner_tensorAction, star_star]

lemma spatialRepresentation_apply (z : A ⊗[ℂ] D) :
    spatialRepresentation π ρ z = (tensorAction π ρ z).completion := rfl

lemma norm_spatialRepresentation (z : A ⊗[ℂ] D) :
    ‖spatialRepresentation π ρ z‖ = spatialSeminorm π ρ z :=
  norm_completion_operator _

/-- [The norm closure of the range of the tensor product of two representations](goal). -/
noncomputable def spatialSubalgebra :
    NonUnitalStarSubalgebra ℂ (Completion (H ⊗[ℂ] K) →L[ℂ] Completion (H ⊗[ℂ] K)) :=
  (NonUnitalStarAlgHom.range (spatialRepresentation π ρ)).topologicalClosure

instance isClosed_spatialSubalgebra : IsClosed (spatialSubalgebra π ρ :
    Set (Completion (H ⊗[ℂ] K) →L[ℂ] Completion (H ⊗[ℂ] K))) :=
  NonUnitalStarSubalgebra.isClosed_topologicalClosure _

/-- **The spatial tensor product** of two represented C*-algebras, [as a C*-algebra](goal). -/
noncomputable abbrev SpatialAlgebra := ↥(spatialSubalgebra π ρ)

noncomputable instance : NonUnitalCStarAlgebra (SpatialAlgebra π ρ) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _

/-- [The map of the algebraic tensor product to the spatial tensor product](goal). -/
noncomputable def SpatialAlgebra.of : A ⊗[ℂ] D →⋆ₙₐ[ℂ] SpatialAlgebra π ρ where
  toFun z := ⟨spatialRepresentation π ρ z,
    NonUnitalStarSubalgebra.le_topologicalClosure _ ⟨z, rfl⟩⟩
  map_smul' c z := Subtype.ext (map_smul (spatialRepresentation π ρ) c z)
  map_zero' := Subtype.ext (map_zero (spatialRepresentation π ρ))
  map_add' y z := Subtype.ext (map_add (spatialRepresentation π ρ) y z)
  map_mul' y z := Subtype.ext (map_mul (spatialRepresentation π ρ) y z)
  map_star' z := Subtype.ext (map_star (spatialRepresentation π ρ) z)

namespace SpatialAlgebra

lemma of_val (z : A ⊗[ℂ] D) : (of π ρ z).val = spatialRepresentation π ρ z := rfl

/-- [The algebraic tensor product is dense in the spatial tensor product](goal). -/
lemma denseRange_of : DenseRange (of π ρ) := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨z, rfl⟩, h⟩ := Metric.mem_closure_iff.mp x.2 ε hε
  exact ⟨of π ρ z, ⟨z, rfl⟩, h⟩

variable {π ρ}

/-- For [faithful representations](hyp:hπ,hρ), [the norm of the spatial tensor product restricts to
the least C*-norm](goal). -/
theorem norm_of (hπ : Function.Injective π) (hρ : Function.Injective ρ) {p : RingNorm (A ⊗[ℂ] D)}
    (hp : IsLeastCStarTensorNorm p) (z : A ⊗[ℂ] D) : ‖of π ρ z‖ = p z := by
  rw [eq_of_isLeastCStarTensorNorm hp (isLeast_spatialNorm hπ hρ)]
  exact norm_spatialRepresentation π ρ z

end SpatialAlgebra

end Representation

section Functorial

variable {A D A' D' : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
  [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra D']
  {H K H' K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
  {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} {ρ : D →⋆ₙₐ[ℂ] (K →L[ℂ] K)}
  {π' : A' →⋆ₙₐ[ℂ] (H' →L[ℂ] H')} {ρ' : D' →⋆ₙₐ[ℂ] (K' →L[ℂ] K')}

namespace SpatialAlgebra

/-- **Functoriality of the spatial tensor product**: for [faithful
representations](hyp:hπ,hρ,hπ',hρ') and [*-homomorphisms φ and ψ of the factors](hyp:φ,ψ), [φ ⊗ ψ
extends to a *-homomorphism of the spatial tensor products](goal). -/
theorem exists_map (hπ : Function.Injective π) (hρ : Function.Injective ρ)
    (hπ' : Function.Injective π') (hρ' : Function.Injective ρ') (φ : A →⋆ₙₐ[ℂ] A')
    (ψ : D →⋆ₙₐ[ℂ] D') : ∃ Φ : SpatialAlgebra π ρ →⋆ₙₐ[ℂ] SpatialAlgebra π' ρ', ∀ z,
      Φ (of π ρ z) = of π' ρ' (TensorProduct.map (φ : A →ₗ[ℂ] A') (ψ : D →ₗ[ℂ] D') z) := by
  let e : A ⊗[ℂ] D →ₗ[ℂ] SpatialAlgebra π ρ := (of π ρ : A ⊗[ℂ] D →ₗ[ℂ] SpatialAlgebra π ρ)
  let f : A ⊗[ℂ] D →ₗ[ℂ] SpatialAlgebra π' ρ' :=
    (of π' ρ' : A' ⊗[ℂ] D' →ₗ[ℂ] SpatialAlgebra π' ρ').comp
      (TensorProduct.map (φ : A →ₗ[ℂ] A') (ψ : D →ₗ[ℂ] D'))
  refine exists_starHom_of_denseRange (e := e) (f := f) (denseRange_of π ρ) (fun z ↦ ?_)
    (fun x y ↦ ⟨x * y, map_mul (of π ρ) x y, ?_⟩) fun x ↦ ⟨star x, map_star (of π ρ) x, ?_⟩
  · change ‖of π' ρ' _‖ ≤ ‖of π ρ z‖
    rw [norm_of hπ hρ isLeast_leastTensorNorm, norm_of hπ' hρ' isLeast_leastTensorNorm]
    exact isLeast_leastTensorNorm.map_le isLeast_leastTensorNorm φ ψ z
  · change of π' ρ' (TensorProduct.map _ _ (x * y)) = _
    rw [map_starAlgHom_mul, map_mul]
    rfl
  · change of π' ρ' (TensorProduct.map _ _ (star x)) = _
    rw [map_starAlgHom_star, map_star]
    rfl

/-- [The extension of φ ⊗ ψ to the spatial tensor products](goal). -/
noncomputable def map (hπ : Function.Injective π) (hρ : Function.Injective ρ)
    (hπ' : Function.Injective π') (hρ' : Function.Injective ρ') (φ : A →⋆ₙₐ[ℂ] A')
    (ψ : D →⋆ₙₐ[ℂ] D') : SpatialAlgebra π ρ →⋆ₙₐ[ℂ] SpatialAlgebra π' ρ' :=
  (exists_map hπ hρ hπ' hρ' φ ψ).choose

lemma map_of (hπ : Function.Injective π) (hρ : Function.Injective ρ)
    (hπ' : Function.Injective π') (hρ' : Function.Injective ρ') (φ : A →⋆ₙₐ[ℂ] A')
    (ψ : D →⋆ₙₐ[ℂ] D') (z : A ⊗[ℂ] D) : map hπ hρ hπ' hρ' φ ψ (of π ρ z) =
      of π' ρ' (TensorProduct.map (φ : A →ₗ[ℂ] A') (ψ : D →ₗ[ℂ] D') z) :=
  (exists_map hπ hρ hπ' hρ' φ ψ).choose_spec z

/-- *-homomorphisms on the spatial tensor product which [agree on algebraic tensors](hyp:h) are
[equal](goal). -/
lemma starHom_ext {B : Type*} [NonUnitalCStarAlgebra B] {Φ Ψ : SpatialAlgebra π ρ →⋆ₙₐ[ℂ] B}
    (h : ∀ z, Φ (of π ρ z) = Ψ (of π ρ z)) : Φ = Ψ :=
  DFunLike.coe_injective ((denseRange_of π ρ).equalizer (map_continuous Φ) (map_continuous Ψ)
    (funext h))

end SpatialAlgebra

end Functorial

section Approximation

variable {V W T : Type*} [NonUnitalCStarAlgebra V] [NonUnitalCStarAlgebra W]
  [NonUnitalCStarAlgebra T] {X : Type*}

/-- Let [the kernel of a *-homomorphism ψ be contained in the range of φ](hyp:hker), and let [X be
mapped to a dense set](hyp:he). Then [each x has distance less than ‖ψ(x)‖ + δ from the image of an
element of X](goal). -/
theorem exists_norm_sub_apply_lt {φ : V →⋆ₙₐ[ℂ] W} {ψ : W →⋆ₙₐ[ℂ] T}
    (hker : ∀ x, ψ x = 0 → x ∈ Set.range φ) {e : X → V} (he : DenseRange e) (x : W) {δ : ℝ}
    (hδ : 0 < δ) : ∃ v, ‖x - φ (e v)‖ < ‖ψ x‖ + δ := by
  obtain ⟨y, hy, hyn⟩ := exists_apply_eq_norm_eq ψ x
  obtain ⟨w, hw⟩ := hker (x - y) (by rw [map_sub, hy, sub_self])
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp (he w) δ hδ
  refine ⟨v, ?_⟩
  have h1 : x - φ (e v) = y + φ (w - e v) := by
    rw [map_sub, hw]
    abel
  rw [h1, ← hyn]
  refine (norm_add_le _ _).trans_lt (add_lt_add_right ?_ _)
  rw [dist_eq_norm] at hv
  exact (NonUnitalStarAlgHom.norm_apply_le φ _).trans_lt hv

end Approximation

end Toolkit.Foundations.Operator.Nuclearity
