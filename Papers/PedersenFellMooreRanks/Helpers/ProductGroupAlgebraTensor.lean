module
public import Papers.PedersenFellMooreRanks.Helpers.ProductGroupAlgebra

/-!
# Tensor products of representations and the group C*-algebra of a product

The tensor product of unitary representations π of G and σ of L is a unitary representation of
G × L on the completed tensor product of the Hilbert spaces. An element a of the group C*-algebra
of G acts in its restriction to G as π(a) ⊗ 1, and similarly for L. So the isomorphism of the group
C*-algebra of G × L with the maximal tensor product takes the integrated form of the tensor
representation to the tensor product of the integrated forms.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open Topology Set
open scoped TensorProduct InnerProductSpace CStarAlgebra

section Operators

variable {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]

/-- For [a vector η in F](hyp:η), the [bounded operator](goal) ξ ↦ ξ ⊗ η from E to the completed
tensor product. -/
noncomputable def tensorRightVector (η : F) : E →L[ℂ] UniformSpace.Completion (E ⊗[ℂ] F) :=
  (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := E ⊗[ℂ] F)).comp
    (LinearMap.mkContinuous ((TensorProduct.mk ℂ E F).flip η) ‖η‖ fun ξ ↦ by
      change ‖ξ ⊗ₜ[ℂ] η‖ ≤ _
      rw [TensorProduct.norm_tmul, mul_comm])

/-- For [a vector ξ in E](hyp:ξ), the [bounded operator](goal) η ↦ ξ ⊗ η from F to the completed
tensor product. -/
noncomputable def tensorLeftVector (ξ : E) : F →L[ℂ] UniformSpace.Completion (E ⊗[ℂ] F) :=
  (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := E ⊗[ℂ] F)).comp
    (LinearMap.mkContinuous (TensorProduct.mk ℂ E F ξ) ‖ξ‖ fun η ↦ by
      change ‖ξ ⊗ₜ[ℂ] η‖ ≤ _
      rw [TensorProduct.norm_tmul])

/-- [Two bounded operators on the completed tensor product that agree on all pure tensors are
equal](goal). -/
lemma ext_pureTensor {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    {S T : UniformSpace.Completion (E ⊗[ℂ] F) →L[ℂ] K}
    (h : ∀ ξ η, S ((ξ ⊗ₜ[ℂ] η : E ⊗[ℂ] F) : UniformSpace.Completion (E ⊗[ℂ] F)) =
      T ((ξ ⊗ₜ[ℂ] η : E ⊗[ℂ] F) : UniformSpace.Completion (E ⊗[ℂ] F))) : S = T := by
  ext x
  refine UniformSpace.Completion.induction_on x (isClosed_eq S.continuous T.continuous) fun z ↦ ?_
  induction z using TensorProduct.induction_on with
  | zero => rw [UniformSpace.Completion.coe_zero, map_zero, map_zero]
  | tmul ξ η => exact h ξ η
  | add z w hz hw => rw [UniformSpace.Completion.coe_add, map_add, map_add, hz, hw]

end Operators

section Tensor

variable (G L : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L]

/-- [The tensor representation acts on pure tensors by (g, l)(ξ ⊗ η) = π(g)ξ ⊗ σ(l)η](goal). -/
lemma tensorGroupRepresentation_op_pureTensor (π : GroupUnitaryRepresentation G)
    (σ : GroupUnitaryRepresentation L) (g : G × L) (ξ : π.H) (η : σ.H) :
    (tensorGroupRepresentation G L π σ).op g (pureTensor G L π σ ξ η) =
      pureTensor G L π σ (π.op g.1 ξ) (σ.op g.2 η) :=
  (Classical.choose_spec (tensorGroupAction_exists G L π σ)).2.2 g ξ η

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace L] [BorelSpace L]

omit [MeasurableSpace L] [BorelSpace L] in
/-- [In the tensor representation of π and σ an element a of the group C*-algebra of G acts on pure
tensors by ξ ⊗ η ↦ π(a)ξ ⊗ η](goal). -/
lemma leftForm_pureTensor (π : GroupUnitaryRepresentation G) (σ : GroupUnitaryRepresentation L)
    (a : FullGroupCStarAlgebra G) (ξ : π.H) (η : σ.H) :
    leftForm (tensorGroupRepresentation G L π σ) a (pureTensor G L π σ ξ η) =
      pureTensor G L π σ (integratedForm G π a ξ) η := by
  refine ((integratedForm_intertwines_iff G π
    (productLeftRepresentation G L (tensorGroupRepresentation G L π σ))
      (tensorRightVector (E := π.H) η)).mp (fun g ξ ↦ ?_) a ξ).symm
  have h1 : σ.op 1 η = η := by rw [σ.map_one, one_apply_eq_self]
  exact ((tensorGroupRepresentation_op_pureTensor G L π σ (g, 1) ξ η).trans
    (congrArg (pureTensor G L π σ (π.op g ξ)) h1)).symm

omit [MeasurableSpace G] [BorelSpace G] in
/-- [In the tensor representation of π and σ an element b of the group C*-algebra of L acts on pure
tensors by ξ ⊗ η ↦ ξ ⊗ σ(b)η](goal). -/
lemma rightForm_pureTensor (π : GroupUnitaryRepresentation G) (σ : GroupUnitaryRepresentation L)
    (b : FullGroupCStarAlgebra L) (ξ : π.H) (η : σ.H) :
    rightForm (tensorGroupRepresentation G L π σ) b (pureTensor G L π σ ξ η) =
      pureTensor G L π σ ξ (integratedForm L σ b η) := by
  refine ((integratedForm_intertwines_iff L σ
    (productRightRepresentation G L (tensorGroupRepresentation G L π σ))
      (tensorLeftVector (F := σ.H) ξ)).mp (fun l η ↦ ?_) b η).symm
  have h1 : π.op 1 ξ = ξ := by rw [π.map_one, one_apply_eq_self]
  exact ((tensorGroupRepresentation_op_pureTensor G L π σ (1, l) ξ η).trans
    (congrArg (fun ζ ↦ pureTensor G L π σ ζ (σ.op l η)) h1)).symm

/-- [In the tensor representation of π and σ the product of a and b acts as the tensor product of
the operators π(a) and σ(b)](goal). -/
theorem leftForm_mul_rightForm (π : GroupUnitaryRepresentation G)
    (σ : GroupUnitaryRepresentation L) (a : FullGroupCStarAlgebra G)
    (b : FullGroupCStarAlgebra L) :
    leftForm (tensorGroupRepresentation G L π σ) a *
        rightForm (tensorGroupRepresentation G L π σ) b =
      (TensorProduct.mapL (integratedForm G π a) (integratedForm L σ b)).completion := by
  refine ext_pureTensor fun ξ η ↦ ?_
  refine Eq.trans ?_ (ContinuousLinearMap.completion_apply_coe
    (TensorProduct.mapL (integratedForm G π a) (integratedForm L σ b)) (ξ ⊗ₜ[ℂ] η)).symm
  exact (congrArg (leftForm (tensorGroupRepresentation G L π σ) a)
    (rightForm_pureTensor G L π σ b ξ η)).trans (leftForm_pureTensor G L π σ a ξ _)

end Tensor

/-- [Choi's theorem: the full group C*-algebra of a product of two locally compact groups is the
maximal tensor product of their full group C*-algebras, and the isomorphism takes the integrated
form of a tensor product of representations to the tensor product of the integrated forms](goal)
(Choi 2023, Remark A.3). -/
theorem choi_productGroupAlgebra_exists :
    ∀ (G L : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [LocallyCompactSpace G] [T2Space G] [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
      [LocallyCompactSpace L] [T2Space L],
      ∃ e : GroupAlgebra (G × L) ≃⋆ₐ[ℂ]
          MaximalCStarTensorProduct (A := GroupAlgebra G) (B := GroupAlgebra L),
        ∀ (π : GroupUnitaryRepresentation G) (σ : GroupUnitaryRepresentation L)
          (a : GroupAlgebra G) (b : GroupAlgebra L),
          (show TensorHilbert G L π σ →L[ℂ] TensorHilbert G L π σ from
            (groupIntegratedRepresentation (G × L) (tensorGroupRepresentation G L π σ)).ρ
              (e.symm (maximalCStarTensorProductElementary a b))) =
            (TensorProduct.mapL
              (show π.H →L[ℂ] π.H from (groupIntegratedRepresentation G π).ρ a)
              (show σ.H →L[ℂ] σ.H from (groupIntegratedRepresentation L σ).ρ b)).completion := by
  intro G L _ _ _ _ _ _ _ _ _ _
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let : MeasurableSpace (G × L) := borel (G × L)
  let : BorelSpace (G × L) := ⟨rfl⟩
  obtain ⟨e, he⟩ := exists_productGroupAlgebra_equiv G L
  exact ⟨e, fun π σ a b ↦ (he (tensorGroupRepresentation G L π σ) a b).trans
    (leftForm_mul_rightForm G L π σ a b)⟩

end Papers.PedersenFellMooreRanks
