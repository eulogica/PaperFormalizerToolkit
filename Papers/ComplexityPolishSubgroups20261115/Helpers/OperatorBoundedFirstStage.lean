module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CanonicalModels
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BidualAdjointTotal
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ClosedSumFromFirstDerived

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace CanonicalModels BidualImages

universe u

attribute [local instance] SeparableFrechetSpace.instAddCommGroup SeparableFrechetSpace.instModule
  SeparableFrechetSpace.instUniformSpace SeparableFrechetSpace.instTopologicalSpace
  SeparableFrechetSpace.instFrechetSpace

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weakification of the literal strong transpose of the model operator is the
bundled family’s transpose range. Both sides involve the same model topology. -/
theorem weakSubspace_strongTransposeRange_eq_modelTransposeRange
    (X : SeparableFrechetSpace.{u}) (r : DomainToModelCLM (E := E) X) :
    pMWeakSubspace (strongTransposeRange r) = ModelTransposeRange X r := by
  ext φ
  change WeakDual.toStrongDual φ ∈ strongTransposeRange r ↔
    ∃ ψ : ModelStrongDual X, ∀ x, ψ (r x) = WeakDual.toStrongDual φ x
  rw [mem_strongTransposeRange_iff]
  exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨ψ, fun x ↦ (hψ x).symm⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨ψ, fun x ↦ (hψ x).symm⟩⟩

/-- The closed-sum premise for the actual model operator follows from its full first
derived transpose range. The kernel here is the literal kernel of the bidual map. -/
theorem isClosed_model_bidual_sum_of_full_first_transpose [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] (X : SeparableFrechetSpace.{u})
    (r : DomainToModelCLM (E := E) X) (hr : Function.Injective r)
    (hFirst : WeakStarDerivative.first (ModelTransposeRange X r) = univ) :
    IsClosed (((NormedSpace.inclusionInDoubleDual ℝ E).range ⊔
      (strongBidualAdjoint r).ker : Submodule ℝ (StrongBidual E)) : Set (StrongBidual E)) := by
  rw [← weakSubspace_strongTransposeRange_eq_modelTransposeRange X r] at hFirst
  let _ : SeparatingDual ℝ X.Carrier := by
    rw [X.topology_eq_uniform]
    let _ : TopologicalSpace X.Carrier := X.instUniformSpace.toTopologicalSpace
    infer_instance
  let M := strongTransposeRange r
  have hTotal : MTotal M := (MTotal_strongTransposeRange_iff r).mpr hr
  rw [strongBidualAdjoint_ker_eq_MPerp r]
  exact isClosed_doubleDual_range_sup_annihilator_of_first_eq_univ M hTotal hFirst

end Papers.ComplexityPolishSubgroups20261115
