module

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.Polish

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace

/-- A Gδ subset of a Polish space is Polish in its inherited subtype topology.
Embed the subtype diagonally as a closed set in the product of the ambient space
and the open subspaces in a countable intersection representation. -/
theorem polishSpace_of_isGDelta {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {A : Set X} (hA : IsGδ A) : PolishSpace A := by
  obtain ⟨U, hU, rfl⟩ := hA.eq_iInter_nat
  have : ∀ n, IsCompletelyMetrizableSpace (U n) :=
    fun n ↦ (hU n).polishSpace.toIsCompletelyMetrizableSpace
  let f : (⋂ n, U n : Set X) → X × (∀ n, U n) :=
    fun x ↦ (x.val, fun n ↦ ⟨x.val, mem_iInter.mp x.property n⟩)
  have hf : Continuous f := continuous_subtype_val.prodMk <| continuous_pi fun n ↦
    continuous_subtype_val.subtype_mk (fun x ↦ mem_iInter.mp x.property n)
  have hproj : IsEmbedding (Prod.fst ∘ f) := IsEmbedding.subtypeVal
  have hEmbedding := IsEmbedding.of_comp hf continuous_fst hproj
  have hRange : range f = ⋂ n, {y : X × (∀ i, U i) | (y.2 n : X) = y.1} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_iInter.mpr fun _ ↦ rfl
    · intro hy
      have hEq (n : ℕ) : (y.2 n : X) = y.1 := mem_iInter.mp hy n
      have hy' : y.1 ∈ ⋂ n, U n := mem_iInter.mpr fun n ↦ hEq n ▸ (y.2 n).property
      refine ⟨⟨y.1, hy'⟩, Prod.ext rfl ?_⟩
      funext n
      exact Subtype.ext (hEq n).symm
  have hClosed : IsClosed (range f) := by
    rw [hRange]
    exact isClosed_iInter fun n ↦
      isClosed_eq (continuous_subtype_val.comp ((continuous_apply n).comp continuous_snd))
        continuous_fst
  exact (⟨hEmbedding, hClosed⟩ : IsClosedEmbedding f).polishSpace

end Papers.ComplexityPolishSubgroups20261115
