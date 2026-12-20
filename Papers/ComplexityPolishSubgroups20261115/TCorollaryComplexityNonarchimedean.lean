module

public import Papers.ComplexityPolishSubgroups20261115.TThmCountableStructures
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ClosedEmbeddingPolishSubgroup

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology FractionalOrdinal CosetComplexity

/-- Reindex the countable power by the positive natural numbers. -/
private def positivePowerEquiv (A : Type*) [Group A] : (ℕ → A) ≃* (ℕ+ → A) where
  toEquiv :=
    { toFun := fun x n ↦ x (Equiv.pnatEquivNat n)
      invFun := fun x n ↦ x (Equiv.pnatEquivNat.symm n)
      left_inv := fun x ↦ funext fun n ↦ congrArg x (Equiv.pnatEquivNat.apply_symm_apply n)
      right_inv := fun x ↦ funext fun n ↦ congrArg x (Equiv.pnatEquivNat.symm_apply_apply n) }
  map_mul' := fun _ _ ↦ rfl

private theorem positivePowerEquiv_isClosedEmbedding (A : Type*) [Group A] [TopologicalSpace A] :
    IsClosedEmbedding (positivePowerEquiv A) := by
  let e : (ℕ → A) ≃ₜ (ℕ+ → A) :=
    { toEquiv := (positivePowerEquiv A).toEquiv
      continuous_toFun := continuous_pi fun n ↦ continuous_apply (Equiv.pnatEquivNat n)
      continuous_invFun := continuous_pi fun n ↦ continuous_apply (Equiv.pnatEquivNat.symm n) }
  exact e.isClosedEmbedding

/-- Exactly the whole and half indices occur for nonopen intrinsically
non-Archimedean Polish subgroups, witnessed in the integer power. -/
-- @node: thm:corollary-complexity-nonarchimedean
theorem corollary_complexity_nonarchimedean
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    (H : PolishSubgroup G) :
    (¬ IsOpen (H.subgroup : Set G) →
      @NonarchimedeanGroup H.subgroup _ H.topology →
        ∃ a : CountableOrdinal, cosetBorelIndex H = whole a ∨ cosetBorelIndex H = half a) ∧
    (∀ ξ : FractionalOrdinal, (∃ a : CountableOrdinal, ξ = whole a ∨ ξ = half a) →
      ∃ N : PolishSubgroup (ℕ+ → Multiplicative ℤ),
        ¬ IsOpen (N.subgroup : Set (ℕ+ → Multiplicative ℤ)) ∧
          @NonarchimedeanGroup N.subgroup _ N.topology ∧ cosetBorelIndex N = ξ) := by
  constructor
  · intro _ hNA
    exact countableStructures_only_whole_and_half H
      (countableStructuresClassifiability_of_nonarchimedean_subgroup H hNA)
  · intro ξ hξ
    obtain ⟨N, hOpen, hNA, hIndex, _⟩ :=
      CountableStructures.Realization.exists_classified_intPower_at_halfScale ξ hξ
    let f := (positivePowerEquiv (Multiplicative ℤ)).toMonoidHom
    have hf : IsClosedEmbedding f := positivePowerEquiv_isClosedEmbedding (Multiplicative ℤ)
    exact ⟨N.closedEmbeddingImage f hf, N.closedEmbeddingImage_not_open f hf hOpen,
      N.closedEmbeddingImage_nonarch f hf hNA, (N.closedEmbeddingImage_cosetBorelIndex f hf).trans hIndex⟩

end Papers.ComplexityPolishSubgroups20261115
