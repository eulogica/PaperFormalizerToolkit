module

public import Papers.PedersenFellMooreRanks.Helpers.UpperMultiplicity

/-!
# Bounds for upper multiplicity

Upper multiplicity at least n means that orthonormal families of size n approximating the pure state
exist arbitrarily close to its representation. Upper multiplicity more than m gives such families of
size m + 1 for every weak-star neighbourhood.
-/

@[expose] public section

universe u v

namespace Papers.PedersenFellMooreRanks

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- [If every weak-star neighbourhood N of a pure state φ and every open neighbourhood U of its
representation in the dual admit an irreducible representation in U with n orthonormal vectors whose
states lie in N](hyp:h), then [the upper multiplicity of φ is at least n](goal). -/
theorem le_upperMultiplicityOfPureState {φ : PureStateRepresentative.{u, v} A} {n : ℕ}
    (h : ∀ (N : PureStateNeighborhood A) (U : Set (AlgebraDual.{u, v} A)), IsOpen U →
      φ.dualPoint ∈ U → ∃ ρ : IrreducibleHilbertRepresentation.{u, v} A,
        (Quotient.mk (irreducibleRepresentationSetoid A) ρ) ∈ U ∧
          PureStateOrthogonalApproximation φ N ρ n) :
    (n : ℕ∞) ≤ upperMultiplicityOfPureState φ := by
  classical
  refine le_iInf fun N ↦ le_iInf fun U ↦ ?_
  obtain ⟨ρ, hρ, happ⟩ := h N U.1 U.2.1 U.2.2
  refine le_iSup_of_le (Quotient.mk (irreducibleRepresentationSetoid A) ρ) ?_
  rw [if_pos hρ]
  change (n : ℕ∞) ≤ pureStateApproximationDimension φ N ρ
  refine le_iSup_of_le n ?_
  rw [if_pos happ]

/-- [An orthogonal approximation of size n](hyp:h) [gives one of every smaller size](hyp:hmn)
[in the same representation](goal). -/
lemma PureStateOrthogonalApproximation.mono {φ : PureStateRepresentative.{u, v} A}
    {N : PureStateNeighborhood A} {ρ : IrreducibleHilbertRepresentation.{u, v} A} {m n : ℕ}
    (hmn : m ≤ n) (h : PureStateOrthogonalApproximation φ N ρ n) :
    PureStateOrthogonalApproximation φ N ρ m := by
  obtain ⟨x, h1, h2, h3⟩ := h
  exact ⟨fun i ↦ x (Fin.castLE hmn i), fun i ↦ h1 _,
    fun i j hij ↦ h2 _ _ fun h ↦ hij (Fin.castLE_injective hmn h), fun i ↦ h3 _⟩

/-- [If the upper multiplicity of a pure state φ exceeds m](hyp:h), then [for every weak-star
neighbourhood N there is an irreducible representation with m + 1 orthonormal vectors whose states
lie in the N-neighbourhood of φ](goal). -/
theorem exists_approximation_of_lt_upperMultiplicity {φ : PureStateRepresentative.{u, v} A} {m : ℕ}
    (h : (m : ℕ∞) < upperMultiplicityOfPureState φ) (N : PureStateNeighborhood A) :
    ∃ ρ : IrreducibleHilbertRepresentation.{u, v} A,
      PureStateOrthogonalApproximation φ N ρ (m + 1) := by
  classical
  by_contra hcon
  push Not at hcon
  refine absurd h (not_lt.mpr ((iInf_le _ N).trans ((iInf_le _ ⟨Set.univ, isOpen_univ,
    Set.mem_univ _⟩).trans (iSup_le fun ρ ↦ ?_))))
  rw [if_pos (Set.mem_univ _)]
  induction ρ using Quotient.inductionOn with
  | h ρ =>
    change pureStateApproximationDimension φ N ρ ≤ m
    refine iSup_le fun n ↦ ?_
    by_cases hn : PureStateOrthogonalApproximation φ N ρ n
    · rw [if_pos hn]
      have h1 : n ≤ m := by
        by_contra hlt
        exact hcon ρ (hn.mono (by omega))
      exact_mod_cast h1
    · rw [if_neg hn]
      exact zero_le

end Papers.PedersenFellMooreRanks
