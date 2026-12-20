module

public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedFiniteSums
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Metrizable.Basic

/-!
# Separability of the reduced regular algebra

The monomials are a countable union of continuous images of the separable
coefficient algebra. Their complex span is separable, hence so is its
norm closure.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace
open scoped CStarAlgebra

variable {Γ X : Type*} [Group Γ] [Countable Γ] [MulAction Γ X] [TopologicalSpace X]
  [CompactSpace X] [T2Space X] [SecondCountableTopology X] [ContinuousConstSMul Γ X]

/-- The concrete reduced product of a compact second-countable space
by a countable group is separable. -/
theorem reducedPointCrossedProduct_separableSpace :
    SeparableSpace (ReducedPointCrossedProduct Γ X) := by
  let M : Set (ReducedPointCrossedAmbient Γ X) :=
    ↑(reducedPointCrossedMonomialSubmonoid : Submonoid (ReducedPointCrossedAmbient Γ X))
  have hM : M = ⋃ g : Γ, Set.range (fun f : C(X, ℂ) => reducedPointCrossedMonomial f g) := by
    apply Set.ext
    intro z
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨f, g, hf⟩
      exact ⟨g, f, hf⟩
    · rintro ⟨g, f, hf⟩
      exact ⟨f, g, hf⟩
  have hContinuous (g : Γ) :
      Continuous (fun f : C(X, ℂ) => reducedPointCrossedMonomial f g) := by
    have hCoefficients : Continuous (reducedPointCrossedCoefficients Γ X :
        C(X, ℂ) → ReducedPointCrossedAmbient Γ X) :=
      AddMonoidHomClass.continuous_of_bound (reducedPointCrossedCoefficients Γ X) 1 fun f => by
        rw [one_mul]
        apply lp.norm_le_of_forall_le (norm_nonneg f)
        intro x
        exact norm_regularPointDiagonal_le (Γ := Γ) x f
    unfold reducedPointCrossedMonomial
    exact hCoefficients.mul continuous_const
  have hSep : IsSeparable M := by
    rw [hM]
    exact IsSeparable.iUnion fun g => isSeparable_range (hContinuous g)
  have hSpan : IsSeparable (Submodule.span ℂ M : Set (ReducedPointCrossedAmbient Γ X)) :=
    hSep.span
  have hSubset :
      (reducedPointCrossedSubalgebra Γ X : Set (ReducedPointCrossedAmbient Γ X)) ⊆
        closure (Submodule.span ℂ M : Set (ReducedPointCrossedAmbient Γ X)) :=
    fun z hz => reducedPointCrossed_mem_closure_span_monomials
      (⟨z, hz⟩ : ReducedPointCrossedProduct Γ X)
  exact (hSpan.closure.mono hSubset).separableSpace

end Papers.DixmierSpectra260926319v2.Certificate
