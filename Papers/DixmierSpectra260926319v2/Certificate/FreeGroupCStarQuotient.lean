module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Span
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredCountableDensityBridge

/-!
# Surjections from the free-group universal property

A dense sequence of unitaries suffices. A star homomorphism whose image
contains that sequence has closed image, hence contains every unitary.
The Mathlib unitary-span theorem then gives surjectivity.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace
open scoped CStarAlgebra

variable {F D : Type*} [CStarAlgebra F] [CStarAlgebra D]

/-- A star homomorphism containing a dense family of target unitaries in its
image is surjective. -/
theorem surjective_of_contains_denseUnitaryRange
    (q : F →⋆ₐ[ℂ] D) {v : ℕ → unitary D} (hv : DenseRange v)
    (h : ∀ n, (v n : D) ∈ range q) : Function.Surjective q := by
  have hClosed : IsClosed (range q) :=
    CollapseS2IrredCountableDensityBridge.murphy_3_1_6_starHom_range_closed q
  let pre := (fun x : unitary D => (x : D)) ⁻¹' range q
  have hPre : IsClosed pre := hClosed.preimage continuous_subtype_val
  have hSub : range v ⊆ pre := by
    rintro _ ⟨n, rfl⟩
    exact h n
  have hUnit : (unitary D : Set D) ⊆ (q.range.toSubmodule : Set D) := by
    intro x hx
    exact closure_minimal hSub hPre (hv ⟨x, hx⟩)
  have hSpan : Submodule.span ℂ (unitary D : Set D) ≤ q.range.toSubmodule :=
    Submodule.span_le.mpr hUnit
  intro x
  have hx : x ∈ Submodule.span ℂ (unitary D : Set D) := by
    rw [CStarAlgebra.span_unitary D]
    exact Submodule.mem_top
  change x ∈ range q
  exact hSpan hx

/-- For the free group on countably many generators, existence in the
group-C*-algebra universal property implies a quotient map onto any separable
unital target. The hypotheses specify the canonical representation and the
one universal lift needed for that target. -/
theorem exists_surjectiveStarAlgHom_of_freeGroupLift [SeparableSpace D]
    (u : FreeGroup ℕ →* unitary F)
    (hLift : ∀ ρ : FreeGroup ℕ →* unitary D,
      ∃ q : F →⋆ₐ[ℂ] D, ∀ g : FreeGroup ℕ, q (u g : F) = (ρ g : D)) :
    ∃ q : F →⋆ₐ[ℂ] D, Function.Surjective q := by
  letI : SecondCountableTopology D := UniformSpace.secondCountable_of_separable D
  obtain ⟨v, hv⟩ := exists_dense_seq (unitary D)
  obtain ⟨q, hq⟩ := hLift (FreeGroup.lift v)
  refine ⟨q, surjective_of_contains_denseUnitaryRange q hv (fun n => ?_)⟩
  refine ⟨(u (FreeGroup.of n) : F), ?_⟩
  simpa only [FreeGroup.lift_apply_of] using hq (FreeGroup.of n)

end Papers.DixmierSpectra260926319v2.Certificate

end
