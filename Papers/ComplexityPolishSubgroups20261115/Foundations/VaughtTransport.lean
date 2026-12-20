module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtTransforms

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.VaughtTransforms

open Set

variable {H K X Y : Type*} [TopologicalSpace H] [TopologicalSpace K]
  [SMul H X] [SMul K Y]

/-- Pulling back along an equivariant map commutes with the nonmeagre transform when the
acting spaces are identified by a homeomorphism. -/
theorem delta_preimage_homeomorph (e : H ≃ₜ K) (f : X → Y)
    (hEq : ∀ h x, f (h • x) = e h • f x) (U : Set K) (A : Set Y) :
    delta (e ⁻¹' U) (f ⁻¹' A) = f ⁻¹' delta U A := by
  ext x
  have hSection : {h : H | e h ∈ U ∧ f (h • x) ∈ A} =
      e ⁻¹' {k : K | k ∈ U ∧ k • f x ∈ A} := by
    ext h
    simp only [mem_ofPred_eq, mem_preimage, hEq]
  change (¬IsMeagre {h : H | e h ∈ U ∧ f (h • x) ∈ A}) ↔
    ¬IsMeagre {k : K | k ∈ U ∧ k • f x ∈ A}
  rw [hSection]
  exact not_congr (isMeagre_preimage_homeomorph_iff e _)

end Papers.ComplexityPolishSubgroups20261115.VaughtTransforms
