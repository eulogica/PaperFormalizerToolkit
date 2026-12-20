module
public import Papers.PedersenFellMooreRanks.Helpers.SemidirectWeightSpaces

/-! # Actual factorization over the trivial normal-factor character

The full fixed-vector space is closed, nonzero and group invariant. Irreducibility
makes it the whole carrier; restriction to the finite quotient remains irreducible.
No finite-dimensional or Moore input is assumed in this factorization.
-/
@[expose] public section
namespace Papers.PedersenFellMooreRanks
open Set
universe u
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F)

/-- For [an irreducible unitary representation of the semidirect product](hyp:π) that
[lies over the trivial character of the abelian factor](hyp:hx), [the abelian factor fixes
every vector, and restriction to the finite factor remains irreducible](goal). -/
lemma trivialCharacter_factor_representation
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    (hx : liesOver B F φ π (1 : PontryaginDual B)) :
    (∀ (b : B) (ξ : π.1.H), π.1.op (SemidirectProduct.inl b) ξ = ξ) ∧
      (restrictUnitary π.1 SemidirectProduct.inr continuous_of_discreteTopology).IsIrreducible := by
  let W := semidirectCharacterWeightSpace B F φ π.1 (1 : PontryaginDual B)
  have hWne : W ≠ ⊥ := semidirectCharacterWeightSpace_ne_bot B F φ π (1 : PontryaginDual B) hx
  have hWmem (ξ : π.1.H) : ξ ∈ W ↔ ∀ b : B, π.1.op (SemidirectProduct.inl b) ξ = ξ := by
    change (∀ b : B, π.1.op (SemidirectProduct.inl b) ξ = ((1 : PontryaginDual B) b : ℂ) • ξ) ↔ _
    simp
  have hWset : (W : Set π.1.H) = ⋂ b : B, {ξ | π.1.op (SemidirectProduct.inl b) ξ = ξ} := by
    ext ξ
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    change (ξ ∈ W) ↔ ∀ b : B, π.1.op (SemidirectProduct.inl b) ξ = ξ
    exact hWmem ξ
  have hWclosed : IsClosed (W : Set π.1.H) := by
    rw [hWset]
    exact isClosed_iInter (fun b ↦ isClosed_eq (π.1.op (SemidirectProduct.inl b)).continuous continuous_id)
  have hH : (⊤ : Subgroup F) ≤ semidirectStabilizer B F φ (1 : PontryaginDual B) := by
    intro f _
    change dualAction B F φ f (1 : PontryaginDual B) = (1 : PontryaginDual B)
    apply PontryaginDual.ext
    intro b
    exact (Classical.choose_spec (dualAction_exists B F φ) f (1 : PontryaginDual B) b).trans (by simp)
  have hWInv : ∀ g : SemidirectGroup B F φ, ∀ ξ, ξ ∈ W → π.1.op g ξ ∈ W := by
    intro g ξ hξ
    have hF := semidirectCharacterWeightSpace_invariant B F φ π.1 (1 : PontryaginDual B) ⊤ hH
      ⟨g.right, Subgroup.mem_top _⟩ ξ hξ
    have hEq : π.1.op g ξ = π.1.op (SemidirectProduct.inr g.right) ξ := by
      calc
        _ = π.1.op (SemidirectProduct.inl g.left * SemidirectProduct.inr g.right) ξ :=
          congrArg (fun a : SemidirectGroup B F φ ↦ π.1.op a ξ)
            (SemidirectProduct.inl_left_mul_inr_right g).symm
        _ = π.1.op (SemidirectProduct.inl g.left)
            (π.1.op (SemidirectProduct.inr g.right) ξ) :=
          congrArg (fun T : π.1.H →L[ℂ] π.1.H ↦ T ξ) (π.1.map_mul _ _)
        _ = _ := (hWmem _).mp hF g.left
    exact hEq.symm ▸ hF
  have hWtop : W = ⊤ := (π.2.2 W hWclosed hWInv).resolve_left hWne
  have hB (b : B) (ξ : π.1.H) : π.1.op (SemidirectProduct.inl b) ξ = ξ := by
    apply (hWmem ξ).mp
    rw [hWtop]
    trivial
  refine ⟨hB, π.2.1, ?_⟩
  intro E hclosed hE
  apply π.2.2 E hclosed
  intro g ξ hξ
  have hF := hE g.right ξ hξ
  change π.1.op (SemidirectProduct.inr g.right) ξ ∈ E at hF
  have hEq : π.1.op g ξ = π.1.op (SemidirectProduct.inr g.right) ξ := by
    calc
      _ = π.1.op (SemidirectProduct.inl g.left * SemidirectProduct.inr g.right) ξ :=
        congrArg (fun a : SemidirectGroup B F φ ↦ π.1.op a ξ)
          (SemidirectProduct.inl_left_mul_inr_right g).symm
      _ = π.1.op (SemidirectProduct.inl g.left)
          (π.1.op (SemidirectProduct.inr g.right) ξ) :=
        congrArg (fun T : π.1.H →L[ℂ] π.1.H ↦ T ξ) (π.1.map_mul _ _)
      _ = _ := hB _ _
  exact hEq.symm ▸ hF





end Papers.PedersenFellMooreRanks

