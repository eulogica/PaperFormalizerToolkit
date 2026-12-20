module
public import Papers.PedersenFellMooreRanks.Helpers.InductionEigenvectors

/-! # Inflation of irreducible finite-factor representations

Paper-owned proof helpers for the first-family Pedersen rank. No literature axiom is introduced.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks
open Set
universe u
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F)

/-- For [an abelian topological group B](hyp:B), [a finite discrete group F](hyp:F),
[a continuous action of F on B](hyp:φ), and [a unitary representation σ of F](hyp:σ),
the [inflated unitary representation of the semidirect product](goal) uses the same
Hilbert space and makes each pair act through its F coordinate. -/
noncomputable def semidirectInflateUnitary (σ : GroupUnitaryRepresentation F) :
    GroupUnitaryRepresentation (SemidirectGroup B F φ) where
  H := σ.H
  op g := σ.op g.right
  map_one := σ.map_one
  map_mul g h := σ.map_mul g.right h.right
  isUnitary g := σ.isUnitary g.right
  stronglyContinuous ξ := by
    have hc : Continuous (fun g : SemidirectGroup B F φ ↦ (g.left, g.right)) := continuous_induced_dom
    exact (σ.stronglyContinuous ξ).comp (continuous_snd.comp hc)

omit [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B]
  [SecondCountableTopology B] [DiscreteTopology F] [Finite F] in
/-- [Inflating an irreducible unitary representation of F to the semidirect product
preserves irreducibility](goal). -/
lemma semidirectInflateUnitary_irreducible (σ : GroupIrreducibleRepresentation F) :
    (semidirectInflateUnitary B F φ σ.1).IsIrreducible := by
  refine ⟨σ.2.1, ?_⟩
  intro W hclosed hW
  apply σ.2.2 W hclosed
  intro f ξ hξ
  exact hW (SemidirectProduct.inr f) ξ hξ

/-- For [an abelian topological group B](hyp:B), [a finite discrete group F](hyp:F),
[a continuous action of F on B](hyp:φ), and [an irreducible unitary representation σ of F](hyp:σ),
the [inflated irreducible unitary representation of the semidirect product](goal)
lets each pair act on the original Hilbert space through its F coordinate. -/
noncomputable def semidirectInflateIrreducible (σ : GroupIrreducibleRepresentation F) :
    GroupIrreducibleRepresentation (SemidirectGroup B F φ) :=
  ⟨semidirectInflateUnitary B F φ σ.1, semidirectInflateUnitary_irreducible B F φ σ⟩

omit [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B]
  [SecondCountableTopology B] [DiscreteTopology F] [Finite F] in
/-- [The inflation of an irreducible unitary representation of F lies over the trivial
character of B, so it has a nonzero vector fixed by every element of B](goal). -/
lemma semidirectInflateIrreducible_liesOver (σ : GroupIrreducibleRepresentation F) :
    liesOver B F φ (semidirectInflateIrreducible B F φ σ) (1 : PontryaginDual B) := by
  let : Nontrivial σ.1.H := σ.2.1
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : σ.1.H)
  refine ⟨ξ, hξ, ?_⟩
  intro b
  change σ.1.op 1 ξ = ((1 : PontryaginDual B) b : ℂ) • ξ
  rw [σ.1.map_one]
  simp

end Papers.PedersenFellMooreRanks
