module

public import Papers.DixmierSpectra260926319v2.Certificate.FockCoefficientSOT

/-!
# Transport of the pointwise strong-operator topology

A fixed linear isometric equivalence transports every evaluation of an
operator family. This applies to the fixed output identifications in Fock
induction.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.FockCoefficientSOT

open CollapseS2FixedDimensionRepresentationSpace

variable {X D H K : Type*} [TopologicalSpace X] [CStarAlgebra D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Conjugate a representation by a fixed Hilbert-space isometric equivalence. -/
def transportRepresentation (e : H ≃ₗᵢ[ℂ] K) (π : RepOn D H) : RepOn D K :=
  e.conjStarAlgEquiv.toStarAlgHom.comp π

theorem continuous_transportRepresentation_of_eval (e : H ≃ₗᵢ[ℂ] K)
    (P : X → RepOn D H) (hP : ∀ a v, Continuous (fun x => P x a v)) :
    @Continuous X (RepOn D K) inferInstance (pointwiseSOTTopology D K)
      (fun x => transportRepresentation e (P x)) := by
  letI : TopologicalSpace (RepOn D K) := pointwiseSOTTopology D K
  apply continuous_induced_rng.2
  change Continuous (fun x : X => fun (a : D) (v : K) =>
    e.conjStarAlgEquiv (P x a) v)
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  exact continuous_pi fun a => continuous_pi fun v =>
    e.continuous.comp (hP a (e.symm v))

/-- Continuity on fixed generators passes to the transported representations. -/
theorem continuous_transportRepresentation_of_starGenerators (e : H ≃ₗᵢ[ℂ] K)
    (P : X → RepOn D H) {S : Set D} (hS : Dense (StarAlgebra.adjoin ℂ S : Set D))
    (h : ∀ a ∈ S, ∀ v : H, Continuous (fun x => P x a v))
    (hstar : ∀ a ∈ S, ∀ v : H, Continuous (fun x => P x (star a) v)) :
    @Continuous X (RepOn D K) inferInstance (pointwiseSOTTopology D K)
      (fun x => transportRepresentation e (P x)) :=
  continuous_transportRepresentation_of_eval e P
    (continuous_representation_eval_of_starGenerators P hS h hstar)

#print axioms continuous_transportRepresentation_of_starGenerators

end Papers.DixmierSpectra260926319v2.Certificate.FockCoefficientSOT

