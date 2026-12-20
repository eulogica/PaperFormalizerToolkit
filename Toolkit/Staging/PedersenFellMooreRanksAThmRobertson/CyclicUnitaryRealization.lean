module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Algebra.Module.Basic
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.PositiveDefiniteCoefficients
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.PositiveDefiniteGeometry
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.PositiveDefiniteKernel
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.UnitaryContinuity
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.UnitaryInvariantProjection
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.UnitaryKernelAction

/-! Exact existing group-GNS proof, relocated to an acyclic lower module. -/

public section

universe u

namespace Toolkit.Tricks.Topology

/-- On [a topological group](hyp:G,hGroup,hTop,hG),
[a normalized continuous positive definite function](hyp:φ,hφ) is
[the coefficient of a unit vector in a strongly continuous unitary representation on a complex
Hilbert space, whose orbit has dense complex linear span](goal).

Construct the Hilbert space from the positive kernel φ (x⁻¹ * y), using completion of
finitely supported vectors or RKHS.OfKernel with scalar-multiplication operators as entries.
Left translation preserves the kernel and extends to a unitary action. Continuity at the
identity first follows on the cyclic orbit from continuity of φ, and then on its dense span
and completion from the common norm bound one. This theorem does not assert irreducibility.
-/
theorem exists_cyclic_unitary_of_normalized_positiveDefinite
    {G : Type u} [hGroup : Group G] [hTop : TopologicalSpace G]
    [hG : IsTopologicalGroup G] (φ : G → ℂ)
    (hφ : φ ∈ normalizedContinuousPositiveDefiniteFunctions G) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (ρ : ContRepresentation ℂ G E) (ξ : E),
      ‖ξ‖ = 1 ∧
      ((∀ (x : G) (w : E), ‖ρ x w‖ = ‖w‖) ∧
        ∀ w : E, Continuous (fun x : G ↦ ρ x w)) ∧
      (∀ x : G, φ x = inner ℂ ξ (ρ x ξ)) ∧
      (Submodule.span ℂ (Set.range (fun x : G ↦ ρ x ξ))).topologicalClosure = ⊤ := by
  obtain ⟨E, hNorm, hInner, hComplete, b, hGram, hDense⟩ :=
    exists_hilbertSpace_of_posSemidef_kernel (fun x y : G ↦ φ (x⁻¹ * y)) hφ.2.2
  have hInvariant : ∀ g x y : G,
      inner ℂ (b (g * x)) (b (g * y)) = inner ℂ (b x) (b y) := by
    intro g x y
    simp only [hGram, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  obtain ⟨ρ, hUnitary, hTranslate⟩ :=
    exists_unitary_representation_of_invariant_gram b hDense hInvariant
  have hb : Continuous b := continuous_of_gram_eq_continuous_coefficient b φ hφ.1 hGram
  have hOrbits : ∀ w : E, Continuous (fun g : G ↦ ρ g w) := by
    apply continuous_unitary_orbits_of_dense_span ρ hUnitary b hDense
    intro x
    simp only [hTranslate]
    exact hb.comp (continuous_id.mul continuous_const)
  have hNormOne : ‖b 1‖ = 1 := by
    have hSelf : inner ℂ (b 1) (b 1) = 1 := by
      rw [hGram]
      simpa only [inv_one, one_mul] using hφ.2.1
    have hSquare : ‖b 1‖ ^ 2 = 1 := by
      calc
        ‖b 1‖ ^ 2 = RCLike.re (inner ℂ (b 1) (b 1)) := norm_sq_eq_re_inner (b 1)
        _ = 1 := congrArg Complex.re hSelf
    nlinarith [norm_nonneg (b 1)]
  refine ⟨E, hNorm, hInner, hComplete, ρ, b 1, hNormOne, ⟨hUnitary, hOrbits⟩, ?_, ?_⟩
  · intro x
    simp only [hTranslate, mul_one, hGram, inv_one, one_mul]
  · simpa only [hTranslate, mul_one] using hDense

end Toolkit.Tricks.Topology
