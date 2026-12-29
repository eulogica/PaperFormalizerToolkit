module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSClasswise
public import Papers.DixmierSpectra260926319v2.Certificate.OrbitIdealisticWitness

/-!
# Strong idealisticity of the unital pure-state presentation

The norm-unitary group acts continuously on the weak-star pure-state
space. Glimm–Kadison identifies its orbits with GNS equivalence. The
existing category-quantifier construction supplies the orbit ideals.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open TopologicalSpace Toolkit.Tricks.Analysis.Normed

universe u v

variable (A : Type u) [CStarAlgebra A] [SeparableSpace A]
variable [MeasurableSpace (WeakDual ℂ A)] [BorelSpace (WeakDual ℂ A)]

local notation "Pure" => {f : WeakDual ℂ A // IsPureState f}

/-- The Borel pure-state equivalence relation is strongly idealistic,
uniformly over standard Borel parameter spaces. -/
theorem stronglyIdealistic_pureStateGNSSetoid : StronglyIdealistic.{u, v} (pureStateGNSSetoid A) := by
  letI : MeasurableSpace (unitary A) := borel _
  letI : BorelSpace (unitary A) := ⟨rfl⟩
  letI : PolishSpace (unitary A) := polishSpace_normUnitary (A := A)
  letI : PolishSpace Pure := polishSpace_pureStateWeakStar A
  letI : MulAction (unitary A) Pure := unitaryPureStateAction
  letI : ContinuousSMul (unitary A) Pure := continuousSMul_unitaryPureStateAction
  have hAction : Measurable (fun p : unitary A × Pure => p.1 • p.2) :=
    continuous_smul.measurable
  apply stronglyIdealistic_of_measurable_orbit_action hAction
  intro f g
  change pureStateGNSEquivalent f g ↔ ∃ w : unitary A, w • f = g
  constructor
  · intro h
    exact (pureStateGNSEquivalent_iff_unitary_orbit g f).mp
      (pureStateGNSEquivalent_equivalence.symm h)
  · intro h
    exact pureStateGNSEquivalent_equivalence.symm
      ((pureStateGNSEquivalent_iff_unitary_orbit g f).mpr h)

end Papers.DixmierSpectra260926319v2.Certificate
