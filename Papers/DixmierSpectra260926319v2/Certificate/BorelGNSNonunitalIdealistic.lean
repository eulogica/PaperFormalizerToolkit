module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSNonunitalClasswise
public import Papers.DixmierSpectra260926319v2.Certificate.OrbitIdealisticWitness
import Mathlib.Algebra.Group.Action.TransferInstance

/-!
# Strong idealisticity of the nonunital pure-state presentation

Transport the action on the nonaugmentation part of the unitization
along the pure-state homeomorphism. Its orbit ideals provide the
uniform Borel section test on the original pure-state carrier.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open TopologicalSpace Toolkit.Tricks.Analysis.Normed

universe u v

variable (A : Type u) [NonUnitalCStarAlgebra A] [SeparableSpace A]
variable [MeasurableSpace (WeakDual ℂ A)] [BorelSpace (WeakDual ℂ A)]

local notation "U" => Unitization ℂ A
local notation "PureA" => {f : WeakDual ℂ A // IsPureState f}
local notation "NonAug" => unitizationNonAugmentationSubMulAction (A := A)

/-- GNS equivalence on the original nonunital pure-state space is strongly
idealistic, using the continuous action induced from the unitization. -/
theorem stronglyIdealistic_nonunitalPureStateGNSSetoid :
    StronglyIdealistic.{u, v} (pureStateGNSSetoid A) := by
  let e : PureA ≃ₜ NonAug := unitizationNonAugmentationPureStateHomeomorph.symm
  letI : PolishSpace U := polishSpace_complexUnitization
  letI : PolishSpace (unitary U) := polishSpace_normUnitary (A := U)
  letI : MeasurableSpace (unitary U) := borel _
  letI : BorelSpace (unitary U) := ⟨rfl⟩
  letI : PolishSpace PureA := polishSpace_pureStateWeakStar A
  letI : ContinuousSMul (unitary U) NonAug := continuousSMul_unitizationNonAugmentation
  letI : MulAction (unitary U) PureA := e.toEquiv.mulAction (unitary U)
  have hAction : Continuous (fun p : unitary U × PureA => p.1 • p.2) := by
    change Continuous (fun p : unitary U × PureA => e.symm (p.1 • e p.2))
    exact e.symm.continuous.comp
      (continuous_smul.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  have hEquiv (w : unitary U) (f : PureA) : e (w • f) = w • e f :=
    e.apply_symm_apply _
  apply stronglyIdealistic_of_measurable_orbit_action hAction.measurable
  intro f g
  change pureStateGNSEquivalent f g ↔ ∃ w : unitary U, w • f = g
  constructor
  · intro h
    obtain ⟨w, hw⟩ := (pureStateGNSEquivalent_iff_nonaugmentation_orbit g f).mp
      (pureStateGNSEquivalent_equivalence.symm h)
    exact ⟨w, e.injective ((hEquiv w f).trans hw)⟩
  · rintro ⟨w, hw⟩
    apply pureStateGNSEquivalent_equivalence.symm
    apply (pureStateGNSEquivalent_iff_nonaugmentation_orbit g f).mpr
    exact ⟨w, (hEquiv w f).symm.trans (congrArg e hw)⟩

end Papers.DixmierSpectra260926319v2.Certificate
