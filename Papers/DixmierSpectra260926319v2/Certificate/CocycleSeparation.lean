module

public import Papers.DixmierSpectra260926319v2.Certificate.CocycleReductions
public import Papers.DixmierSpectra260926319v2.Certificate.DirectSumSymmetricGroupSpectrum
public import Papers.DixmierSpectra260926319v2.Certificate.NuclearTheorems
public import Toolkit.Staging.UnitaryCocycles.Shift
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# The separation of the two cocycle relations

Let E₀ be eventual equality on the sequences of zeros and ones, and let E∞ be the orbit equivalence
relation of the shift of the free group on two generators on its subsets, both with the fair product
measure. The equivalence of the irreducible unitary cocycles of E₀ with values in the unitary group
of ℓ²(ℕ) is strictly below that of E∞. The first relation has the same Borel degree as the
unitary equivalence of the irreducible representations of each separable nuclear C*-algebra that is
not of type I. The second lies above the spectrum of every separable C*-algebra.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace Set
open Toolkit.Foundations.Operator
open Toolkit.Foundations.Operator.Nuclearity
open Toolkit.Tricks.Analysis.Normed
open Toolkit.Foundations.Operator.UnitaryCocycles
open DiscreteFullGroupCStar

universe u v w

attribute [local instance] weakDualBorel borelSpace_weakDualBorel

/-- [The equivalence of the irreducible unitary cocycles of E₀](goal) with values in the unitary
group of ℓ²(ℕ), for the fair product measure. -/
def cocycleRelationEZero : IrreducibleCocycle beckerKechrisE0
      (Measure.infinitePi fun _ : ℕ ↦ fairCoin) (lp (fun _ : ℕ ↦ ℂ) 2) →
    IrreducibleCocycle beckerKechrisE0
      (Measure.infinitePi fun _ : ℕ ↦ fairCoin) (lp (fun _ : ℕ ↦ ℂ) 2) → Prop :=
  IrreducibleCocycle.Equivalent

/-- [The equivalence of the irreducible unitary cocycles of E∞](goal) with values in the unitary
group of ℓ²(ℕ), for the fair product measure. -/
def cocycleRelationEInfinity : IrreducibleCocycle paperEInfinity
      (Measure.infinitePi fun _ : FreeGroup (Fin 2) ↦ fairCoin) (lp (fun _ : ℕ ↦ ℂ) 2) →
    IrreducibleCocycle paperEInfinity
      (Measure.infinitePi fun _ : FreeGroup (Fin 2) ↦ fairCoin) (lp (fun _ : ℕ ↦ ℂ) 2) → Prop :=
  IrreducibleCocycle.Equivalent

/-- [The group of the pairs of a function depending on finitely many coordinates and a flip of
finitely many coordinates is amenable](goal). -/
theorem flipSemidirect_amenable :
    DiscreteGroupAmenable (cylinderSignGroup ⋊[flipSignSystem.act] flipGroup) :=
  discreteGroupAmenable_of_locallyFinite exists_finite_subgroup_flipSemidirect

/-- [The equivalence of the irreducible cocycles of E₀ reduces to the unitary dual of a countable
amenable group](goal). -/
theorem cocycleRelationEZero_borelReduces_unitaryDual :
    BorelReduces cocycleRelationEZero
      (UnitaryDualEquivalent (G := cylinderSignGroup ⋊[flipSignSystem.act] flipGroup)) := by
  have h1 : beckerKechrisE0 = OrbitPair flipGroup := by
    funext x y
    exact propext (orbitPair_flipGroup_iff x y).symm
  unfold cocycleRelationEZero
  rw [h1]
  exact unitaryCocycle_borelReduces_unitaryDual (μ := Measure.infinitePi fun _ : ℕ ↦ fairCoin)
    flipSignSystem

/-- [The unitary equivalence of the irreducible unitary representations of infinite dimension of a
countable locally finite group](hyp:hG) [reduces to the equivalence of the irreducible cocycles of
E₀](goal). -/
theorem unitaryDual_infinite_borelReduces_cocycleRelationEZero {G : Type} [Group G] [Countable G]
    (hG : ∀ Q : Finset G, ∃ F : Subgroup G, Finite F ∧ ∀ g ∈ Q, g ∈ F) :
    BorelReduces (UnitaryDualEquivalentInfinite G) cocycleRelationEZero :=
  unitaryDual_infinite_borelReduces_unitaryCocycle hG

/-- **Thomas's theorem on cocycles of E₀**: [the equivalence of the irreducible unitary cocycles of
E₀ is Borel bireducible with the equivalence of the pure states of the CAR algebra](goal). -/
theorem cocycleRelationEZero_borelBireducible_car :
    BorelReduces cocycleRelationEZero (pureStateGNSEquivalent (A := CARAlgebra)) ∧
      BorelReduces (pureStateGNSEquivalent (A := CARAlgebra)) cocycleRelationEZero := by
  constructor
  · let _ := CStarAlgebra.spectralOrder
      (MaximalGroupCStar (cylinderSignGroup ⋊[flipSignSystem.act] flipGroup))
    have := CStarAlgebra.spectralOrderedRing
      (MaximalGroupCStar (cylinderSignGroup ⋊[flipSignSystem.act] flipGroup))
    exact cocycleRelationEZero_borelReduces_unitaryDual.trans
      ((unitaryDualEquivalent_borelReduces_pureState _).trans (borelReduces_car_of_nuclear
        flipSemidirect_amenable.unitalApproximationProperty.contractive))
  · refine car_borelReduces_directSumSymThree_infinite.trans
      (unitaryDual_infinite_borelReduces_cocycleRelationEZero fun Q ↦ ?_)
    choose n hn using directSumSymThree_exists_stage
    exact ⟨directSumSymThreeStage (Q.sup n), inferInstance,
      fun g hg ↦ directSumSymThreeStage_mono (Finset.le_sup hg) (hn g)⟩

section EInfinity

attribute [local instance] arrowAction

/-- [The unitary dual of the free group of infinite rank reduces to the equivalence of the
irreducible cocycles of E∞](goal). -/
theorem unitaryDual_free_borelReduces_cocycleRelationEInfinity :
    BorelReduces (UnitaryDualEquivalent (G := FreeGroup ℕ)) cocycleRelationEInfinity := by
  have h1 : paperEInfinity = OrbitPair (FreeGroup (Fin 2)) := rfl
  have := measurableConstSMul_shift (G := FreeGroup (Fin 2)) (A := Bool)
  have := smulInvariantMeasure_shift (G := FreeGroup (Fin 2)) fairCoin
  unfold cocycleRelationEInfinity
  rw [h1]
  let e : FreeGroup (Fin 2) ≃* FreeGroup Bool := FreeGroup.freeGroupCongr finTwoEquiv
  have hb : ¬ IsOfFinOrder (FreeGroup.of (0 : Fin 2)) :=
    not_isOfFinOrder_of_isMulTorsionFree (FreeGroup.of_ne_one 0)
  exact unitaryDual_free_borelReduces_unitaryCocycle e.toMonoidHom e.surjective
    ae_shift_free_fairCoin (b := FreeGroup.of 0) (FreeGroup.map.of (f := finTwoEquiv))
    (ergodic_shift fairCoin hb)

end EInfinity

/-- [The spectrum of every separable C*-algebra D reduces to the equivalence of the irreducible
cocycles of E∞](goal). -/
theorem pureState_borelReduces_cocycleRelationEInfinity (D : Type u) [NonUnitalCStarAlgebra D]
    [SeparableSpace D] [hM : MeasurableSpace (WeakDual ℂ D)] [hB : BorelSpace (WeakDual ℂ D)] :
    BorelReduces (pureStateGNSEquivalent (A := D)) cocycleRelationEInfinity := by
  obtain rfl : hM = borel _ := hB.measurable_eq
  obtain ⟨f, hf, -, hfQ⟩ := unitaryDual_exists_reduction_to_free (ULift.{0} (FreeGroup ℕ))
  have h1 : BorelReduces (UnitaryDualEquivalent (G := ULift.{0} (FreeGroup ℕ)))
      (UnitaryDualEquivalent (G := FreeGroup ℕ)) := ⟨f, hf, hfQ⟩
  exact (((spectrumBorelEmbeds_freeCStar D).borelReduces.trans
    (pureState_borelReduces_unitaryDualEquivalent (ULift.{0} (FreeGroup ℕ)))).trans h1).trans
      unitaryDual_free_borelReduces_cocycleRelationEInfinity

/-- **The cocycle separation**: [the equivalence of the irreducible unitary cocycles of E₀ is
strictly below the equivalence of the irreducible unitary cocycles of E∞](goal). -/
theorem cocycleRelation_strictBorelReduces :
    StrictBorelReduces cocycleRelationEZero cocycleRelationEInfinity := by
  have h1 := unitaryDual_strictBorelReduces_free flipSemidirect_amenable
  exact ⟨(cocycleRelationEZero_borelReduces_unitaryDual.trans h1.1).trans
    unitaryDual_free_borelReduces_cocycleRelationEInfinity, fun h ↦
      h1.2 ((unitaryDual_free_borelReduces_cocycleRelationEInfinity.trans h).trans
        cocycleRelationEZero_borelReduces_unitaryDual)⟩

section Nuclear

variable {D : Type u} [NonUnitalCStarAlgebra D] [SeparableSpace D]
  [hM : MeasurableSpace (WeakDual ℂ D)] [hB : BorelSpace (WeakDual ℂ D)]

/-- [The equivalence of the pure states of a separable nuclear C*-algebra](hyp:hD) [reduces to the
equivalence of the irreducible cocycles of E₀](goal). -/
theorem nuclear_borelReduces_cocycleRelationEZero (hD : HasUniqueCStarTensorNorm.{u, u} D) :
    BorelReduces (pureStateGNSEquivalent (A := D)) cocycleRelationEZero := by
  obtain rfl : hM = borel _ := hB.measurable_eq
  exact (nuclear_spectrumBorelEmbeds_car hD).borelReduces.trans
    cocycleRelationEZero_borelBireducible_car.2

/-- **Cocycles of E₀ and nuclear C*-algebras**: [the equivalence of the irreducible unitary cocycles
of E₀ is Borel bireducible with the equivalence of the pure states](goal) of every [separable
nuclear C*-algebra](hyp:hD) that is [not of type I](hyp:hI). -/
theorem cocycleRelationEZero_borelBireducible_nuclear (hD : HasUniqueCStarTensorNorm.{u, u} D)
    (hI : ¬ IsTypeI D) : BorelReduces cocycleRelationEZero (pureStateGNSEquivalent (A := D)) ∧
      BorelReduces (pureStateGNSEquivalent (A := D)) cocycleRelationEZero := by
  refine ⟨cocycleRelationEZero_borelBireducible_car.1.trans ?_,
    nuclear_borelReduces_cocycleRelationEZero hD⟩
  obtain rfl : hM = borel _ := hB.measurable_eq
  exact borelReduces_car_of_not_isTypeI hI

/-- [The equivalence of the pure states of a separable nuclear C*-algebra](hyp:hD) [is strictly
below the equivalence of the irreducible unitary cocycles of E∞](goal). -/
theorem nuclear_strictBorelReduces_cocycleRelationEInfinity
    (hD : HasUniqueCStarTensorNorm.{u, u} D) :
    StrictBorelReduces (pureStateGNSEquivalent (A := D)) cocycleRelationEInfinity :=
  ⟨pureState_borelReduces_cocycleRelationEInfinity D, fun h ↦
    cocycleRelation_strictBorelReduces.2 (h.trans (nuclear_borelReduces_cocycleRelationEZero hD))⟩

end Nuclear

/-- [The equivalence of the irreducible unitary cocycles of E₀ is Borel bireducible with the unitary
equivalence of the irreducible representations of infinite dimension of G₀, the direct sum of
countably many copies of Sym(3)](goal). -/
theorem cocycleRelationEZero_borelBireducible_directSumSymThree :
    BorelReduces cocycleRelationEZero (UnitaryDualEquivalentInfinite directSumSymThree) ∧
      BorelReduces (UnitaryDualEquivalentInfinite directSumSymThree) cocycleRelationEZero :=
  ⟨cocycleRelationEZero_borelBireducible_car.1.trans car_borelReduces_directSumSymThree_infinite,
    (unitaryDual_infinite_borelReduces_car directSumSymThree_amenable).trans
      cocycleRelationEZero_borelBireducible_car.2⟩

section Rigidity

variable {Γ : Type v} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [StandardBorelSpace Γ]
variable {X : Type w} [MeasurableSpace X] [StandardBorelSpace X] [MulAction Γ X]
variable {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicSMul Γ X μ]

/-- **Rigidity with cocycles as targets**: for [an ergodic probability-preserving](hyp:hP) action of
[a countable group with property (T)](hyp:hT) without atoms, [every Borel homomorphism from the
orbit relation, on a Borel set of positive measure, to the equivalence of the irreducible unitary
cocycles of E₀ is essentially constant](goal). -/
theorem cocycleRelationEZero_collapsingMeasure (hT : DiscretePropertyT.{v, w} Γ)
    (hA : Measurable fun z : Γ × X ↦ z.1 • z.2)
    (hP : ∀ g : Γ, MeasurePreserving (fun x : X ↦ g • x) μ μ) [NullSingletonClass μ] :
    CollapsingMeasure μ (fun x y ↦ y ∈ MulAction.orbit Γ x) cocycleRelationEZero :=
  (nuclear_collapsingMeasure carAlgebra_nuclear hT hA hP).of_borelReduces
    cocycleRelationEZero_borelBireducible_car.1 pureStateGNSEquivalent_equivalence

/-- [The orbit relation of an ergodic probability-preserving](hyp:hP) action of [a countable group
with property (T)](hyp:hT) without atoms [is not Borel reducible to the equivalence of the
irreducible unitary cocycles of E₀](goal). -/
theorem not_borelReduces_cocycleRelationEZero (hT : DiscretePropertyT.{v, w} Γ)
    (hA : Measurable fun z : Γ × X ↦ z.1 • z.2)
    (hP : ∀ g : Γ, MeasurePreserving (fun x : X ↦ g • x) μ μ) [NullSingletonClass μ] :
    ¬ BorelReduces (fun x y : X ↦ y ∈ MulAction.orbit Γ x) cocycleRelationEZero :=
  (cocycleRelationEZero_collapsingMeasure hT hA hP).not_borelReduces
    (have := separableSpace_fixedHilbert none
     IrreducibleCocycle.equivalent_equivalence (H := FixedHilbert none))

end Rigidity

end Papers.DixmierSpectra260926319v2.Certificate
