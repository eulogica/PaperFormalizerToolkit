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

section Amenable

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {G : Type} [Group G] [Countable G] [MulAction G X]
  [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]

/-- **Actions of amenable groups**: for a measure-preserving Borel action of [a countable amenable
group](hyp:hG) on a standard Borel probability space, [the equivalence of the irreducible unitary
cocycles of the orbit equivalence relation reduces to the equivalence of the pure states of the CAR
algebra](goal). -/
theorem unitaryCocycle_borelReduces_car (hG : DiscreteGroupAmenable G) :
    BorelReduces (IrreducibleCocycle.Equivalent (E := OrbitPair G) (μ := μ)
      (H := FixedHilbert none)) (pureStateGNSEquivalent (A := CARAlgebra)) := by
  obtain ⟨K, _, _, hK, h⟩ := unitaryCocycle_exists_reduction (μ := μ) (G := G)
  let _ := CStarAlgebra.spectralOrder (MaximalGroupCStar K)
  have := CStarAlgebra.spectralOrderedRing (MaximalGroupCStar K)
  exact h.trans ((unitaryDualEquivalent_borelReduces_pureState K).trans
    (borelReduces_car_of_nuclear (hK hG).unitalApproximationProperty.contractive))

end Amenable

/-- [E₀ is the orbit equivalence relation of the flips of finitely many coordinates](goal). -/
theorem beckerKechrisE0_eq_orbitPair : beckerKechrisE0 = OrbitPair flipGroup := by
  funext x y
  exact propext (orbitPair_flipGroup_iff x y).symm

/-- [The irreducible unitary cocycles of E₀ form a standard Borel space](goal). -/
theorem standardBorelSpace_cocyclesEZero : StandardBorelSpace (IrreducibleCocycle beckerKechrisE0
    (Measure.infinitePi fun _ : ℕ ↦ fairCoin) (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  rw [beckerKechrisE0_eq_orbitPair]
  exact standardBorelSpace_irreducibleCocycle

/-- [The equivalence of the irreducible unitary cocycles of E₀ reduces to the equivalence of the
pure states of the CAR algebra](goal). -/
theorem cocycleRelationEZero_borelReduces_car :
    BorelReduces cocycleRelationEZero (pureStateGNSEquivalent (A := CARAlgebra)) := by
  unfold cocycleRelationEZero
  rw [beckerKechrisE0_eq_orbitPair]
  exact unitaryCocycle_borelReduces_car (μ := Measure.infinitePi fun _ : ℕ ↦ fairCoin)
    (discreteGroupAmenable_of_locallyFinite exists_finite_subgroup_flipGroup)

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
  refine ⟨cocycleRelationEZero_borelReduces_car, ?_⟩
  refine car_borelReduces_directSumSymThree_infinite.trans
    (unitaryDual_infinite_borelReduces_cocycleRelationEZero fun Q ↦ ?_)
  choose n hn using directSumSymThree_exists_stage
  exact ⟨directSumSymThreeStage (Q.sup n), inferInstance,
    fun g hg ↦ directSumSymThreeStage_mono (Finset.le_sup hg) (hn g)⟩

section EInfinity

attribute [local instance] arrowAction

/-- [The irreducible unitary cocycles of E∞ form a standard Borel space](goal). -/
theorem standardBorelSpace_cocyclesEInfinity : StandardBorelSpace (IrreducibleCocycle paperEInfinity
    (Measure.infinitePi fun _ : FreeGroup (Fin 2) ↦ fairCoin) (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  have h1 : paperEInfinity = OrbitPair (FreeGroup (Fin 2)) := rfl
  have := measurableConstSMul_shift (G := FreeGroup (Fin 2)) (A := Bool)
  have := smulInvariantMeasure_shift (G := FreeGroup (Fin 2)) fairCoin
  rw [h1]
  exact standardBorelSpace_irreducibleCocycle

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

section Arbitrary

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X)
  [IsProbabilityMeasure μ] (G : Type) [Group G] [Countable G] [MulAction G X]
  [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]

/-- [The equivalence of the irreducible cocycles of the orbit equivalence relation of every
measure-preserving Borel action of a countable group on a standard Borel probability space reduces
to the unitary dual of the free group of infinite rank](goal). -/
theorem unitaryCocycle_borelReduces_unitaryDual_free :
    BorelReduces (IrreducibleCocycle.Equivalent (E := OrbitPair G) (μ := μ)
      (H := FixedHilbert none)) (UnitaryDualEquivalent (G := FreeGroup ℕ)) := by
  obtain ⟨K, _, _, -, h⟩ := unitaryCocycle_exists_reduction (μ := μ) (G := G)
  obtain ⟨f, hf, -, hfQ⟩ := unitaryDual_exists_reduction_to_free K
  exact h.trans ⟨f, hf, hfQ⟩

/-- [The equivalence of the irreducible cocycles of the orbit equivalence relation of every
measure-preserving Borel action of a countable group on a standard Borel probability space reduces
to that of E∞](goal). -/
theorem unitaryCocycle_borelReduces_cocycleRelationEInfinity :
    BorelReduces (IrreducibleCocycle.Equivalent (E := OrbitPair G) (μ := μ)
      (H := FixedHilbert none)) cocycleRelationEInfinity :=
  (unitaryCocycle_borelReduces_unitaryDual_free μ G).trans
    unitaryDual_free_borelReduces_cocycleRelationEInfinity

end Arbitrary

attribute [local instance] arrowAction in
/-- **The cocycles of E∞**: [the equivalence of the irreducible unitary cocycles of E∞ and the
unitary dual of the free group of infinite rank reduce to each other](goal). -/
theorem cocycleRelationEInfinity_borelBireducible_free :
    BorelReduces cocycleRelationEInfinity (UnitaryDualEquivalent (G := FreeGroup ℕ)) ∧
      BorelReduces (UnitaryDualEquivalent (G := FreeGroup ℕ)) cocycleRelationEInfinity := by
  refine ⟨?_, unitaryDual_free_borelReduces_cocycleRelationEInfinity⟩
  have := measurableConstSMul_shift (G := FreeGroup (Fin 2)) (A := Bool)
  have := smulInvariantMeasure_shift (G := FreeGroup (Fin 2)) fairCoin
  exact unitaryCocycle_borelReduces_unitaryDual_free
    (Measure.infinitePi fun _ : FreeGroup (Fin 2) ↦ fairCoin) (FreeGroup (Fin 2))

/-- [The equivalence of the irreducible cocycles of E∞ does not reduce to the equivalence of the
pure states of the CAR algebra](goal). -/
theorem not_cocycleRelationEInfinity_borelReduces_car :
    ¬ BorelReduces cocycleRelationEInfinity (pureStateGNSEquivalent (A := CARAlgebra)) := by
  refine fun h ↦ (unitaryDual_strictBorelReduces_free directSumSymThree_amenable).2
    ((unitaryDual_free_borelReduces_cocycleRelationEInfinity.trans h).trans
      (car_borelReduces_directSumSymThree_infinite.trans
        ⟨Subtype.val, measurable_subtype_coe, fun _ _ ↦ Iff.rfl⟩))

/-- **The cocycle separation**: [the equivalence of the irreducible unitary cocycles of E₀ is
strictly below the equivalence of the irreducible unitary cocycles of E∞](goal). -/
theorem cocycleRelation_strictBorelReduces :
    StrictBorelReduces cocycleRelationEZero cocycleRelationEInfinity :=
  ⟨cocycleRelationEZero_borelReduces_car.trans
    (pureState_borelReduces_cocycleRelationEInfinity CARAlgebra),
  fun h ↦ not_cocycleRelationEInfinity_borelReduces_car
    (h.trans cocycleRelationEZero_borelReduces_car)⟩

/-- **Amenable groups and E∞**: for a measure-preserving Borel action of [a countable amenable
group](hyp:hG) on a standard Borel probability space, [the equivalence of the irreducible unitary
cocycles of the orbit equivalence relation reduces to that of E₀, and it is strictly below that of
E∞](goal). -/
theorem unitaryCocycle_amenable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {G : Type} [Group G] [Countable G] [MulAction G X]
    [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ] (hG : DiscreteGroupAmenable G) :
    BorelReduces (IrreducibleCocycle.Equivalent (E := OrbitPair G) (μ := μ)
      (H := FixedHilbert none)) cocycleRelationEZero ∧
    StrictBorelReduces (IrreducibleCocycle.Equivalent (E := OrbitPair G) (μ := μ)
      (H := FixedHilbert none)) cocycleRelationEInfinity :=
  have h := (unitaryCocycle_borelReduces_car (μ := μ) hG).trans
    cocycleRelationEZero_borelBireducible_car.2
  ⟨h, h.trans cocycleRelation_strictBorelReduces.1, fun h1 ↦
    cocycleRelation_strictBorelReduces.2 (h1.trans h)⟩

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
