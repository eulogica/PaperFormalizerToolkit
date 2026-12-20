module

public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedExpectation
public import Papers.DixmierSpectra260926319v2.Certificate.CrossedRegularIrreducibility
public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSPureVectorState
public import Papers.DixmierSpectra260926319v2.Certificate.PureStateGNSUnitization

/-!
# The pure-state map of the regular point representations

At free points the identity-vector states are pure. The expectation
identifies their evaluations, and the cyclic regular representations
identify their GNS equivalence relation with the original orbits.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter Set
open Toolkit.Tricks.Analysis.Normed
open scoped CStarAlgebra ENNReal InnerProductSpace Topology

universe u

variable {Γ X : Type u} [Group Γ] [DecidableEq Γ] [MulAction Γ X]
  [TopologicalSpace X] [CompactSpace X] [ContinuousConstSMul Γ X]
  [T1Space X] [NormalSpace X]

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

local notation "B" => ReducedPointCrossedProduct Γ X
local notation "L2" => CrossedPointL2 Γ
local notation "δ" => (lp.single 2 (1 : Γ) (1 : ℂ) : L2)
local notation "Pure" => {f : WeakDual ℂ B // IsPureState f}

theorem norm_reducedPointCrossed_identityVector : ‖δ‖ = 1 := by
  rw [lp.norm_single (by simp)]
  exact norm_one

/-- The pure state of the regular representation at a free point. -/
noncomputable def reducedPointCrossedPureState (x : X)
    (hFree : ∀ g : Γ, g • x = x → g = 1) : Pure := by
  letI : Nontrivial L2 := crossedPointL2_nontrivial Γ
  exact ⟨(repOnVectorState (reducedPointCrossedRepresentation Γ X x) δ
      norm_reducedPointCrossed_identityVector).val,
    repOnVectorState_isPure_of_irreducible (reducedPointCrossedRepresentation Γ X x)
      (isIrreducibleRep_reducedPointCrossedRepresentation x hFree) δ
      norm_reducedPointCrossed_identityVector⟩

theorem reducedPointCrossedPureState_apply (x : X)
    (hFree : ∀ g : Γ, g • x = x → g = 1) (b : B) :
    (reducedPointCrossedPureState x hFree).val b = reducedPointCrossedExpectation b x := by
  change (repOnVectorState (reducedPointCrossedRepresentation Γ X x) δ
    norm_reducedPointCrossed_identityVector).val b = _
  rw [repOnVectorState_apply, reducedPointCrossedExpectation_apply, lp.inner_single_left]
  simp [RCLike.inner_apply]

/-- For a free action, the point-state map is weak-star continuous. -/
theorem continuous_reducedPointCrossedPureState
    (hFree : ∀ (x : X) (g : Γ), g • x = x → g = 1) :
    Continuous (fun x : X => reducedPointCrossedPureState x (hFree x)) := by
  apply continuous_induced_rng.mpr
  apply WeakDual.continuous_of_continuous_eval
  intro b
  change Continuous (fun x : X => (reducedPointCrossedPureState x (hFree x)).val b)
  have hEval : (fun x : X => (reducedPointCrossedPureState x (hFree x)).val b) =
      (fun x : X => reducedPointCrossedExpectation b x) :=
    funext fun x => reducedPointCrossedPureState_apply x (hFree x) b
  rw [hEval]
  exact (reducedPointCrossedExpectation b).continuous

/-- Restriction of the point-state map to continuous coefficients recovers the point. -/
theorem injective_reducedPointCrossedPureState
    (hFree : ∀ (x : X) (g : Γ), g • x = x → g = 1) :
    Function.Injective (fun x : X => reducedPointCrossedPureState x (hFree x)) := by
  intro x y hxy
  apply eq_of_all_complexContinuousMap_apply_eq
  intro f
  have h := congrArg (fun p : Pure => p.val (reducedPointCrossedCoefficient Γ X f)) hxy
  simpa only [reducedPointCrossedPureState_apply, reducedPointCrossedExpectation_coefficient]
    using h

/-- The identity vector is cyclic for the entire reduced regular algebra. -/
theorem dense_reducedPointCrossed_identityVector (x : X) :
    Dense (Submodule.span ℂ (Set.range
      (fun b : B => reducedPointCrossedRepresentation Γ X x b δ)) : Set L2) := by
  let S : Submodule ℂ L2 :=
    Submodule.span ℂ (Set.range (fun b : B => reducedPointCrossedRepresentation Γ X x b δ))
  intro v
  change v ∈ closure (S : Set L2)
  have hBasis (t : Γ) : (lp.single 2 t (1 : ℂ) : L2) ∈ S := by
    have h : reducedPointCrossedRepresentation Γ X x (reducedPointCrossedGenerator Γ X t) δ =
        lp.single 2 t (1 : ℂ) := by
      calc
        _ = regularPointLeftShift Γ t δ := by
          apply lp.ext
          funext j
          exact (reducedPointCrossedRepresentation_generator Γ X x t δ j).trans
            (regularPointLeftShift_apply t j δ).symm
        _ = _ := by rw [regularPointLeftShift_apply_single, mul_one]
    exact h ▸ Submodule.subset_span ⟨reducedPointCrossedGenerator Γ X t, rfl⟩
  have hSingle (t : Γ) : (lp.single 2 t (v t) : L2) ∈ S := by
    rw [show (lp.single 2 t (v t) : L2) = v t • (lp.single 2 t (1 : ℂ) : L2) by
      rw [← lp.single_smul, smul_eq_mul, mul_one]]
    exact S.smul_mem _ (hBasis t)
  refine mem_closure_of_tendsto (lp.hasSum_single (p := 2) (by simp) v) ?_
  exact Eventually.of_forall fun s => Submodule.sum_mem S fun t _ => hSingle t

/-- Bundle the regular representation in the form used by the GNS uniqueness theorem. -/
noncomputable def reducedPointCrossedHilbertRepresentation (x : X) :
    HilbertRepresentation B where
  H := L2
  hom := (reducedPointCrossedRepresentation Γ X x).toNonUnitalStarAlgHom
  continuous_hom := map_continuous (reducedPointCrossedRepresentation Γ X x).toNonUnitalStarAlgHom

theorem reducedPointCrossedHilbertRepresentation_isIrreducible (x : X)
    (hFree : ∀ g : Γ, g • x = x → g = 1) :
    (reducedPointCrossedHilbertRepresentation (Γ := Γ) x).IsIrreducible := by
  letI : Nontrivial L2 := crossedPointL2_nontrivial Γ
  constructor
  · refine ⟨1, ?_⟩
    change reducedPointCrossedRepresentation Γ X x 1 ≠ 0
    rw [map_one]
    exact one_ne_zero
  · intro V hV
    rcases reducedPointCrossed_closedInvariant_eq_bot_or_top x hFree
        V.toSubmodule V.isClosed hV with hBot | hTop
    · exact Or.inl (ClosedSubmodule.toSubmodule_injective hBot)
    · exact Or.inr (ClosedSubmodule.toSubmodule_injective hTop)

/-- A cyclic realization of the point state on the actual regular Hilbert space. -/
noncomputable def reducedPointCrossedPureStateGNSData (x : X)
    (hFree : ∀ g : Γ, g • x = x → g = 1) :
    PureStateGNSData (A := B) (reducedPointCrossedPureState x hFree) where
  rep := ⟨reducedPointCrossedHilbertRepresentation (Γ := Γ) x,
    reducedPointCrossedHilbertRepresentation_isIrreducible x hFree⟩
  vector := δ
  norm_vector := norm_reducedPointCrossed_identityVector
  eval b := (repOnVectorState_apply (reducedPointCrossedRepresentation Γ X x) δ
    norm_reducedPointCrossed_identityVector b).symm
  cyclic := dense_reducedPointCrossed_identityVector x

/-- The regular representations of points detect exactly the original orbits. -/
theorem reducedPointCrossed_unitaryEquivalent_iff_orbit (x y : X)
    (hx : ∀ g : Γ, g • x = x → g = 1) (hy : ∀ g : Γ, g • y = y → g = 1) :
    UnitaryEquivalent (reducedPointCrossedPureStateGNSData x hx).rep
      (reducedPointCrossedPureStateGNSData y hy).rep ↔ y ∈ MulAction.orbit Γ x := by
  constructor
  · rintro ⟨W, hW⟩
    let e : HilbertBasis Γ ℂ L2 := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ L2)
    let Dₓ (f : C(X, ℂ)) := reducedPointCrossedRepresentation Γ X x
      (reducedPointCrossedCoefficient Γ X f)
    let Dᵧ (f : C(X, ℂ)) := reducedPointCrossedRepresentation Γ X y
      (reducedPointCrossedCoefficient Γ X f)
    have hDₓ : RegularPointDiagonalFormula e x Dₓ := fun f v t =>
      reducedPointCrossedRepresentation_coefficient Γ X x f v t
    have hDᵧ : RegularPointDiagonalFormula e y Dᵧ := fun f v t =>
      reducedPointCrossedRepresentation_coefficient Γ X y f v t
    exact mem_orbit_of_regularPointDiagonalIntertwiner_of_normalSpace e x y Dₓ Dᵧ
      hDₓ hDᵧ W (fun f v => hW (reducedPointCrossedCoefficient Γ X f) v)
  · intro hOrbit
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hOrbit
    exact ⟨regularPointRightShift g, reducedPointCrossedRightShift_intertwines x g⟩

/-- The continuous point-state map reduces the orbit relation to pure-state GNS equivalence. -/
theorem reducedPointCrossedPureState_gnsEquivalent_iff_orbit (x y : X)
    (hx : ∀ g : Γ, g • x = x → g = 1) (hy : ∀ g : Γ, g • y = y → g = 1) :
    pureStateGNSEquivalent (A := B) (reducedPointCrossedPureState x hx)
      (reducedPointCrossedPureState y hy) ↔ y ∈ MulAction.orbit Γ x := by
  let d := reducedPointCrossedPureStateGNSData x hx
  let e := reducedPointCrossedPureStateGNSData y hy
  have hd := d.unitaryEquivalent (pureStateGNS (A := B) (reducedPointCrossedPureState x hx))
  have he := e.unitaryEquivalent (pureStateGNS (A := B) (reducedPointCrossedPureState y hy))
  rw [← reducedPointCrossed_unitaryEquivalent_iff_orbit (Γ := Γ) x y hx hy]
  constructor
  · intro h
    exact unitaryEquivalent_equivalence.trans hd
      (unitaryEquivalent_equivalence.trans h (unitaryEquivalent_equivalence.symm he))
  · intro h
    exact unitaryEquivalent_equivalence.trans (unitaryEquivalent_equivalence.symm hd)
      (unitaryEquivalent_equivalence.trans h he)

end Papers.DixmierSpectra260926319v2.Certificate
