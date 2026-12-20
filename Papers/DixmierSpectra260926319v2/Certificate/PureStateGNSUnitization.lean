module

public import Papers.DixmierSpectra260926319v2.Certificate.PureStateUnitizationEquivalence
public import Papers.DixmierSpectra260926319v2.Certificate.PublishedResults
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.PureStateRepresentation
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.UnitaryEquivalence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# GNS equivalence and unitization

A cyclic GNS representation for a pure state of the original algebra
extends to the normalized unitization state on the same Hilbert space.
Unitary intertwiners extend and restrict along the scalar-plus-ideal
decomposition. GNS uniqueness then compares the equivalence relations on
the two actual pure-state carriers.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A]

local notation "U" => Unitization ℂ A
local notation "Pure[" B "]" => {f : WeakDual ℂ B // IsPureState f}

/-- A cyclic irreducible representation of the given pure state by a unit
vector. The bundled representation uses the Toolkit's irreducible carrier. -/
structure PureStateGNSData (f : Pure[A]) where
  rep : IrreducibleRepresentation A
  vector : rep.val.H
  norm_vector : ‖vector‖ = 1
  eval : ∀ a : A, inner ℂ vector (rep.val.hom a vector) = f.val a
  cyclic : Dense (Submodule.span ℂ (Set.range fun a : A => rep.val.hom a vector) :
    Set rep.val.H)

/-- The Toolkit's GNS construction applied to a pure state. -/
noncomputable def pureStateGNS (f : Pure[A]) : PureStateGNSData f := by
  have hData : Nonempty (PureStateGNSData f) := by
    obtain ⟨π, v, hNorm, hEval, hCyclic⟩ :=
      exists_cyclicRepresentation_of_quasiState f.val f.property.2.1
    have hNormOne : ‖v‖ = 1 := by
      rw [isPureState_norm_eq_one f.property] at hNorm
      nlinarith [norm_nonneg v]
    exact ⟨⟨⟨π, π.isIrreducible_of_isPureState f.val v f.property hEval hCyclic⟩,
      v, hNormOne, hEval, hCyclic⟩⟩
  exact Classical.choice hData

/-- Equivalence of the GNS representations of two pure states. -/
def pureStateGNSEquivalent (f g : Pure[A]) : Prop :=
  UnitaryEquivalent (pureStateGNS f).rep (pureStateGNS g).rep

/-- GNS equivalence on pure states is an equivalence relation. -/
theorem pureStateGNSEquivalent_equivalence : Equivalence (pureStateGNSEquivalent (A := A)) :=
  ⟨fun f => unitaryEquivalent_equivalence.refl (pureStateGNS f).rep,
    fun h => unitaryEquivalent_equivalence.symm h,
    fun h k => unitaryEquivalent_equivalence.trans h k⟩

/-- The GNS setoid on the actual pure-state carrier of a complex C*-algebra. -/
def pureStateGNSSetoid (A : Type u) [NonUnitalCStarAlgebra A] : Setoid (Pure[A]) :=
  ⟨pureStateGNSEquivalent, pureStateGNSEquivalent_equivalence⟩

/-- The unital extension of a representation, acting on the same Hilbert space. -/
noncomputable abbrev unitizedHilbertRepresentation (π : HilbertRepresentation A) :
    HilbertRepresentation U where
  H := π.H
  normedAddCommGroup := π.normedAddCommGroup
  innerProductSpace := π.innerProductSpace
  completeSpace := π.completeSpace
  hom := (Unitization.starLift π.hom).toNonUnitalStarAlgHom
  continuous_hom := by
    let _ := NonUnitalStarAlgHom.instContinuousLinearMapClassComplex
      (F := U →⋆ₙₐ[ℂ] (π.H →L[ℂ] π.H))
    exact map_continuous _

/-- The unitized action restricts to the original action on the embedded ideal. -/
@[simp] theorem unitizedHilbertRepresentation_inr (π : HilbertRepresentation A) (a : A) :
    (unitizedHilbertRepresentation π).hom (a : U) = π.hom a := by
  change Unitization.starLift π.hom (a : U) = π.hom a
  calc
    _ = Unitization.starLift.symm (Unitization.starLift π.hom) a :=
      (Unitization.starLift_symm_apply_apply _ a).symm
    _ = π.hom a := DFunLike.congr_fun (Unitization.starLift.symm_apply_apply π.hom) a

/-- The new unit acts by the identity operator. -/
@[simp] theorem unitizedHilbertRepresentation_one (π : HilbertRepresentation A) :
    (unitizedHilbertRepresentation π).hom (1 : U) = 1 := by
  change Unitization.starLift π.hom (1 : U) = 1
  exact map_one _

/-- The extended action is the scalar action plus the original action on the ideal. -/
theorem unitizedHilbertRepresentation_apply (π : HilbertRepresentation A) (b : U)
    (v : π.H) :
    (unitizedHilbertRepresentation π).hom b v = b.fst • v + π.hom b.snd v := by
  let L : U →⋆ₙₐ[ℂ] (π.H →L[ℂ] π.H) := (unitizedHilbertRepresentation π).hom
  have hOne : L (1 : U) = 1 := unitizedHilbertRepresentation_one π
  have hInr : L (b.snd : U) = π.hom b.snd := unitizedHilbertRepresentation_inr π b.snd
  change L b v = _
  calc
    L b v = L (b.fst • (1 : U) + (b.snd : U)) v :=
      congrArg (fun c : U => L c v) (unitization_smul_one_add_inr b).symm
    _ = _ := by
      rw [map_add L, map_smul L, hOne, hInr, add_apply, smul_apply, one_apply_eq_self]

/-- Irreducibility persists because every closed invariant subspace for
the extension is invariant for the original action. -/
noncomputable def unitizedIrreducibleRepresentation (π : IrreducibleRepresentation A) :
    IrreducibleRepresentation U := by
  refine ⟨unitizedHilbertRepresentation π.val, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := π.property.1
    refine ⟨(a : U), ?_⟩
    change (unitizedHilbertRepresentation π.val).hom (a : U) ≠ 0
    rw [unitizedHilbertRepresentation_inr π.val a]
    exact ha
  · intro V hV
    refine π.property.2 V ?_
    intro a v hv
    have hw := hV (a : U) v hv
    change (unitizedHilbertRepresentation π.val).hom (a : U) v ∈ V at hw
    rw [unitizedHilbertRepresentation_inr π.val a] at hw
    exact hw

/-- Exactly the same unitary intertwiners work before and after unitization. -/
theorem unitaryEquivalent_unitized_iff (π ρ : IrreducibleRepresentation A) :
    UnitaryEquivalent (unitizedIrreducibleRepresentation π)
      (unitizedIrreducibleRepresentation ρ) ↔ UnitaryEquivalent π ρ := by
  change (∃ W : π.val.H ≃ₗᵢ[ℂ] ρ.val.H, ∀ (b : U) (v : π.val.H),
    W ((unitizedHilbertRepresentation π.val).hom b v) =
      (unitizedHilbertRepresentation ρ.val).hom b (W v)) ↔ UnitaryEquivalent π ρ
  constructor
  · rintro ⟨W, hW⟩
    refine ⟨W, fun a v => ?_⟩
    have h := hW (a : U) v
    rw [unitizedHilbertRepresentation_inr π.val a,
      unitizedHilbertRepresentation_inr ρ.val a] at h
    exact h
  · rintro ⟨W, hW⟩
    refine ⟨W, fun b v => ?_⟩
    calc
      _ = W (b.fst • v + π.val.hom b.snd v) :=
        congrArg (fun x : π.val.H => W x) (unitizedHilbertRepresentation_apply π.val b v)
      _ = b.fst • W v + ρ.val.hom b.snd (W v) := by
        simp only [map_add, map_smul, hW b.snd v]
      _ = _ := (unitizedHilbertRepresentation_apply ρ.val b (W v)).symm

/-- The original GNS vector still represents the normalized state and is
cyclic for the extended action. -/
noncomputable def PureStateGNSData.unitize {f : Pure[A]} (d : PureStateGNSData f) :
    PureStateGNSData (unitizationPureStateLift f).val := by
  let F := (unitizationPureStateLift f).val
  refine ⟨unitizedIrreducibleRepresentation d.rep, ?_, ?_, ?_, ?_⟩
  · change d.rep.val.H
    exact d.vector
  · change ‖d.vector‖ = 1
    exact d.norm_vector
  · intro b
    have hOne : F.val 1 = 1 :=
      (isPureState_iff_mem_extremePoints_normalizedQuasiStateSpace.mp F.property).1.2
    have hInr (a : A) : F.val (a : U) = f.val a := by
      simpa only [unitizationRestrictDual_apply] using
        DFunLike.congr_fun (unitizationRestrictDual_pureStateLift f) a
    have hInnerOne : inner ℂ d.vector d.vector = 1 := by
      rw [inner_self_eq_norm_sq_to_K, d.norm_vector]
      norm_num
    change inner ℂ d.vector ((unitizedHilbertRepresentation d.rep.val).hom b d.vector) =
      F.val b
    calc
      _ = inner ℂ d.vector (b.fst • d.vector + d.rep.val.hom b.snd d.vector) :=
        congrArg (fun v : d.rep.val.H => inner ℂ d.vector v)
          (unitizedHilbertRepresentation_apply d.rep.val b d.vector)
      _ = b.fst + f.val b.snd := by
        simp only [inner_add_right, inner_smul_right, hInnerOne, mul_one, d.eval b.snd]
      _ = F.val (b.fst • (1 : U) + (b.snd : U)) := by
        simp only [map_add, map_smul, hOne, hInr b.snd, smul_eq_mul, mul_one]
      _ = F.val b :=
        congrArg (fun c : U => F.val c) (unitization_smul_one_add_inr b)
  · change Dense (Submodule.span ℂ
      (Set.range fun b : U => (unitizedHilbertRepresentation d.rep.val).hom b d.vector) :
      Set d.rep.val.H)
    refine Dense.mono ?_ d.cyclic
    apply Submodule.span_mono
    rintro _ ⟨a, rfl⟩
    refine ⟨(a : U), ?_⟩
    exact congrArg (fun T : d.rep.val.H →L[ℂ] d.rep.val.H => T d.vector)
      (unitizedHilbertRepresentation_inr d.rep.val a)

private theorem PureStateGNSData.unitize_rep {f : Pure[A]} (d : PureStateGNSData f) :
    d.unitize.rep = unitizedIrreducibleRepresentation d.rep :=
  rfl

/-- Cyclic realizations of the same state present the same equivalence class,
using the already named published uniqueness result. -/
theorem PureStateGNSData.unitaryEquivalent {f : Pure[A]} (d e : PureStateGNSData f) :
    UnitaryEquivalent d.rep e.rep := by
  obtain ⟨W, _, hW⟩ := derezinskiGerard_theorem_6_36_gns_uniqueness
    d.rep.val e.rep.val d.vector e.vector d.norm_vector e.norm_vector d.cyclic e.cyclic
    (fun a => (d.eval a).trans (e.eval a).symm)
  exact ⟨W, hW⟩

/-- The homeomorphism removing the augmentation point transports the
actual GNS equivalence relations. -/
theorem pureStateGNSEquivalent_unitization_iff (f g : Pure[A]) :
    pureStateGNSEquivalent (unitizationPureStateLift f).val
      (unitizationPureStateLift g).val ↔ pureStateGNSEquivalent f g := by
  let d := pureStateGNS f
  let e := pureStateGNS g
  let df := pureStateGNS (unitizationPureStateLift f).val
  let eg := pureStateGNS (unitizationPureStateLift g).val
  change UnitaryEquivalent df.rep eg.rep ↔ UnitaryEquivalent d.rep e.rep
  have hd := d.unitize.unitaryEquivalent df
  have he := e.unitize.unitaryEquivalent eg
  rw [PureStateGNSData.unitize_rep d] at hd
  rw [PureStateGNSData.unitize_rep e] at he
  constructor
  · intro h
    apply (unitaryEquivalent_unitized_iff d.rep e.rep).mp
    exact unitaryEquivalent_equivalence.trans hd
      (unitaryEquivalent_equivalence.trans h (unitaryEquivalent_equivalence.symm he))
  · intro h
    exact unitaryEquivalent_equivalence.trans (unitaryEquivalent_equivalence.symm hd)
      (unitaryEquivalent_equivalence.trans ((unitaryEquivalent_unitized_iff d.rep e.rep).mpr h) he)

end Papers.DixmierSpectra260926319v2.Certificate
