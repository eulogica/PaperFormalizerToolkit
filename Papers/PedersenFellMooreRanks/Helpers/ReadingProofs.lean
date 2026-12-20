module
public import Papers.PedersenFellMooreRanks.Helpers.SemidirectConvergence
public import Papers.PedersenFellMooreRanks.Helpers.RealizationRepresentations
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedral
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Discharge of the paper's bookkeeping readings

These lemmas prove the topology, stabilizer and integer-representative conventions that were
previously exposed as extra hypotheses of the classification theorem.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open Filter
open scoped Topology

variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F)

/-- [The continuous character space of the abelian factor in this semidirect product has a
countable base for its topology](goal). -/
theorem semidirectCharacters_secondCountable :
    SecondCountableTopology (SemidirectCharacters B F φ) := by
  change SecondCountableTopology (PontryaginDual B)
  change SecondCountableTopology (B →ₜ* Circle)
  exact (ContinuousMonoidHom.isEmbedding_toContinuousMap B Circle).secondCountableTopology

/-- In the character space, [a point is a cluster point of a sequence if and only if some
subsequence converges to that point](goal). -/
-- @node: ass:pin-37
lemma pin_15_holds : Assumptions.pin_15 B F φ := by
  let := semidirectCharacters_secondCountable B F φ
  intro z x
  constructor
  · exact fun hx ↦ hx.tendsto_subseq
  · rintro ⟨f, hf, hconv⟩
    exact hconv.mapClusterPt.of_comp hf.tendsto_atTop

-- @node: helper:pin-18-discharge
/-- [The finite factor is discrete, each element acts continuously, and the semidirect product
topology is the topology induced by its two coordinates](goal). -/
theorem pin_18_holds : Assumptions.pin_18 B F φ := by
  exact ⟨inferInstance, φ.2, rfl⟩

-- @node: helper:pin-19-discharge
/-- For every character and every element of the finite factor, [membership in the named
stabilizer is equivalent to fixing that character under the action](goal). -/
theorem pin_19_holds : Assumptions.pin_19 B F φ := by
  intro x f
  rfl

-- @node: helper:pin-20-discharge
/-- If [p is positive](hyp:hp), [the phase at any residue modulo p equals the complex exponential
of 2πi times any integer representing that residue, divided by p](goal). -/
theorem pin_20_holds (p : ℕ) (hp : 0 < p) : Assumptions.pin_20 p hp := by
  let : NeZero p := ⟨Nat.ne_of_gt hp⟩
  intro u a ha
  subst u
  rw [show (a : ZMod p) = a • (1 : ZMod p) by simp, AddChar.map_zsmul_eq_zpow]
  have hroot : finiteFieldPhase p hp (1 : ZMod p) =
      Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) := by
    simpa only [finiteFieldPhase, pow_one, Nat.cast_one] using
      AddChar.zmodChar_apply' (phaseRoot_pow p hp) 1
  rw [hroot, ← Complex.exp_int_mul]
  congr 1
  ring

-- @node: helper:pin-21-discharge
/-- If [p is positive](hyp:hp), [the phase convention for the distinguished representation
assigns to each residue modulo p the complex exponential of 2πi times any integer representative
divided by p](goal). -/
theorem pin_21_holds (p : ℕ) (hp : 0 < p) : Assumptions.pin_21 p hp :=
  pin_20_holds p hp

-- @node: helper:pin-22-discharge
/-- [The chosen topology on the infinite dihedral group is discrete](goal). -/
theorem pin_22_holds : Assumptions.pin_22 :=
  infiniteDihedral_discrete

end Papers.PedersenFellMooreRanks