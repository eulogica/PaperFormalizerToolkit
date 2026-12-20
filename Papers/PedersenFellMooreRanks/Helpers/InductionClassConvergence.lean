module
public import Papers.PedersenFellMooreRanks.Helpers.FiniteUnitaryMultiplicityTools
public import Papers.PedersenFellMooreRanks.Helpers.InductionIntegratedRankContinuity
public import Papers.PedersenFellMooreRanks.Helpers.GroupDualConvergence
public import Papers.PedersenFellMooreRanks.Helpers.IntegratedIntertwiners

/-! # InductionClassConvergence

Paper-owned proof helpers for the first-family Fell rank; no new literature axioms.
-/

@[expose] public section

universe u


namespace Papers.PedersenFellMooreRanks
open Filter Set
open scoped Topology
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F) (H : Subgroup F) (σ : GroupUnitaryRepresentation H)
  [FiniteDimensional ℂ σ.H]
set_option backward.isDefEq.respectTransparency false in
-- @node: helper:littleGroupInduction-class-tendsto-of-quotient-intertwiner
/-- Suppose [characters fixed by a subgroup converge](hyp:hz), [each induced representation
along the sequence is irreducible](hyp:hirr), and a bounded linear map from the limiting
induced representation to an irreducible representation [is nonzero](hyp:hT) and
[commutes with every group operator](hyp:hTi). Then [the unitary-equivalence classes of the
sequence of induced representations converge to the class of that irreducible target](goal). -/
lemma littleGroupInduction_class_tendsto_of_quotient_intertwiner
    {z : ℕ → fixedStabilizerCharacters B F φ H} {x : fixedStabilizerCharacters B F φ H}
    (hz : Tendsto z atTop (𝓝 x))
    (hirr : ∀ n, (littleGroupInduction B F φ (z n).1 H σ (z n).2).IsIrreducible)
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    (T : (littleGroupInduction B F φ x.1 H σ x.2).H →L[ℂ] π.1.H)
    (hT : T ≠ 0)
    (hTi : ∀ g ξ, T ((littleGroupInduction B F φ x.1 H σ x.2).op g ξ) = π.1.op g (T ξ)) :
    Tendsto (fun n ↦ Quotient.mk _ ⟨littleGroupInduction B F φ (z n).1 H σ (z n).2, hirr n⟩)
      atTop (𝓝 (Quotient.mk _ π : UnitaryDual (SemidirectGroup B F φ))) := by
  let G := SemidirectGroup B F φ
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let δ := littleGroupInduction B F φ x.1 H σ x.2
  let : FiniteDimensional ℂ δ.H := inducedCovariantSpace_finiteDimensional F H σ
  have hsurj := unitaryIntertwiner_surjective_of_nonzero G δ π.1 π.2 T hTi hT
  apply groupDual_tendsto_of_eventually_nonzero G
  intro a ha
  have hπa := (groupKernelOpen_mk_iff G π a).mp ha
  have hδa : (groupIntegratedRepresentation G δ).ρ a ≠ 0 :=
    integratedForm_nonzero_of_quotient_intertwiner G δ π.1 T hTi hsurj a hπa
  have hevent := (littleGroupInduction_integratedOpTendsto B F φ H σ hz a)
    (isOpen_compl_singleton.mem_nhds hδa)
  filter_upwards [hevent] with n hn
  exact (groupKernelOpen_mk_iff G ⟨littleGroupInduction B F φ (z n).1 H σ (z n).2, hirr n⟩ a).mpr hn

end Papers.PedersenFellMooreRanks

