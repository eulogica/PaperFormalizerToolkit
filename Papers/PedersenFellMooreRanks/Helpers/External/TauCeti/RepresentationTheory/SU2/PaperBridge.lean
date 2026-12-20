module

public import Papers.PedersenFellMooreRanks.Basic
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.RepresentationTheory.SU2.Model
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.RepresentationTheory.Compact.UnitaryModel

/-!
# Concrete irreducible unitary representations of SU(2)

The symmetric-power and unitarization proofs are ported from TauCeti, commit
a6027b1d24fcb935c53bd5b50d11b40991cda418, in the accompanying Apache-2.0 subtree.
This paper-owned bridge turns those checked representation-theoretic declarations into the
paper's strongly continuous unitary representation interface. No invariant inner product on the
raw weight basis is assumed: Haar averaging and conjugation supply unitarity.
-/

@[expose] public section

universe u v

namespace Papers.PedersenFellMooreRanks

section Bridge

variable {G : Type u} [Group G] [TopologicalSpace G]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Given [a representation π of a topological group G on a complex Hilbert space V](hyp:π),
[continuity of its operators in operator norm](hyp:hc), and [unitarity of every operator](hyp:hu),
the [associated strongly continuous unitary representation](goal) uses the same space and action
in the paper's representation interface. -/
noncomputable def contUnitaryToPaper (π : ContRepresentation ℂ G V)
    (hc : Continuous π) (hu : ContRepresentation.IsUnitary π) :
    StronglyContinuousUnitaryRepresentation.{u, v} G where
  H := V
  op := π
  map_one := map_one π.toMonoidHom
  map_mul := map_mul π.toMonoidHom
  isUnitary g := by
    have hmem := (ContRepresentation.isUnitary_iff_mem_unitary π).mp hu g
    exact ⟨Unitary.star_mul_self_of_mem hmem, Unitary.mul_star_self_of_mem hmem⟩
  stronglyContinuous v := hc.clm_apply continuous_const

/-- If [the operators of a complex Hilbert-space representation π vary continuously in operator
norm](hyp:hc), [every operator is unitary](hyp:hu), and [the representation is algebraically
irreducible](hyp:hi), then [its associated representation in the paper's interface has a nonzero
space and no closed invariant subspaces other than zero and the whole space](goal). -/
theorem contUnitaryToPaper_irreducible (π : ContRepresentation ℂ G V)
    (hc : Continuous π) (hu : ContRepresentation.IsUnitary π)
    (hi : π.toRepresentation.IsIrreducible) :
    (contUnitaryToPaper π hc hu).IsIrreducible := by
  have : π.toRepresentation.IsIrreducible := hi
  have : Nontrivial V := hi.nontrivial
  refine ⟨?_, ?_⟩
  · change Nontrivial V
    infer_instance
  intro W _ hW
  let T : Subrepresentation π.toRepresentation :=
    { toSubmodule := W
      apply_mem_toSubmodule := hW }
  rcases eq_bot_or_eq_top T with hT | hT
  · left
    exact (congrArg Subrepresentation.toSubmodule hT).trans
      (Subrepresentation.toSubmodule_bot _)
  · right
    exact (congrArg Subrepresentation.toSubmodule hT).trans
      (Subrepresentation.toSubmodule_top _)

end Bridge

/-- For [a nonnegative integer degree d](hyp:d), the [unitarizing change of coordinates](goal)
is a chosen continuous complex linear bijection of complex (d+1)-dimensional Euclidean space
whose conjugation turns the symmetric-power model into a unitary representation. -/
noncomputable def su2UnitarizingEquiv (d : ℕ) :
    EuclideanSpace ℂ (Fin (d + 1)) ≃L[ℂ] EuclideanSpace ℂ (Fin (d + 1)) :=
  Classical.choose
    (ContRepresentation.exists_isUnitary_congr (TauCeti.SU2.symPowerModel d)
      (TauCeti.SU2.continuous_symPowerModel d))

/-- [Conjugating the degree-d symmetric-power model by the chosen unitarizing change of
coordinates gives a representation in which every operator is unitary](goal). -/
theorem su2UnitarizingEquiv_unitary (d : ℕ) :
    ContRepresentation.IsUnitary
      (ContinuousLinearEquiv.congr (su2UnitarizingEquiv d) (TauCeti.SU2.symPowerModel d)) :=
  Classical.choose_spec
    (ContRepresentation.exists_isUnitary_congr (TauCeti.SU2.symPowerModel d)
      (TauCeti.SU2.continuous_symPowerModel d))

/-- [The degree-d symmetric-power action conjugated by the chosen unitarizing change of
coordinates depends continuously on the SU(2) element in operator norm](goal). -/
theorem su2UnitarizingEquiv_continuous (d : ℕ) :
    Continuous
      (ContinuousLinearEquiv.congr (su2UnitarizingEquiv d) (TauCeti.SU2.symPowerModel d)) :=
  ContinuousLinearEquiv.continuous_congr _
    (TauCeti.SU2.continuous_symPowerModel d)

/-- [The degree-d symmetric-power action conjugated by the chosen unitarizing change of
coordinates has a nonzero space and no invariant complex linear subspaces other than zero
and the whole space](goal). -/
theorem su2UnitarizingEquiv_irreducible (d : ℕ) :
    (ContinuousLinearEquiv.congr (su2UnitarizingEquiv d)
      (TauCeti.SU2.symPowerModel d)).toRepresentation.IsIrreducible :=
  ContinuousLinearEquiv.isIrreducible_congr _
    (TauCeti.SU2.isIrreducible_symPowerModel d)

/-- For [a nonnegative integer degree d](hyp:d), the [concrete irreducible representation of
SU(2)](goal) is its degree-d symmetric-power model after the chosen unitarizing change of
coordinates, viewed as a strongly continuous unitary representation of dimension d+1. -/
noncomputable def su2IrreducibleRepresentation (d : ℕ) :
    GroupIrreducibleRepresentation SpecialUnitaryTwo :=
  ⟨contUnitaryToPaper
      (ContinuousLinearEquiv.congr (su2UnitarizingEquiv d) (TauCeti.SU2.symPowerModel d))
      (su2UnitarizingEquiv_continuous d) (su2UnitarizingEquiv_unitary d),
    contUnitaryToPaper_irreducible _ _ _ (su2UnitarizingEquiv_irreducible d)⟩

/-- [The complex dimension of the Hilbert space of the degree-d concrete irreducible
representation of SU(2) is d+1](goal). -/
theorem su2IrreducibleRepresentation_finrank (d : ℕ) :
    Module.finrank ℂ (su2IrreducibleRepresentation d).1.H = d + 1 := by
  change Module.finrank ℂ (EuclideanSpace ℂ (Fin (d + 1))) = d + 1
  simp

-- keep: Preserve su2_irreducible_dimensions_unbounded as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- [For every nonnegative integer n, SU(2) has an irreducible strongly continuous unitary
representation whose Hilbert space has complex dimension strictly greater than n](goal). -/
theorem su2_irreducible_dimensions_unbounded (n : ℕ) :
    ∃ π : GroupIrreducibleRepresentation SpecialUnitaryTwo, n < Module.finrank ℂ π.1.H := by
  refine ⟨su2IrreducibleRepresentation n, ?_⟩
  rw [su2IrreducibleRepresentation_finrank]
  omega

end Papers.PedersenFellMooreRanks

