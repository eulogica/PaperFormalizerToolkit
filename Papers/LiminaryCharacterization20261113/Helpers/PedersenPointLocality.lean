module

public import Papers.LiminaryCharacterization20261113.Helpers.Spectra
public import Papers.LiminaryCharacterization20261113.Helpers.WeightedEquivalence
public import Papers.LiminaryCharacterization20261113.Helpers.WeightedLocality
public import Papers.LiminaryCharacterization20261113.Helpers.StrictPositiveWeights

/-! # Pointwise ideal locality and strictly-positive Pedersen invariants -/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Helpers TopologicalSpace

variable {A : Type u} [NonUnitalCStarAlgebra A]

-- @node: dimensionWeight_pos
/-- At every irreducible representation class, [the representation dimension is
strictly positive](goal). -/
lemma dimensionWeight_pos (t : Spectrum A) : 0 < dimensionWeight A t := by
  classical
  induction t using Quotient.inductionOn with
  | h π =>
    haveI : Nontrivial π.H := π.nontrivial
    change 0 < hilbertDimension π.H
    unfold hilbertDimension
    split_ifs with hfd
    · haveI := hfd
      exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℂ π.H)
    · exact ENat.top_pos

-- @node: pedersenRank_eq_iSup_pointPedersenRank
/-- [The Pedersen rank of the algebra is the supremum of its pointwise Pedersen
ranks over all irreducible representation classes](goal). -/
lemma pedersenRank_eq_iSup_pointPedersenRank :
    pedersenRank A = ⨆ t : Spectrum A, pointPedersenRank t := by
  exact spaceRank_eq_iSup_of_positive (dimensionWeight A) dimensionWeight_pos

-- @node: idealOpenSet_isOpen
/-- For any two-sided ideal, [the representation classes that do not annihilate
the ideal form an open subset of the spectrum](goal). -/
lemma idealOpenSet_isOpen (I : TwoSidedIdeal A) : IsOpen (idealOpenSet I) := by
  have heq : idealOpenSet I = ⋃ a : I, kernelOpen (a : A) := by
    ext t
    simp only [idealOpenSet, dualIdealOpen, mem_ofPred_eq, mem_iUnion, kernelOpen]
    exact ⟨fun h ↦ by
      obtain ⟨a, ha, hnot⟩ := Set.not_subset.mp h
      exact ⟨⟨a, ha⟩, hnot⟩,
      fun ⟨a, ha⟩ h ↦ ha (h a.2)⟩
  rw [heq]
  apply isOpen_iUnion
  intro a
  have hk : IsOpen (primitiveKernelOpen (A := A) (a : A)) :=
    isOpen_generateFrom_of_mem ⟨(a : A), rfl⟩
  exact hk.preimage (primitiveKernelMap_continuous (A := A))

-- @node: pointPedersen_ideal_eq
/-- If [a two-sided ideal is closed](hyp:hI), then [the canonical identification of
its spectrum with an open subset of the ambient spectrum preserves both pointwise
Pedersen order and pointwise Pedersen rank](goal). -/
lemma pointPedersen_ideal_eq (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A))
    (t : Spectrum (idealSubalgebra I hI)) :
    pointPedersenOrder t = pointPedersenOrder (idealDualHomeomorph I hI t).1 ∧
      pointPedersenRank t = pointPedersenRank (idealDualHomeomorph I hI t).1 := by
  let e : Spectrum (idealSubalgebra I hI) ≃ₜ idealOpenSet I := idealDualHomeomorph I hI
  let w : idealOpenSet I → ℕ∞ := fun s ↦ dimensionWeight A s.1
  have hw : dimensionWeight (idealSubalgebra I hI) = w ∘ e := by
    funext s
    exact (representationDimension_idealDualHomeomorph I hI s).symm
  constructor
  · change pointOrder (dimensionWeight (idealSubalgebra I hI)) t = _
    rw [hw, pointOrder_homeomorph w e]
    exact pointOrder_open_restriction (dimensionWeight A) _ (idealOpenSet_isOpen I) (e t)
  · change pointRank (dimensionWeight (idealSubalgebra I hI)) t = _
    rw [hw, pointRank_homeomorph w e]
    exact pointRank_open_restriction (dimensionWeight A) _ (idealOpenSet_isOpen I) (e t)

-- @node: pedersenRank_ideal_le
/-- If [a two-sided ideal is closed](hyp:hI), then [its Pedersen rank is at most
the Pedersen rank of the ambient algebra](goal). -/
lemma pedersenRank_ideal_le (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A)) :
    pedersenRank (idealSubalgebra I hI) ≤ pedersenRank A := by
  rw [pedersenRank_eq_iSup_pointPedersenRank, pedersenRank_eq_iSup_pointPedersenRank]
  apply Ordinal.iSup_le
  intro t
  rw [(pointPedersen_ideal_eq I hI t).2]
  exact Ordinal.le_iSup (fun s : Spectrum A ↦ pointPedersenRank s)
    (idealDualHomeomorph I hI t).1

-- @node: pedersen_ideal_global_bounds_of_exhaustion
/-- If [a two-sided ideal is closed](hyp:hI) and [some ordinal derivative of the
ambient dimension function is empty](hyp:hex), then [both the Pedersen length and
the Pedersen rank of the ideal are bounded by those of the ambient algebra](goal). -/
lemma pedersen_ideal_global_bounds_of_exhaustion (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A))
    (hex : ∃ α : Ordinal.{u + 1}, weightDerivative (dimensionWeight A) α = ∅) :
    pedersenLength (idealSubalgebra I hI) ≤ pedersenLength A ∧
      pedersenRank (idealSubalgebra I hI) ≤ pedersenRank A := by
  let f : Spectrum (idealSubalgebra I hI) → Spectrum A := fun t ↦ (idealDualHomeomorph I hI t).1
  have hf : Continuous f := by fun_prop
  have hw : dimensionWeight (idealSubalgebra I hI) = dimensionWeight A ∘ f := by
    funext t
    exact (representationDimension_idealDualHomeomorph I hI t).symm
  change spaceLength _ ≤ spaceLength _ ∧ spaceRank _ ≤ spaceRank _
  rw [hw]
  exact global_invariants_continuous_pullback_le (dimensionWeight A) f hf hex

-- @node: pedersen_quotient_global_bounds_of_exhaustion
/-- If [a two-sided ideal is closed](hyp:hI) and [some ordinal derivative of the
ambient dimension function is empty](hyp:hex), then [both the Pedersen length and
the Pedersen rank of the quotient are bounded by those of the ambient algebra](goal). -/
lemma pedersen_quotient_global_bounds_of_exhaustion (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A))
    (hex : ∃ α : Ordinal.{u + 1}, weightDerivative (dimensionWeight A) α = ∅) :
    pedersenLength (ClosedIdealQuotient I hI) ≤ pedersenLength A ∧
      pedersenRank (ClosedIdealQuotient I hI) ≤ pedersenRank A := by
  let f : Spectrum (ClosedIdealQuotient I hI) → Spectrum A := quotientDualMap I hI
  have hf : Continuous f := quotientDualMap_continuous I hI
  have hw : dimensionWeight (ClosedIdealQuotient I hI) = dimensionWeight A ∘ f := by
    funext t
    exact (representationDimension_quotientDualHomeomorph I hI t).symm
  change spaceLength _ ≤ spaceLength _ ∧ spaceRank _ ≤ spaceRank _
  rw [hw]
  exact global_invariants_continuous_pullback_le (dimensionWeight A) f hf hex

-- @node: elementWeight_invariants_of_strictlyPositive
/-- If [an algebra element is strictly positive](hyp:hh), then [the rank and length
of its representation weight equal the Pedersen rank and length of the algebra,
respectively](goal). -/
lemma elementWeight_invariants_of_strictlyPositive {h : A} (hh : IsStrictlyPositiveCStar h) :
    elementWeightRank h = pedersenRank A ∧ elementWeightLength h = pedersenLength A := by
  have hw := elementWeight_eq_dimensionWeight_of_strictlyPositive hh
  constructor
  · exact congrArg spaceRank hw
  · exact congrArg spaceLength hw

end Papers.LiminaryCharacterization20261113
