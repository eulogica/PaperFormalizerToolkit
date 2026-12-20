module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BaireMeasurableMap
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Bases

/-!
# The comeagre continuity restriction, proved from the property of Baire

This implements the Baire-domain conclusion of Kechris 8.38, used in Proposition 3.4.
Each basis preimage agrees with an open set on a residual set. Countably many such
agreements hold on one dense G-delta, on which the actual map is continuous.
No additional mathematical axiom is introduced.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology TopologicalSpace

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  [BaireSpace X] [SecondCountableTopology Y]

/-- A Baire-measurable map to a second-countable space is continuous on an actual dense
G-delta subset of its Baire domain. This is proved here, not taken as a literature axiom. -/
-- @node: helper:baire-map-continuous-dense-gdelta
theorem BaireMeasurableMap.exists_dense_isGδ_continuousOn {f : X → Y}
    (hf : BaireMeasurableMap f) :
    ∃ C : Set X, IsGδ C ∧ Dense C ∧ ContinuousOn f C := by
  classical
  obtain ⟨b, hb⟩ := exists_seq_basis Y
  have hBaire (n : ℕ) : BaireMeasurableSet (f ⁻¹' b n) :=
    hf (b n) (hb.isOpen (mem_range_self n))
  choose U hU heq using fun n ↦ (hBaire n).residualEq_isOpen
  have hAll : ∀ᶠ x in residual X, ∀ n, f x ∈ b n ↔ x ∈ U n :=
    eventually_countable_forall.mpr fun n ↦ (heq n).mem_iff
  obtain ⟨C, hCG, hCD, hC⟩ := eventually_residual.mp hAll
  refine ⟨C, hCG, hCD, hb.continuousOn_iff.mpr ?_⟩
  rintro V ⟨n, rfl⟩
  refine ⟨U n, hU n, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hCx⟩
    exact ⟨(hC x hCx n).mp hx, hCx⟩
  · rintro ⟨hx, hCx⟩
    exact ⟨(hC x hCx n).mpr hx, hCx⟩

/-- The precise Borel-map consumer needed for the Borel reduction in source Proposition 3.4. -/
-- @node: helper:borel-map-continuous-dense-gdelta
theorem exists_dense_isGδ_continuousOn_of_measurable
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {f : X → Y} (hf : Measurable f) :
    ∃ C : Set X, IsGδ C ∧ Dense C ∧ ContinuousOn f C :=
  (baireMeasurableMap_of_measurable hf).exists_dense_isGδ_continuousOn

#check BaireMeasurableMap.exists_dense_isGδ_continuousOn
#check exists_dense_isGδ_continuousOn_of_measurable
#print axioms BaireMeasurableMap.exists_dense_isGδ_continuousOn
#print axioms exists_dense_isGδ_continuousOn_of_measurable

end Papers.ComplexityPolishSubgroups20261115
