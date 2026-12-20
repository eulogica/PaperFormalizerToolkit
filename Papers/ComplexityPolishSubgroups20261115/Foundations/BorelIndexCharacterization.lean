module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.CumulativeOrderMonotonicity
public import Mathlib.Topology.MetricSpace.Polish

/-!
# The actual least-index characterization and transfer to Polish topologies

The metric-space membership/order equivalence follows from the genuinely constructed least
index and the proved cumulative monotonicity. A locally chosen compatible pseudometric then
transfers the theorem to the ORIGINAL topology of a pseudometrizable, hence Polish, space.
No extra metric is a hypothesis of the final Polish-space statements.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.FractionalOrdinal

open Set

universe u

variable {X : Type u}

section PseudoMetric

variable [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Membership in the actual cumulative class is equivalent to the least-index bound. -/
theorem borelIndex_le_iff_cumulative (A : Set X) (hA : MeasurableSet A)
    (ξ : FractionalOrdinal) : borelIndex X A hA ≤ ξ ↔ Cumulative X ξ A := by
  constructor
  · intro hle
    exact cumulative_mono (cumulative_borelIndex X A hA) hle
  · exact borelIndex_le_of_cumulative X A hA

end PseudoMetric

section PseudoMetrizable

variable [t : TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]

/-- The metric chosen by the actual mathlib constructor has exactly the original topology. -/
theorem compatible_pseudoMetric_topology_eq :
    (TopologicalSpace.pseudoMetrizableSpacePseudoMetric X).toUniformSpace.toTopologicalSpace
      = t := by
  with_reducible_and_instances rfl

/-- The abstract-topology cumulative theorem uses a compatible metric only internally. -/
theorem cumulative_mono_of_pseudoMetrizable {ξ η : FractionalOrdinal} {A : Set X}
    (hξ : Cumulative X ξ A) (hle : ξ ≤ η) : Cumulative X η A := by
  let : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  exact cumulative_mono hξ hle

variable [MeasurableSpace X] [BorelSpace X]

/-- The least-index equivalence for the unchanged original pseudometrizable topology. -/
theorem borelIndex_le_iff_cumulative_of_pseudoMetrizable (A : Set X)
    (hA : MeasurableSet A) (ξ : FractionalOrdinal) :
    borelIndex X A hA ≤ ξ ↔ Cumulative X ξ A := by
  constructor
  · intro hle
    exact cumulative_mono_of_pseudoMetrizable (cumulative_borelIndex X A hA) hle
  · exact borelIndex_le_of_cumulative X A hA

end PseudoMetrizable

section Polish

variable [TopologicalSpace X] [PolishSpace X]

/-- The actual cumulative family is increasing on a Polish space, with its given topology. -/
theorem cumulative_mono_polish {ξ η : FractionalOrdinal} {A : Set X}
    (hξ : Cumulative X ξ A) (hle : ξ ≤ η) : Cumulative X η A :=
  cumulative_mono_of_pseudoMetrizable hξ hle

/-- The source pointclass-family monotonicity, as actual inclusion of sets of subsets. -/
theorem cumulative_pointclasses_monotone_polish :
    Monotone (fun ξ : FractionalOrdinal ↦ {A : Set X | Cumulative X ξ A}) := by
  intro ξ η hle A hA
  exact cumulative_mono_polish hA hle

variable [MeasurableSpace X] [BorelSpace X]

/-- Frozen source197–213: the Borel-index bound iff actual cumulative membership. -/
theorem borelIndex_le_iff_cumulative_polish (A : Set X) (hA : MeasurableSet A)
    (ξ : FractionalOrdinal) : borelIndex X A hA ≤ ξ ↔ Cumulative X ξ A := by
  constructor
  · intro hle
    exact cumulative_mono_polish (cumulative_borelIndex X A hA) hle
  · exact borelIndex_le_of_cumulative X A hA

end Polish

#check borelIndex_le_iff_cumulative
set_option pp.explicit true in
#print compatible_pseudoMetric_topology_eq
#check cumulative_mono_polish
#check borelIndex_le_iff_cumulative_polish
#print axioms compatible_pseudoMetric_topology_eq
#print axioms cumulative_mono_polish
#print axioms cumulative_pointclasses_monotone_polish
#print axioms borelIndex_le_iff_cumulative_polish

end Papers.ComplexityPolishSubgroups20261115.FractionalOrdinal
