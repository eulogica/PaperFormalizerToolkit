module
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Haar normalization in split coordinates

Transported product Haar measure is left invariant by the supplied, independently checked
coordinate translations. Haar uniqueness gives its exact positive scalar relative to the
chosen Haar measure. The scalar is absorbed into the kernel measure, rather than discarded.
-/

@[expose] public section

noncomputable section
namespace Papers.PedersenFellMooreRanks
open MeasureTheory Measure
open scoped NNReal ENNReal
variable {N K G : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
  [LocallyCompactSpace N] [T2Space N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  [T2Space K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space N] [SecondCountableTopology N] [T2Space K] [T2Space G] in
/-- Given [a continuous coordinate bijection from the product of two groups to a third
group, with continuous inverse](hyp:e), suppose [every left translation in the third group,
expressed in these coordinates, preserves the product of the chosen Haar measures](hyp:hleft).
Then [there is a strictly positive real scaling factor for the first Haar measure such
that the coordinate bijection carries the resulting product measure exactly to the chosen
Haar measure on the third group](goal). -/
lemma haarProduct_coordinates_normalization (e : N × K ≃ₜ G)
    (hleft : ∀ g : G, MeasurePreserving (fun x : N × K ↦ e.symm (g * e x))
      ((haar (G := N)).prod (haar (G := K))) ((haar (G := N)).prod (haar (G := K)))) :
    ∃ c : ℝ≥0, 0 < c ∧ MeasurePreserving e
      ((c • haar (G := N)).prod (haar (G := K))) (haar (G := G)) := by
  let μ := (haar (G := N)).prod (haar (G := K))
  let ν : Measure G := μ.map e
  have hfinite : IsFiniteMeasureOnCompacts ν := IsFiniteMeasureOnCompacts.map μ e
  let := hfinite
  have hopen : IsOpenPosMeasure ν := e.continuous.isOpenPosMeasure_map e.surjective
  let := hopen
  have hinv : IsMulLeftInvariant ν := by
    constructor
    intro g
    have he : MeasurePreserving e μ ν := ⟨e.measurable, rfl⟩
    have hc := he.comp (hleft g)
    have heq : e ∘ (fun x : N × K ↦ e.symm (g*e x)) = (fun y : G ↦ g*y) ∘ e := by
      funext x
      exact e.apply_symm_apply _
    change (μ.map e).map (g * ·) = μ.map e
    rw [Measure.map_map (by fun_prop) e.measurable]
    rw [← heq]
    exact hc.map_eq
  let := hinv
  let : IsHaarMeasure ν := { }
  let c := haarScalarFactor (haar (G := G)) ν
  have hc : 0 < c := haarScalarFactor_pos_of_isHaarMeasure _ _
  refine ⟨c, hc, e.measurable, ?_⟩
  rw [Measure.prod_smul_left, Measure.map_smul]
  exact (isMulLeftInvariant_eq_smul (haar (G := G)) ν).symm

end Papers.PedersenFellMooreRanks
