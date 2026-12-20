module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.CosetPointclasses
public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishRefinement

/-!
# Actual Borel reductions give genuine potential pointclasses

After choosing a Polish realization of the original standard Borel space, a genuine Borel
reduction to a relation in Sigma, Pi or D(Pi) yields potential membership as defined using a
Polish topology on the SAME underlying space with the SAME Borel structure. This is the
nontrivial direction of source609--620 for the actual classes implemented here.
The relation need not be a coset relation; no group assumptions or source axioms are used.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.PotentialComplexity

open Set

universe u v

variable {X : Type u} {Y : Type v} [tX : TopologicalSpace X] [polishX : PolishSpace X]
  [tY : TopologicalSpace Y] [polishY : PolishSpace Y]

/-- Continuous product pullback after an actual same-Borel Polish refinement. -/
-- @node: helper:potential-sigma-from-borel-reduction
theorem sigma_of_measurable_reduction (α : Ordinal.{0}) (R : Set (X × X))
    (S : Set (Y × Y)) (hS : BorelHierarchy.IsSigma (Y × Y) α S) (f : X → Y)
    (hf : @Measurable X Y (@borel X tX) (@borel Y tY) f)
    (hRed : ∀ x y, (x, y) ∈ R ↔ (f x, f y) ∈ S) : Sigma α R := by
  let : MeasurableSpace X := borel X
  let : MeasurableSpace Y := borel Y
  let : BorelSpace X := ⟨rfl⟩
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨t', _, hPolish, hBorel, hContinuous⟩ :=
    exists_polish_refinement_making_measurable_continuous hf
  refine ⟨t', hPolish, hBorel, ?_⟩
  have he : (Prod.map f f) ⁻¹' S = R := by
    ext p
    exact (hRed p.1 p.2).symm
  have hPull := @BorelHierarchy.IsSigma.preimage (X × X) (Y × Y)
    (@instTopologicalSpaceProd X X t' t') (@instTopologicalSpaceProd Y Y tY tY)
    α S hS (Prod.map f f) (hContinuous.prodMap hContinuous)
  simpa only [he] using hPull

/-- The same genuine refinement and pullback argument for the multiplicative class. -/
-- @node: helper:potential-pi-from-borel-reduction
theorem pi_of_measurable_reduction (α : Ordinal.{0}) (R : Set (X × X))
    (S : Set (Y × Y)) (hS : BorelHierarchy.IsPi (Y × Y) α S) (f : X → Y)
    (hf : @Measurable X Y (@borel X tX) (@borel Y tY) f)
    (hRed : ∀ x y, (x, y) ∈ R ↔ (f x, f y) ∈ S) : Pi α R := by
  let : MeasurableSpace X := borel X
  let : MeasurableSpace Y := borel Y
  let : BorelSpace X := ⟨rfl⟩
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨t', _, hPolish, hBorel, hContinuous⟩ :=
    exists_polish_refinement_making_measurable_continuous hf
  refine ⟨t', hPolish, hBorel, ?_⟩
  have he : (Prod.map f f) ⁻¹' S = R := by
    ext p
    exact (hRed p.1 p.2).symm
  have hPull := @BorelHierarchy.IsPi.preimage (X × X) (Y × Y)
    (@instTopologicalSpaceProd X X t' t') (@instTopologicalSpaceProd Y Y tY tY)
    α S hS (Prod.map f f) (hContinuous.prodMap hContinuous)
  simpa only [he] using hPull

/-- The same actual product pullback for the first difference class. -/
-- @node: helper:potential-difference-from-borel-reduction
theorem differencePi_of_measurable_reduction (α : Ordinal.{0}) (R : Set (X × X))
    (S : Set (Y × Y)) (hS : BorelHierarchy.IsDifferencePi (Y × Y) α S) (f : X → Y)
    (hf : @Measurable X Y (@borel X tX) (@borel Y tY) f)
    (hRed : ∀ x y, (x, y) ∈ R ↔ (f x, f y) ∈ S) : DifferencePi α R := by
  let : MeasurableSpace X := borel X
  let : MeasurableSpace Y := borel Y
  let : BorelSpace X := ⟨rfl⟩
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨t', _, hPolish, hBorel, hContinuous⟩ :=
    exists_polish_refinement_making_measurable_continuous hf
  refine ⟨t', hPolish, hBorel, ?_⟩
  have he : (Prod.map f f) ⁻¹' S = R := by
    ext p
    exact (hRed p.1 p.2).symm
  have hPull := @BorelHierarchy.IsDifferencePi.preimage (X × X) (Y × Y)
    (@instTopologicalSpaceProd X X t' t') (@instTopologicalSpaceProd Y Y tY tY)
    α S hS (Prod.map f f) (hContinuous.prodMap hContinuous)
  simpa only [he] using hPull

#check sigma_of_measurable_reduction
#check pi_of_measurable_reduction
#check differencePi_of_measurable_reduction
#print axioms sigma_of_measurable_reduction
#print axioms pi_of_measurable_reduction
#print axioms differencePi_of_measurable_reduction

end Papers.ComplexityPolishSubgroups20261115.PotentialComplexity
