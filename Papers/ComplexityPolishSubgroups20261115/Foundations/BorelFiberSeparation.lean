module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set MeasureTheory

variable {Y X : Type*} [TopologicalSpace Y] [PolishSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace X] [StandardBorelSpace X]

/-- A Borel test on a Borel relation, constant on its fibers, descends to a Borel test
on the ambient parameter space. The assertion concerns parameters in the projection
and does not assume that the projection is Borel. -/
theorem exists_measurableSet_fiber_test {P A : Set (Y × X)}
    (hP : MeasurableSet P) (hA : MeasurableSet A)
    (hFiber : ∀ ⦃y : Y⦄ ⦃x x' : X⦄, (y, x) ∈ P → (y, x') ∈ P →
      ((y, x) ∈ A ↔ (y, x') ∈ A)) :
    ∃ C : Set Y, MeasurableSet C ∧ ∀ ⦃y : Y⦄ ⦃x : X⦄, (y, x) ∈ P →
      (y ∈ C ↔ (y, x) ∈ A) := by
  let S := Prod.fst '' (P ∩ A)
  let T := Prod.fst '' (P \ A)
  have hS : AnalyticSet S := (hP.inter hA).analyticSet_image measurable_fst
  have hT : AnalyticSet T := (hP.diff hA).analyticSet_image measurable_fst
  have hST : Disjoint S T := by
    refine disjoint_left.mpr ?_
    rintro y ⟨⟨_, x⟩, ⟨hxP, hxA⟩, rfl⟩ ⟨⟨_, x'⟩, ⟨hx'P, hx'A⟩, he⟩
    change _ = _ at he
    subst he
    exact hx'A ((hFiber hxP hx'P).mp hxA)
  obtain ⟨C, hSC, hTC, hC⟩ := hS.measurablySeparable hT hST
  refine ⟨C, hC, fun {y x} hyx ↦ ⟨?_, fun h ↦ hSC ⟨(y, x), ⟨hyx, h⟩, rfl⟩⟩⟩
  intro hyC
  by_contra h
  exact disjoint_left.mp hTC ⟨(y, x), ⟨hyx, h⟩, rfl⟩ hyC

end Papers.ComplexityPolishSubgroups20261115
