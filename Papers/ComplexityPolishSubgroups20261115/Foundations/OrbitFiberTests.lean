module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelFiberSeparation
public import Papers.ComplexityPolishSubgroups20261115.Foundations.CategoryQuantifier

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set

section
variable {H X Y : Type*} [Group H] [TopologicalSpace H] [MulAction H X]

/-- The category test for a section, based at a representative of its orbit. -/
def orbitSectionMeagre (H : Type*) [Group H] [TopologicalSpace H] [MulAction H X]
    (R : Set (Y × X)) : Set (Y × X) :=
  {p | IsMeagre {g : H | (p.1, g • p.2) ∈ R}}

theorem orbitSectionMeagre_smul [IsTopologicalGroup H] (R : Set (Y × X)) (y : Y) (x : X) (g : H) :
    (y, g • x) ∈ orbitSectionMeagre H R ↔ (y, x) ∈ orbitSectionMeagre H R := by
  change IsMeagre {h : H | (y, h • (g • x)) ∈ R} ↔ IsMeagre {h : H | (y, h • x) ∈ R}
  have hEq : (Homeomorph.mulRight g) ⁻¹' {h : H | (y, h • x) ∈ R} =
      {h : H | (y, h • (g • x)) ∈ R} := by
    ext h
    simp only [mem_preimage, Homeomorph.coe_mulRight, mem_ofPred_eq, mul_smul]
  rw [← hEq]
  exact isMeagre_preimage_homeomorph_iff (Homeomorph.mulRight g) _

variable [TopologicalSpace X] [TopologicalSpace Y] [ContinuousSMul H X]
  [MeasurableSpace H] [BorelSpace H] [BaireSpace H] [SecondCountableTopology H]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology X]

theorem measurableSet_orbitSectionMeagre {R : Set (Y × X)} (hR : MeasurableSet R) :
    MeasurableSet (orbitSectionMeagre H R) := by
  let actionMap : (Y × X) × H → Y × X := fun p ↦ (p.1.1, p.2 • p.1.2)
  have hCont : Continuous actionMap :=
    (continuous_fst.fst).prodMk (continuous_snd.smul continuous_fst.snd)
  exact CategoryQuantifier.measurableSet_meagre_section (hR.preimage hCont.measurable)

omit [SecondCountableTopology X] in

/-- A Borel reduction turns the orbit-category test into a Borel test on the target
on the saturation of its image. The section parameter is kept fixed. -/
theorem exists_measurableSet_orbitFiberTest [PolishSpace X] [PolishSpace Y] [IsTopologicalGroup H]
    (F : Setoid Y) (hF : MeasurableSet {p : Y × Y | F.r p.1 p.2})
    (f : X → Y) (hf : Measurable f)
    (hReduce : ∀ x x', (∃ g : H, g • x = x') ↔ F.r (f x) (f x'))
    {R : Set (Y × X)} (hR : MeasurableSet R) :
    ∃ C : Set Y, MeasurableSet C ∧ ∀ ⦃y : Y⦄ ⦃x : X⦄, F.r (f x) y →
      (y ∈ C ↔ IsMeagre {g : H | (y, g • x) ∈ R}) := by
  let P : Set (Y × X) := {p | F.r (f p.2) p.1}
  have hP : MeasurableSet P := hF.preimage ((hf.comp measurable_snd).prodMk measurable_fst)
  apply exists_measurableSet_fiber_test hP (measurableSet_orbitSectionMeagre (H := H) hR)
  intro y x x' hx hx'
  obtain ⟨g, hg⟩ := (hReduce x x').mpr (F.iseqv.trans hx (F.iseqv.symm hx'))
  rw [← hg]
  exact (orbitSectionMeagre_smul R y x g).symm

end
end Papers.ComplexityPolishSubgroups20261115
