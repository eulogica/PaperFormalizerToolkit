module

public import Papers.DixmierSpectra260926319v2.Certificate.IdealisticQuotient
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.GDelta.Basic
public import Toolkit.Foundations.Topology.CategoryQuantifier

/-!
# Idealisticity of Borel Polish group actions

The ideal on an orbit class is defined by pulling a subset of the class back to
the acting group and testing meagreness there. The category-quantifier
theorem supplies the Borel section test; the ideal properties themselves are
proved directly from the action and invariance of meagreness under translations.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

/-!
## Category quantifiers

Theorem 16.1 is stated for a measurable parameter space, a Polish space, and
a set measurable in the product with the Borel sigma-algebra of the Polish
space. The toolkit proves it in `Toolkit.Foundations.Topology.CategoryQuantifier`.
The meager-section version is derived by applying the co-meager-section
statement to the complement.
-/

/--
Kechris, *Classical Descriptive Set Theory* (1995), Theorem 16.1
(Montgomery--Novikov category quantifier), the whole-space co-meager-section
case, printed p. 94. The theorem is stated for arbitrary measurable parameter
spaces and measurable subsets of the product with a Polish space.
-/
theorem kechris1995_theorem_16_1_comeager_sections
    {P G : Type*} [MeasurableSpace P] [TopologicalSpace G] [MeasurableSpace G]
    [PolishSpace G] [BorelSpace G]
    (A : Set (P × G)) (hA : MeasurableSet A) :
    MeasurableSet {p : P | {g : G | (p, g) ∈ A} ∈ residual G} :=
  Toolkit.Foundations.Topology.measurableSet_section_mem_residual hA

/-- The meager-section test follows from the co-meager-section case by complement. -/
theorem measurableSet_meagre_sections
    {P G : Type*} [MeasurableSpace P] [TopologicalSpace G] [MeasurableSpace G]
    [PolishSpace G] [BorelSpace G]
    (A : Set (P × G)) (hA : MeasurableSet A) :
    MeasurableSet {p : P | IsMeagre {g : G | (p, g) ∈ A}} := by
  have hComplement : MeasurableSet Aᶜ := hA.compl
  have hComeager := kechris1995_theorem_16_1_comeager_sections Aᶜ hComplement
  have hSectionComplement (p : P) :
      {g : G | (p, g) ∈ Aᶜ} = ({g : G | (p, g) ∈ A})ᶜ := by
    ext g
    simp
  have hSet : {p : P | IsMeagre {g : G | (p, g) ∈ A}} =
      {p : P | {g : G | (p, g) ∈ Aᶜ} ∈ residual G} := by
    ext p
    simp only [Set.mem_setOf_eq, IsMeagre]
    rw [hSectionComplement p]
  rw [hSet]
  exact hComeager

/-!
## The orbit ideal
-/

section OrbitIdeal

variable {G X : Type*} [Group G] [MulAction G X]
  [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- A homeomorphism pulls a set back to a meager set exactly when the set is meager. -/
private theorem isMeagre_preimage_homeomorph_iff (e : G ≃ₜ G) (A : Set G) :
    IsMeagre (e ⁻¹' A) ↔ IsMeagre A := by
  constructor
  · intro hA
    have h := IsMeagre.preimage_of_isOpenMap e.symm.continuous e.symm.isOpenMap hA
    have hPreimage : e.symm ⁻¹' (e ⁻¹' A) = A := by
      ext g
      simp
    simpa only [hPreimage] using h
  · intro hA
    exact IsMeagre.preimage_of_isOpenMap e.continuous e.isOpenMap hA

/-- The meager-preimage ideal attached to an orbit equivalence relation. -/
def orbitClassIdealFamily (E : Setoid X)
    (hOrbit : ∀ x y, E.r x y ↔ ∃ g : G, g • x = y) : ClassIdealFamily E where
  small x A := IsMeagre {g : G | g • x ∈ A}
  empty_small x := by
    change IsMeagre (∅ : Set G)
    exact IsMeagre.empty
  small_mono := by
    intro x A B hAB hB
    apply IsMeagre.mono (s := {g : G | g • x ∈ B})
    · intro g hg
      exact hAB hg
    · exact hB
  small_iUnion x A hA := by
    have hPreimage : {g : G | g • x ∈ ⋃ n, A n} = ⋃ n, {g : G | g • x ∈ A n} := by
      ext g
      simp
    rw [hPreimage]
    exact isMeagre_iUnion hA
  class_invariant := by
    intro x y hxy A
    obtain ⟨a, ha⟩ := (hOrbit x y).1 hxy
    have hTranslate : {k : G | k • y ∈ A} =
        (Homeomorph.mulRight a) ⁻¹' {k : G | k • x ∈ A} := by
      ext k
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Homeomorph.coe_mulRight]
      rw [← ha, smul_smul]
    rw [hTranslate]
    exact (isMeagre_preimage_homeomorph_iff (Homeomorph.mulRight a)
      {k : G | k • x ∈ A}).symm
  class_proper x := by
    have hClass : {g : G | g • x ∈ {y : X | E.r x y}} = Set.univ := by
      ext g
      constructor
      · intro _
        trivial
      · intro _
        exact (hOrbit x (g • x)).2 ⟨g, rfl⟩
    intro hSmall
    have hAll : IsMeagre (Set.univ : Set G) := by
      rw [← hClass]
      exact hSmall
    exact not_isMeagre_of_isOpen isOpen_univ ⟨1, Set.mem_univ _⟩ hAll
  class_trace x A := by
    have hTrace : {g : G | g • x ∈ A ∩ {y | E.r x y}} =
        {g : G | g • x ∈ A} := by
      ext g
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      constructor
      · exact And.left
      · intro hg
        exact ⟨hg, (hOrbit x (g • x)).2 ⟨g, rfl⟩⟩
    change IsMeagre {g : G | g • x ∈ A ∩ {y | E.r x y}} ↔
      IsMeagre {g : G | g • x ∈ A}
    rw [hTrace]

end OrbitIdeal

/-!
## Ordinary and strong idealisticity
-/

section Idealistic

universe u v

variable {G : Type*} {X : Type u}
  [Group G] [MulAction G X]
  [MeasurableSpace G] [TopologicalSpace G] [BorelSpace G] [PolishSpace G]
  [IsTopologicalGroup G] [MeasurableSpace X]

/--
A Borel action of a Polish topological group is idealistic for its orbit relation.
The action is assumed jointly measurable; no continuity of the action on `X`
is required.
-/
theorem idealistic_of_measurable_orbit_action
    (hAction : Measurable (fun p : G × X => p.1 • p.2))
    (E : Setoid X) (hOrbit : ∀ x y, E.r x y ↔ ∃ g : G, g • x = y) :
    Idealistic E := by
  refine ⟨orbitClassIdealFamily E hOrbit, fun R hR => ?_⟩
  let actionGraph : X × G → X × X := fun p => (p.1, p.2 • p.1)
  have hActionGraph : Measurable actionGraph := by
    apply measurable_fst.prodMk
    exact hAction.comp (measurable_snd.prodMk measurable_fst)
  let A : Set (X × G) := actionGraph ⁻¹' R
  have hA : MeasurableSet A := hR.preimage hActionGraph
  have hSections := measurableSet_meagre_sections A hA
  have hSections' :
      {x : X | IsMeagre {g : G | (x, g • x) ∈ R}} =
        {x : X | (orbitClassIdealFamily E hOrbit).small x {y | (x, y) ∈ R}} := by
    ext x
    rfl
  rw [← hSections']
  exact hSections

/--
The same orbit ideal witnesses strong idealisticity, uniformly over every
standard Borel parameter space. The parameter space needs no chosen topology:
Kechris's category quantifier accepts an arbitrary measurable parameter.
-/
theorem stronglyIdealistic_of_measurable_orbit_action
    (hAction : Measurable (fun p : G × X => p.1 • p.2))
    (E : Setoid X) (hOrbit : ∀ x y, E.r x y ↔ ∃ g : G, g • x = y) :
    StronglyIdealistic.{u, v} E := by
  refine ⟨orbitClassIdealFamily E hOrbit, ?_⟩
  intro Z mZ hZ R hR
  let parameterizedActionGraph : (X × Z) × G → (X × Z) × X :=
    fun p => (p.1, p.2 • p.1.1)
  have hActionGraph : Measurable parameterizedActionGraph := by
    apply measurable_fst.prodMk
    exact hAction.comp
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  let A' : Set ((X × Z) × G) := parameterizedActionGraph ⁻¹' R
  have hA' : MeasurableSet A' := hR.preimage hActionGraph
  have hSections := measurableSet_meagre_sections A' hA'
  have hSections' :
      {p : X × Z | IsMeagre {g : G | (p, g • p.1) ∈ R}} =
        {p : X × Z |
          (orbitClassIdealFamily E hOrbit).small p.1 {y | (p, y) ∈ R}} := by
    ext p
    rfl
  rw [← hSections']
  exact hSections

end Idealistic

end Papers.DixmierSpectra260926319v2.Certificate

end
