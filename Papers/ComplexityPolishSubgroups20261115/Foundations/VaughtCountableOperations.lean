module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtTransforms
public import Mathlib.Topology.GDelta.Basic

/-!
# Countable algebra of the actual Vaught transforms

These are local proofs of the countable clauses needed in the manuscript's
relativization argument. They use the actual action sections and Mathlib's
countable-union theorem for meagre sets, with no additional mathematical axiom.
The parameter U may be arbitrary; openness is needed only when interpreting
the star section as comeagreness in the relative topology of U.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.VaughtTransforms

open Set

universe u v w

variable {G : Type u} {X : Type v} {ι : Type w}
    [TopologicalSpace G] [SMul G X]

/-- The comeagre-section transform commutes with countable intersections. -/
theorem star_iInter [Countable ι] (U : Set G) (A : ι → Set X) :
    star U (⋂ i, A i) = ⋂ i, star U (A i) := by
  classical
  ext x
  constructor
  · intro hx
    refine mem_iInter.mpr fun i ↦ ?_
    change IsMeagre {g : G | g ∈ U ∧ g • x ∉ A i}
    change IsMeagre {g : G | g ∈ U ∧ g • x ∉ ⋂ j, A j} at hx
    have hs : {g : G | g ∈ U ∧ g • x ∉ A i} ⊆
        {g : G | g ∈ U ∧ g • x ∉ ⋂ j, A j} :=
      fun g hg ↦ ⟨hg.1, fun ha ↦ hg.2 (mem_iInter.mp ha i)⟩
    exact IsMeagre.mono hs hx
  · intro hx
    change IsMeagre {g : G | g ∈ U ∧ g • x ∉ ⋂ i, A i}
    have hu : {g : G | g ∈ U ∧ g • x ∉ ⋂ i, A i} =
        ⋃ i, {g : G | g ∈ U ∧ g • x ∉ A i} := by
      ext g
      simp only [mem_ofPred_eq, mem_iInter, not_forall, mem_iUnion]
      constructor
      · rintro ⟨hg, i, hi⟩
        exact ⟨i, hg, hi⟩
      · rintro ⟨i, hg, hi⟩
        exact ⟨hg, i, hi⟩
    rw [hu]
    exact isMeagre_iUnion fun i ↦ mem_iInter.mp hx i

/-- The nonmeagre-section transform commutes with countable unions. -/
theorem delta_iUnion [Countable ι] (U : Set G) (A : ι → Set X) :
    delta U (⋃ i, A i) = ⋃ i, delta U (A i) := by
  classical
  ext x
  rw [mem_iUnion]
  change (¬IsMeagre {g : G | g ∈ U ∧ g • x ∈ ⋃ i, A i}) ↔
    ∃ i, x ∈ delta U (A i)
  constructor
  · intro hx
    by_contra h
    apply hx
    have hu : {g : G | g ∈ U ∧ g • x ∈ ⋃ i, A i} =
        ⋃ i, {g : G | g ∈ U ∧ g • x ∈ A i} := by
      ext g
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨hg, i, hi⟩
        exact ⟨i, hg, hi⟩
      · rintro ⟨i, hg, hi⟩
        exact ⟨hg, i, hi⟩
    rw [hu]
    apply isMeagre_iUnion
    intro i
    by_contra hi
    exact h ⟨i, hi⟩
  · rintro ⟨i, hi⟩ hx
    have hs : {g : G | g ∈ U ∧ g • x ∈ A i} ⊆
        {g : G | g ∈ U ∧ g • x ∈ ⋃ j, A j} :=
      fun g hg ↦ ⟨hg.1, mem_iUnion.mpr ⟨i, hg.2⟩⟩
    exact hi (IsMeagre.mono hs hx)

theorem delta_empty_parameter (A : Set X) : delta (∅ : Set G) A = ∅ := by
  ext x
  simp only [delta, mem_ofPred_eq, mem_empty_iff_false, false_and]
  exact ⟨fun h ↦ h IsMeagre.empty, False.elim⟩

theorem star_empty_parameter (A : Set X) : star (∅ : Set G) A = univ := by
  ext x
  simp only [star, mem_ofPred_eq, mem_empty_iff_false, false_and, mem_univ]
  exact iff_true_intro IsMeagre.empty

#check @star_iInter
#check @delta_iUnion
#print axioms star_iInter
#print axioms delta_iUnion
#print axioms delta_empty_parameter
#print axioms star_empty_parameter

end Papers.ComplexityPolishSubgroups20261115.VaughtTransforms
