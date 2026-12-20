module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.DiagonalIntersection
public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishRange
public import Papers.ComplexityPolishSubgroups20261115.Foundations.Nonarchimedean

/-!
# Intersections of continuous injective Polish-group images

This combines the actual diagonal group and transported range topology. It establishes the
intersection assertion in the continuous-injective-range representation, including the
non-Archimedean conclusion. Applying it to the compatible-Borel-topology definition still
needs the separate continuity theorem for the intrinsic subgroup inclusions.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Function TopologicalSpace Topology

section Intersection

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    {X : ℕ → Type*} [∀ n, Group (X n)] [∀ n, TopologicalSpace (X n)]
    [∀ n, IsTopologicalGroup (X n)] [∀ n, PolishSpace (X n)]

/-- The actual intersection range, with its intrinsic Polish group topology. -/
noncomputable def intersectionOfInjectiveHoms (f : ∀ n, X n →* G)
    (hf : ∀ n, Continuous (f n)) (hi : ∀ n, Injective (f n)) : PolishSubgroup G := by
  let : PolishSpace (compatibleFamilies f) := compatibleFamilies_polishSpace f hf
  exact PolishSubgroup.ofContinuousInjectiveHom (commonValueHom f)
    (commonValueHom_continuous f hf) (commonValueHom_injective f hi)

/-- Its subgroup is precisely the intersection, rather than an abstract isomorphic surrogate. -/
theorem intersectionOfInjectiveHoms_subgroup (f : ∀ n, X n →* G)
    (hf : ∀ n, Continuous (f n)) (hi : ∀ n, Injective (f n)) :
    (intersectionOfInjectiveHoms f hf hi).subgroup = ⨅ n, (f n).range := by
  change (commonValueHom f).range = ⨅ n, (f n).range
  exact commonValueHom_range f

end Intersection

section Nonarchimedean

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    {X : ℕ → Type*} [∀ n, Group (X n)] [∀ n, TopologicalSpace (X n)]
    [∀ n, NonarchimedeanGroup (X n)] [∀ n, PolishSpace (X n)]

/-- If the original intrinsic groups are non-Archimedean, so is this exact intersection with
the diagonal/range topology used by the construction. -/
theorem intersectionOfInjectiveHoms_nonarchimedean
    (f : ∀ n, X n →* G) (hf : ∀ n, Continuous (f n)) (hi : ∀ n, Injective (f n)) :
    @NonarchimedeanGroup (intersectionOfInjectiveHoms f hf hi).subgroup
      (intersectionOfInjectiveHoms f hf hi).subgroup.toGroup
      (intersectionOfInjectiveHoms f hf hi).topology := by
  let : NonarchimedeanGroup (∀ n, X n) := nonarchimedean_pi
  let : NonarchimedeanGroup (compatibleFamilies f) := nonarchimedean_subgroup _
  let e := MonoidHom.ofInjective (commonValueHom_injective f hi)
  let t : TopologicalSpace (commonValueHom f).range := induced e.symm inferInstance
  have hn : @NonarchimedeanGroup (commonValueHom f).range
      (commonValueHom f).range.toGroup t := by
    let : TopologicalSpace (commonValueHom f).range := t
    exact nonarchimedean_of_isInducing e.symm.toMonoidHom (IsInducing.induced _)
  exact hn

end Nonarchimedean

#check intersectionOfInjectiveHoms
#print axioms intersectionOfInjectiveHoms
#print axioms intersectionOfInjectiveHoms_subgroup
#print axioms intersectionOfInjectiveHoms_nonarchimedean

end Papers.ComplexityPolishSubgroups20261115
