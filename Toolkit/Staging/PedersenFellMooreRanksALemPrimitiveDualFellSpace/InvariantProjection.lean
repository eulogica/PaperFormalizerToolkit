module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.Representation

/-!
# Reducing subspaces of star representations

The orthogonal complement of an invariant subspace is invariant, and the orthogonal
projection onto a closed invariant subspace commutes with the representation.
-/

public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

/-- In [a Hilbert-space representation of a complex C*-algebra](hyp:A,hA,π), if
[a complex linear subspace is invariant under every represented operator](hyp:K,hK),
[its orthogonal complement is also invariant under every represented operator](goal). -/
theorem HilbertRepresentation.orthogonal_invariant {A : Type u}
    [hA : NonUnitalCStarAlgebra A] (π : HilbertRepresentation A) (K : Submodule ℂ π.H)
    (hK : ∀ (a : A) (x : π.H), x ∈ K → π.hom a x ∈ K) :
    ∀ (a : A) (x : π.H), x ∈ Kᗮ → π.hom a x ∈ Kᗮ := by
  intro a x hx y hy
  rw [← (π.hom a).adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star]
  exact hx _ (hK (star a) y hy)

/-- In [a Hilbert-space representation of a complex C*-algebra](hyp:A,hA,π), let
[a complex linear subspace admitting an orthogonal projection](hyp:K,hproj)
[be invariant under every represented operator](hyp:hK). For [an algebra element](hyp:a)
and [a vector](hyp:x), [projecting after applying the represented operator gives the same
result as applying that operator after projecting](goal). -/
theorem HilbertRepresentation.starProjection_commutes {A : Type u}
    [hA : NonUnitalCStarAlgebra A] (π : HilbertRepresentation A) (K : Submodule ℂ π.H)
    [hproj : K.HasOrthogonalProjection]
    (hK : ∀ (a : A) (x : π.H), x ∈ K → π.hom a x ∈ K) (a : A) (x : π.H) :
    K.starProjection (π.hom a x) = π.hom a (K.starProjection x) := by
  apply K.eq_starProjection_of_mem_orthogonal
  · exact hK a _ (K.starProjection_apply_mem x)
  · rw [← map_sub]
    exact π.orthogonal_invariant K hK a _ (K.sub_starProjection_mem_orthogonal x)

/-- In [a Hilbert-space representation of a complex C*-algebra](hyp:A,hA,π), let
[a closed complex linear subspace](hyp:V) [be invariant under every represented
operator](hyp:hV). If [it contains a vector](hyp:v,hv) [whose orbit has dense complex
linear span](hyp:hcyclic), then [the subspace is the whole representation space](goal). -/
theorem HilbertRepresentation.eq_top_of_mem_cyclicVector {A : Type u}
    [hA : NonUnitalCStarAlgebra A] (π : HilbertRepresentation A) (V : ClosedSubmodule ℂ π.H)
    (hV : ∀ (a : A) (x : π.H), x ∈ V → π.hom a x ∈ V)
    (v : π.H) (hv : v ∈ V)
    (hcyclic : Dense
      (Submodule.span ℂ (Set.range (fun a : A ↦ π.hom a v)) : Set π.H)) : V = ⊤ := by
  apply top_unique
  intro x _
  have hs : Submodule.span ℂ (Set.range (fun a : A ↦ π.hom a v)) ≤ V.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact hV a v hv
  exact closure_minimal hs V.isClosed (hcyclic x)

end Toolkit.Tricks.Analysis.Normed
