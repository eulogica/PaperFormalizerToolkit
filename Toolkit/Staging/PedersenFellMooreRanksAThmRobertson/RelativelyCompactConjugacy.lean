module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Elements with relatively compact conjugacy classes

The elements whose conjugacy classes have compact closure form a subgroup of a Hausdorff
topological group. This subgroup is preserved by every homeomorphic group automorphism.
These facts do not require local compactness or any representation-theoretic hypothesis.
-/

@[expose] public section

universe u

open scoped Pointwise

namespace Toolkit.Tricks.Topology

variable {G : Type u} [hGroup : Group G] [hTop : TopologicalSpace G]
  [hG : IsTopologicalGroup G] [hHaus : T2Space G]

/-- In [a Hausdorff topological group](hyp:G,hGroup,hTop,hG,hHaus), if
[one element](hyp:g) has [a conjugacy class with compact closure](hyp:hg) and
[another element](hyp:h) has [the same property](hyp:hh), then
[the conjugacy class of their product also has compact closure](goal). -/
theorem isCompact_closure_conjugacy_mul (g h : G)
    (hg : IsCompact (closure (Set.range (fun x : G ↦ x * g * x⁻¹))))
    (hh : IsCompact (closure (Set.range (fun x : G ↦ x * h * x⁻¹)))) :
    IsCompact (closure (Set.range (fun x : G ↦ x * (g * h) * x⁻¹))) := by
  apply (hg.mul hh).of_isClosed_subset isClosed_closure
  apply (hg.mul hh).isClosed.closure_subset_iff.mpr
  rintro y ⟨x, rfl⟩
  refine ⟨x * g * x⁻¹, subset_closure (Set.mem_range_self x),
    x * h * x⁻¹, subset_closure (Set.mem_range_self x), ?_⟩
  simp [mul_assoc]

/-- In [a Hausdorff topological group](hyp:G,hGroup,hTop,hG,hHaus), if
[an element](hyp:g) has [a conjugacy class with compact closure](hyp:hg), then
[the conjugacy class of its inverse also has compact closure](goal). -/
theorem isCompact_closure_conjugacy_inv (g : G)
    (hg : IsCompact (closure (Set.range (fun x : G ↦ x * g * x⁻¹)))) :
    IsCompact (closure (Set.range (fun x : G ↦ x * g⁻¹ * x⁻¹))) := by
  apply hg.inv.of_isClosed_subset isClosed_closure
  apply hg.inv.isClosed.closure_subset_iff.mpr
  rintro y ⟨x, rfl⟩
  change (x * g⁻¹ * x⁻¹)⁻¹ ∈ closure (Set.range (fun x : G ↦ x * g * x⁻¹))
  simpa [mul_inv_rev, mul_assoc] using subset_closure (Set.mem_range_self x)

/-- For [a Hausdorff topological group](hyp:G,hGroup,hTop,hG,hHaus),
[the subgroup of elements with relatively compact conjugacy classes](goal) consists of
the elements whose conjugacy classes have compact closure in the group. -/
def relativelyCompactConjugacySubgroup (G : Type u) [hGroup : Group G]
    [hTop : TopologicalSpace G] [hG : IsTopologicalGroup G] [hHaus : T2Space G] :
    Subgroup G where
  carrier := {g | IsCompact (closure (Set.range (fun x : G ↦ x * g * x⁻¹)))}
  one_mem' := by simp
  mul_mem' := fun hg hh ↦ isCompact_closure_conjugacy_mul _ _ hg hh
  inv_mem' := fun hg ↦ isCompact_closure_conjugacy_inv _ hg

/-- In [a Hausdorff topological group](hyp:G,hGroup,hTop,hG,hHaus),
[an element](hyp:g) belongs to the subgroup of relatively compact conjugacy classes
[exactly when the closure of its conjugacy class is compact](goal). -/
theorem mem_relativelyCompactConjugacySubgroup_iff (g : G) :
    g ∈ relativelyCompactConjugacySubgroup G ↔
      IsCompact (closure (Set.range (fun x : G ↦ x * g * x⁻¹))) := Iff.rfl

omit hG in
private theorem isCompact_closure_conjugacy_map (e : G ≃ₜ* G) (g : G)
    (hg : IsCompact (closure (Set.range (fun x : G ↦ x * g * x⁻¹)))) :
    IsCompact (closure (Set.range (fun x : G ↦ x * e g * x⁻¹))) := by
  have hImage := hg.image e.continuous_toFun
  apply hImage.of_isClosed_subset isClosed_closure
  apply hImage.isClosed.closure_subset_iff.mpr
  rintro y ⟨x, rfl⟩
  refine ⟨e.symm x * g * (e.symm x)⁻¹, subset_closure (Set.mem_range_self (e.symm x)), ?_⟩
  change e (e.symm x * g * (e.symm x)⁻¹) = _
  simp only [map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply]

/-- In [a Hausdorff topological group](hyp:G,hGroup,hTop,hG,hHaus),
[a homeomorphic group automorphism](hyp:e) sends [an element](hyp:g) into the subgroup
of relatively compact conjugacy classes [exactly when the original element belongs to
that subgroup](goal). -/
theorem mem_relativelyCompactConjugacySubgroup_map_iff (e : G ≃ₜ* G) (g : G) :
    e g ∈ relativelyCompactConjugacySubgroup G ↔ g ∈ relativelyCompactConjugacySubgroup G := by
  constructor
  · intro hg
    change IsCompact (closure (Set.range (fun x : G ↦ x * g * x⁻¹)))
    simpa using isCompact_closure_conjugacy_map e.symm (e g) hg
  · exact isCompact_closure_conjugacy_map e g

end Toolkit.Tricks.Topology
