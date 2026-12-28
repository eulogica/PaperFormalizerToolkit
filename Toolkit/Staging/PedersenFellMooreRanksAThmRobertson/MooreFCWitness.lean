module
public import Papers.PedersenFellMooreRanks.T4
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.CompactCommutatorClosure
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.RelativelyCompactConjugacy
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# A compact-derived finite-index witness inside the actual FC-minus subgroup

This is a proved consequence of the already registered existential Robertson source.
Its conclusion records the concrete finite-coset compact-cover argument.
-/

@[expose] public section
universe u
namespace Toolkit.Tricks.Topology.StructuralSupport
open scoped commutatorElement Pointwise
variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A locally compact Hausdorff Moore group has a closed, open, normal subgroup of finite index whose commutator has
compact closure and which consists of elements with relatively compact conjugacy classes.

The subgroup is taken from the axiom `Papers.PedersenFellMooreRanks.robertsonStatement`,
which is Robertson's Theorem 1 itself; this is not a proof from first principles. -/
theorem exists_closed_normal_finiteIndex_compactDerived_le_fc
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (hMoore : Papers.PedersenFellMooreRanks.IsMooreGroup G) :
    ∃ N : Subgroup G, IsClosed (N : Set G) ∧ IsOpen (N : Set G) ∧ N.Normal ∧
      N.FiniteIndex ∧ IsCompact (closure (commutator N : Set N)) ∧
      N ≤ relativelyCompactConjugacySubgroup G := by
  classical
  obtain ⟨H, hchar, hindex, _, hcomm⟩ := (Papers.PedersenFellMooreRanks.robertsonStatement G).mp
    hMoore
  have hHnormal : H.Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    let e : G ≃ₜ* G :=
      { MulAut.conj g with
        continuous_toFun := IsTopologicalGroup.continuous_conj g
        continuous_invFun := by
          change Continuous (fun h : G ↦ g⁻¹ * h * g)
          exact (continuous_const.mul continuous_id).mul continuous_const }
    exact (hchar e n).mpr hn
  let : H.Normal := hHnormal
  let N : Subgroup G := H.topologicalClosure
  have hNnormal : N.Normal := H.is_normal_topologicalClosure
  let : N.Normal := hNnormal
  let : H.FiniteIndex := hindex
  have hNindexDirect : N.FiniteIndex := Subgroup.finiteIndex_of_le H.le_topologicalClosure
  let : N.FiniteIndex := hNindexDirect
  have hNopenIndex : IsOpen (N : Set G) ∧ N.FiniteIndex :=
    ⟨N.isOpen_of_isClosed_of_finiteIndex H.isClosed_topologicalClosure, hNindexDirect⟩
  have hNopen : IsOpen (N : Set G) := by
    simpa [N] using hNopenIndex.1
  have hNindex : N.FiniteIndex := by
    simpa [N] using hNopenIndex.2
  let : N.FiniteIndex := hNindex
  have hNcomm : IsCompact (closure (commutator N : Set N)) := by
    simpa [N] using
      (Toolkit.Tricks.Topology.isCompact_commutator_closure_topologicalClosure H hcomm)
  have hC : IsCompact (Subtype.val '' (closure (commutator N : Set N))) :=
    hNcomm.image continuous_subtype_val
  have hNle : N ≤ relativelyCompactConjugacySubgroup G := by
    intro x hx
    apply (Toolkit.Tricks.Topology.mem_relativelyCompactConjugacySubgroup_iff x).2
    let C : Set G := Subtype.val '' (closure (commutator N : Set N))
    have hCcompact : IsCompact C := by simpa [C] using hC
    let Q := G ⧸ N
    let rep : Q → G := fun q => Classical.choose (QuotientGroup.mk'_surjective N q)
    have hrep (q : Q) : QuotientGroup.mk' N (rep q) = q :=
      Classical.choose_spec (QuotientGroup.mk'_surjective N q)
    let pieces : Q → Set G := fun q =>
      (fun y : G => rep q * y * (rep q)⁻¹) '' (C * {x})
    have hpiece (q : Q) : IsCompact (pieces q) := by
      apply (hCcompact.mul isCompact_singleton).image
      exact (continuous_const.mul continuous_id).mul continuous_const
    have hcover : Set.range (fun g : G => g * x * g⁻¹) ⊆ ⋃ q : Q, pieces q := by
      rintro y ⟨g, rfl⟩
      let q : Q := QuotientGroup.mk' N g
      obtain ⟨z, hzN, hzg⟩ :=
        (QuotientGroup.mk'_eq_mk' N).1 (by simpa [q] using (hrep q))
      have hxN : x ∈ N := hx
      let c : G := ((⁅(⟨z, hzN⟩ : N), (⟨x, hxN⟩ : N)⁆ : N) : G)
      have hc : c ∈ C := by
        apply Set.mem_image_of_mem
        exact subset_closure
          (Subgroup.commutator_mem_commutator (by simp) (by simp))
      have hconj : z * x * z⁻¹ = c * x := by
        simp [c, commutatorElement_def, mul_assoc]
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      change g * x * g⁻¹ ∈
        (fun y : G => rep q * y * (rep q)⁻¹) '' (C * {x})
      rw [← hzg]
      change rep q * z * x * (rep q * z)⁻¹ ∈
        (fun y : G => rep q * y * (rep q)⁻¹) '' (C * {x})
      have hEq : rep q * z * x * (rep q * z)⁻¹ =
          rep q * (z * x * z⁻¹) * (rep q)⁻¹ := by
        rw [mul_inv_rev]
        simp only [mul_assoc]
      rw [hEq]
      have hmul : z * x * z⁻¹ ∈ C * {x} :=
        Set.mem_mul.mpr ⟨c, hc, x, by simp, hconj.symm⟩
      exact Set.mem_image_of_mem _ hmul
    have hcompact : IsCompact (⋃ q : Q, pieces q) :=
      isCompact_iUnion hpiece
    have hcl : closure (Set.range fun g : G => g * x * g⁻¹) ⊆ ⋃ q : Q, pieces q :=
      closure_minimal hcover hcompact.isClosed
    exact hcompact.of_isClosed_subset isClosed_closure hcl
  exact ⟨N, H.isClosed_topologicalClosure, hNopen, hNnormal, hNindex, hNcomm, hNle⟩

end Toolkit.Tricks.Topology.StructuralSupport
