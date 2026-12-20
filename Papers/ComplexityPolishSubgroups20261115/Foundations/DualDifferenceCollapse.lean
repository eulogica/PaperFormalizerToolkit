module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.AutomaticContinuity
public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtBoundStatement
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas

/-!
# The source proof of Lemma3.2, conditional on the exact published Vaught bound

The class decomposition, actual intrinsic subgroup action, joint continuity, section argument
and Baire exclusion are proved. Gao327Statement remains an EXPLICIT parameter here: it has
not yet been registered/asserted. Thus this file is not the unconditional source certificate.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set

namespace BorelHierarchy

universe v

/-- The exact complement-of-difference convention is equivalent to a Sigma/Pi union. -/
theorem dualDifferencePi_iff_union {X : Type v} [TopologicalSpace X]
    (α : Ordinal.{0}) (H : Set X) :
    IsDifferencePi X α Hᶜ ↔
      ∃ A B : Set X, IsSigma X α A ∧ IsPi X α B ∧ H = A ∪ B := by
  classical
  constructor
  · rintro ⟨P, Q, hP, hQ, hEq⟩
    refine ⟨Pᶜ, Q, hP, hQ, ?_⟩
    simpa only [compl_compl, compl_sdiff, union_comm] using congrArg compl hEq
  · rintro ⟨A, B, hA, hB, rfl⟩
    refine ⟨Aᶜ, B, ?_, hB, ?_⟩
    · simpa only [IsPi, compl_compl] using hA
    · ext x
      simp

end BorelHierarchy

namespace PolishSubgroup

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The actual left translation action through the subgroup inclusion homomorphism. -/
@[instance_reducible] def intrinsicLeftAction (H : PolishSubgroup G) : MulAction H.subgroup G :=
  MulAction.compHom G H.subgroup.subtype

/-- Borel compatibility first gives actual inclusion continuity; multiplication then gives
the joint continuity required by the exact published Vaught theorem. -/
theorem intrinsicLeftAction_continuous (H : PolishSubgroup G) :
    letI : TopologicalSpace H.subgroup := H.topology
    letI : MulAction H.subgroup G := intrinsicLeftAction H
    ContinuousSMul H.subgroup G := by
  let : TopologicalSpace H.subgroup := H.topology
  let : MulAction H.subgroup G := intrinsicLeftAction H
  refine ⟨?_⟩
  change Continuous (fun p : H.subgroup × G ↦ (p.1 : G) * p.2)
  exact ((continuous_inclusion H).comp continuous_fst).mul continuous_snd

/-- Full source Lemma3.2 argument with the exact Gao input still conditional, not assumed
silently. It is not counted as an unconditional numbered certificate. -/
-- @node: helper:dual-difference-collapse-conditional-gao
theorem dualDifference_collapse_of_gao
    (bounds : Literature.Gao327Statement.{u, u}) (H : PolishSubgroup G)
    (α : CountableOrdinal) (hα : 1 ≤ α.val)
    (hDual : BorelHierarchy.IsDifferencePi G α.val (H.subgroup : Set G)ᶜ) :
    BorelHierarchy.IsPi G α.val (H.subgroup : Set G) ∨
      BorelHierarchy.IsSigma G α.val (H.subgroup : Set G) := by
  classical
  let : TopologicalSpace H.subgroup := H.topology
  let : IsTopologicalGroup H.subgroup := H.topologicalGroup
  let : PolishSpace H.subgroup := H.polish
  let : MulAction H.subgroup G := intrinsicLeftAction H
  let : ContinuousSMul H.subgroup G := intrinsicLeftAction_continuous H
  obtain ⟨A, B, hA, hB, hH⟩ :=
    (BorelHierarchy.dualDifferencePi_iff_union α.val (H.subgroup : Set G)).mp hDual
  have hAsub : A ⊆ (H.subgroup : Set G) := by
    rw [hH]
    exact subset_union_left
  have hBsub : B ⊆ (H.subgroup : Set G) := by
    rw [hH]
    exact subset_union_right
  let D : Set G := VaughtTransforms.delta (Set.univ : Set H.subgroup) A
  let P : Set G := VaughtTransforms.star (Set.univ : Set H.subgroup) B
  have hDclass : BorelHierarchy.IsSigma G α.val D :=
    (bounds H.subgroup G α hα Set.univ isOpen_univ Set.univ_nonempty A).1 hA
  have hPclass : BorelHierarchy.IsPi G α.val P :=
    (bounds H.subgroup G α hα Set.univ isOpen_univ Set.univ_nonempty B).2 hB
  have hOutside (x : G) (hx : x ∉ H.subgroup) (h : H.subgroup) :
      (h : G) * x ∉ H.subgroup := by
    intro hprod
    have hh := H.subgroup.mul_mem (H.subgroup.inv_mem h.property) hprod
    exact hx (by simpa only [inv_mul_cancel_left] using hh)
  have hDsub : D ⊆ (H.subgroup : Set G) := by
    intro x hx
    by_contra hnot
    have he : {h : H.subgroup | h ∈ Set.univ ∧ h • x ∈ A} = ∅ := by
      ext h
      simp only [mem_ofPred_eq, mem_univ, true_and, mem_empty_iff_false, iff_false]
      intro ha
      change (h : G) * x ∈ A at ha
      exact hOutside x hnot h (hAsub ha)
    change ¬IsMeagre {h : H.subgroup | h ∈ Set.univ ∧ h • x ∈ A} at hx
    rw [he] at hx
    exact hx IsMeagre.empty
  have hPsub : P ⊆ (H.subgroup : Set G) := by
    intro x hx
    by_contra hnot
    have he : {h : H.subgroup | h ∈ Set.univ ∧ h • x ∉ B} = Set.univ := by
      ext h
      simp only [mem_ofPred_eq, mem_univ, true_and, iff_true]
      intro hb
      change (h : G) * x ∈ B at hb
      exact hOutside x hnot h (hBsub hb)
    change IsMeagre {h : H.subgroup | h ∈ Set.univ ∧ h • x ∉ B} at hx
    rw [he] at hx
    exact (not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty) hx
  have hone : (1 : G) ∈ D ∨ (1 : G) ∈ P := by
    by_cases hs : IsMeagre {h : H.subgroup | h ∈ Set.univ ∧ h • (1 : G) ∈ A}
    · right
      change IsMeagre {h : H.subgroup | h ∈ Set.univ ∧ h • (1 : G) ∉ B}
      apply IsMeagre.mono ?_ hs
      intro h hh
      have hmem : h • (1 : G) ∈ H.subgroup := by
        change (h : G) * 1 ∈ H.subgroup
        simpa only [mul_one] using h.property
      have hcover : h • (1 : G) ∈ A ∨ h • (1 : G) ∈ B := by
        change h • (1 : G) ∈ (H.subgroup : Set G) at hmem
        rw [hH] at hmem
        exact hmem
      exact ⟨hh.1, hcover.resolve_right hh.2⟩
    · left
      exact hs
  rcases hone with hd | hp
  · have hHD : (H.subgroup : Set G) ⊆ D := by
      intro x hx
      let h : H.subgroup := ⟨x, hx⟩
      have hh := (VaughtTransforms.mem_delta_univ_smul_iff A h (1 : G)).mpr hd
      change (x * 1) ∈ D at hh
      simpa only [mul_one] using hh
    have he : D = (H.subgroup : Set G) := Subset.antisymm hDsub hHD
    exact Or.inr (by simpa only [he] using hDclass)
  · have hHP : (H.subgroup : Set G) ⊆ P := by
      intro x hx
      let h : H.subgroup := ⟨x, hx⟩
      have hh := (VaughtTransforms.mem_star_univ_smul_iff B h (1 : G)).mpr hp
      change (x * 1) ∈ P at hh
      simpa only [mul_one] using hh
    have he : P = (H.subgroup : Set G) := Subset.antisymm hPsub hHP
    exact Or.inl (by simpa only [he] using hPclass)

#check intrinsicLeftAction_continuous
#check dualDifference_collapse_of_gao
#print axioms intrinsicLeftAction_continuous
#print axioms dualDifference_collapse_of_gao

end PolishSubgroup

end Papers.ComplexityPolishSubgroups20261115
