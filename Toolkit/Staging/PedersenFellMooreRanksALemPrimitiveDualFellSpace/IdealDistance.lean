module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Lattice
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Finite support for approximation by sums of ideals

The supremum here is the algebraic supremum, before taking norm closure. Every element
of such a supremum belongs to a finite subsupremum. Consequently, a strict distance
bound for the full supremum already holds for a finite subsupremum. This is the elementary
input for the finite-subcover argument on a primitive spectrum.
-/

public section

universe u v

namespace Toolkit.Tricks.Analysis.Normed

/-- For [a family of two-sided ideals in a ring that need not have an identity or
associative multiplication](hyp:R,hR,ι,I), [an element](hyp:x) [belongs to their supremum
exactly when it belongs to the supremum of finitely many of them](goal).

Prove the forward implication by constructing the ideal of elements with finite support:
zero has empty support; addition takes the union of supports; negation and left/right
multiplication preserve support. The reverse implication is the lattice inequality.
Do not assume the family is directed, nonempty, closed, or stable under scalars.
-/
theorem mem_iSup_twoSidedIdeal_iff_exists_finset {R : Type u}
    [hR : NonUnitalNonAssocRing R] {ι : Type v} (I : ι → TwoSidedIdeal R) (x : R) :
    x ∈ (⨆ i, I i) ↔ ∃ F : Finset ι, x ∈ (⨆ i ∈ F, I i) := by
  classical
  let J : TwoSidedIdeal R := TwoSidedIdeal.mk'
    {y | ∃ F : Finset ι, y ∈ (⨆ i ∈ F, I i)}
    (by exact ⟨∅, (⨆ i ∈ (∅ : Finset ι), I i).zero_mem⟩)
    (by
      rintro y z ⟨F, hy⟩ ⟨G, hz⟩
      refine ⟨F ∪ G, (⨆ i ∈ F ∪ G, I i).add_mem ?_ ?_⟩
      · exact (show (⨆ i ∈ F, I i) ≤ ⨆ i ∈ F ∪ G, I i from
          iSup_le fun i ↦ iSup_le fun hi ↦
            le_iSup_of_le i (le_iSup_of_le (Finset.mem_union_left G hi) le_rfl)) hy
      · exact (show (⨆ i ∈ G, I i) ≤ ⨆ i ∈ F ∪ G, I i from
          iSup_le fun i ↦ iSup_le fun hi ↦
            le_iSup_of_le i (le_iSup_of_le (Finset.mem_union_right F hi) le_rfl)) hz)
    (by
      rintro y ⟨F, hy⟩
      exact ⟨F, (⨆ i ∈ F, I i).neg_mem hy⟩)
    (by
      rintro y z ⟨F, hz⟩
      exact ⟨F, (⨆ i ∈ F, I i).mul_mem_left y z hz⟩)
    (by
      rintro y z ⟨F, hy⟩
      exact ⟨F, (⨆ i ∈ F, I i).mul_mem_right y z hy⟩)
  have hJ : ∀ y, y ∈ J ↔ ∃ F : Finset ι, y ∈ (⨆ i ∈ F, I i) := by
    intro y
    exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ y
  constructor
  · intro hx
    apply (hJ x).mp
    apply (show (⨆ i, I i) ≤ J from ?_) hx
    refine iSup_le fun i ↦ ?_
    intro y hy
    apply (hJ y).mpr
    refine ⟨{i}, ?_⟩
    exact (show I i ≤ ⨆ j ∈ ({i} : Finset ι), I j from
      le_iSup_of_le i (le_iSup_of_le (Finset.mem_singleton_self i) le_rfl)) hy
  · rintro ⟨F, hx⟩
    exact (show (⨆ i ∈ F, I i) ≤ ⨆ i, I i from
      iSup_le fun i ↦ iSup_le fun _ ↦ le_iSup I i) hx

/-- For [a family of two-sided ideals in a normed ring that need not have an
identity](hyp:R,hR,ι,I), [an element](hyp:a), and [a real distance threshold](hyp:r),
if [the distance to their supremum is below that threshold](hyp:h), then [the distance
to the supremum of some finite subfamily is also below it](goal). -/
theorem exists_finset_infDist_iSup_lt {R : Type u} [hR : NonUnitalNormedRing R]
    {ι : Type v} (I : ι → TwoSidedIdeal R) (a : R) (r : ℝ)
    (h : Metric.infDist a ((⨆ i, I i : TwoSidedIdeal R) : Set R) < r) :
    ∃ F : Finset ι, Metric.infDist a ((⨆ i ∈ F, I i : TwoSidedIdeal R) : Set R) < r := by
  obtain ⟨b, hb, hab⟩ := (Metric.infDist_lt_iff ⟨0, (⨆ i, I i).zero_mem⟩).mp h
  obtain ⟨F, hF⟩ := (mem_iSup_twoSidedIdeal_iff_exists_finset I b).mp hb
  exact ⟨F, (Metric.infDist_lt_iff ⟨0, (⨆ i ∈ F, I i).zero_mem⟩).mpr ⟨b, hF, hab⟩⟩

end Toolkit.Tricks.Analysis.Normed
