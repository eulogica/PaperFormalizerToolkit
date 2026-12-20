module

public import Mathlib.Data.Countable.Defs
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Image
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Filter.Bases.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Notation
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Continuous
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Neighborhoods
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Facts about locally compact spaces

This module provides second countability of the one-point compactification of a locally compact,
second-countable Hausdorff space. Its countable basis combines the images of a countable basis
of the original space with complements of a compact exhaustion.

The result uses Mathlib's convention of adjoining a point even when the original space is compact.
It requires neither noncompactness nor nonemptiness.
-/

public section

universe u

namespace Toolkit.Foundations.Topology.OnePoint

/-- The one-point compactification of [a topological space](hyp:X,hTop) that is
[locally compact](hyp:hLC), [second countable](hyp:hSC), and [Hausdorff](hyp:hT2)
[is second countable](goal).

The countable basis consists of images of basic open sets of the original space and complements
of the sets in a compact exhaustion, which give a neighbourhood basis at the added point.
-/
theorem secondCountableTopology {X : Type u} [hTop : TopologicalSpace X]
    [hLC : LocallyCompactSpace X] [hSC : SecondCountableTopology X] [hT2 : T2Space X] :
    SecondCountableTopology (_root_.OnePoint X) := by
  classical
  let K := CompactExhaustion.choice X
  let B : Set (Set (_root_.OnePoint X)) :=
    (fun s : Set X ↦ _root_.OnePoint.some '' s) '' TopologicalSpace.countableBasis X ∪
      Set.range (fun n : ℕ ↦ (_root_.OnePoint.some '' K n)ᶜ)
  have hcount : B.Countable :=
    ((TopologicalSpace.countable_countableBasis X).image _).union (Set.countable_range _)
  have hbasis : TopologicalSpace.IsTopologicalBasis B := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · intro s hs
      rcases hs with hs | hs
      · rcases hs with ⟨t, ht, rfl⟩
        exact _root_.OnePoint.isOpen_image_coe.mpr
          (TopologicalSpace.isOpen_of_mem_countableBasis ht)
      · rcases hs with ⟨n, rfl⟩
        exact _root_.OnePoint.isOpen_compl_image_coe.mpr
          ⟨(K.isCompact n).isClosed, K.isCompact n⟩
    · intro x U hx hU
      induction x using _root_.OnePoint.rec with
      | infty =>
        obtain ⟨s, hs, hsU⟩ := _root_.OnePoint.hasBasis_nhds_infty.mem_iff.mp
          (hU.mem_nhds hx)
        obtain ⟨n, hsn⟩ := K.exists_superset_of_isCompact hs.2
        refine ⟨(_root_.OnePoint.some '' K n)ᶜ, Or.inr ⟨n, rfl⟩, ?_, ?_⟩
        · exact _root_.OnePoint.infty_notMem_image_coe
        · apply Set.Subset.trans _ hsU
          rw [← _root_.OnePoint.compl_image_coe]
          exact Set.compl_subset_compl.mpr (Set.image_mono hsn)
      | coe x =>
        obtain ⟨s, hs, hxs, hsU⟩ :=
          (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open hx
            (hU.preimage _root_.OnePoint.continuous_coe)
        refine ⟨_root_.OnePoint.some '' s, Or.inl ⟨s, hs, rfl⟩, ⟨x, hxs, rfl⟩, ?_⟩
        rintro y ⟨z, hz, rfl⟩
        exact hsU hz
  exact hbasis.secondCountableTopology hcount

end Toolkit.Foundations.Topology.OnePoint
