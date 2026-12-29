module

public import Papers.DixmierSpectra260926319v2.Certificate.SmoothHullWitness
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.Order

/-!
# Cofinal restriction of the history before a countable limit

The selected stages give the same union core and the same joined topology
as the whole history. Every whole-history core that becomes clopen is
still captured by some selected topology, and the supplied smooth-locus
coverage holds in the selected union.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

/-- An increasing cofinal sequence preserves the full core and joined
topology. The clopen conclusion applies to every earlier core, including
those whose indices are absent from the cofinal sequence. -/
theorem cofinal_core_and_topology_alignment
    {I G X Q : Type*} [Preorder I] [Group G] [MulAction G X]
    (q : X → Q) (H : I → Set Q) (t : I → TopologicalSpace X)
    (k : ℕ → I) (hk : Monotone k) (hCofinal : ∀ i, ∃ n, i ≤ k n)
    (hH : Monotone H) (ht : Antitone t)
    (hClopen : ∀ i, ∃ j, @IsClopen X (t j) (q ⁻¹' H i))
    (hCaptured : ∀ n x, x ∈ @locallyClosedOrbitLocus G X _ _ (t (k n)) →
      q x ∈ ⋃ i, H i) :
    (⋃ n, H (k n)) = (⋃ i, H i) ∧
      (⨅ n, t (k n)) = (⨅ i, t i) ∧
      Monotone (fun n => H (k n)) ∧ Antitone (fun n => t (k n)) ∧
      (∀ i, ∃ n, @IsClopen X (t (k n)) (q ⁻¹' H i)) ∧
      ∀ n x, x ∈ @locallyClosedOrbitLocus G X _ _ (t (k n)) →
        q x ∈ ⋃ m, H (k m) := by
  have hUnion : (⋃ n, H (k n)) = (⋃ i, H i) := hH.iSup_comp_eq hCofinal
  have hJoin : (⨅ n, t (k n)) = (⨅ i, t i) := by
    apply le_antisymm
    · refine le_iInf fun i => ?_
      obtain ⟨n, hn⟩ := hCofinal i
      exact (iInf_le (fun m => t (k m)) n).trans (ht hn)
    · exact le_iInf fun n => iInf_le t (k n)
  refine ⟨hUnion, hJoin, hH.comp hk, ht.comp_monotone hk, ?_, ?_⟩
  · intro i
    obtain ⟨j, hClopenAt⟩ := hClopen i
    obtain ⟨n, hj⟩ := hCofinal j
    exact ⟨n, IsClosed.mono (@IsClopen.isClosed X (t j) _ hClopenAt) (ht hj),
      IsOpen.mono (@IsClopen.isOpen X (t j) _ hClopenAt) (ht hj)⟩
  · intro n x hx
    rw [hUnion]
    exact hCaptured n x hx

end Papers.DixmierSpectra260926319v2.Certificate
