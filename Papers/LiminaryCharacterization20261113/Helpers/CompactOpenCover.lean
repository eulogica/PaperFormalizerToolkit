module

public import Papers.LiminaryCharacterization20261113.Helpers.CompactOpenPartitions

/-!
# Compact-open neighborhoods of compact sets

Finite unions of compact-open neighborhoods provide a compact-open set between a compact set
and any open neighborhood of it.
-/

@[expose] public section

open Set Topology

namespace Papers.LiminaryCharacterization20261113.Helpers

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- If [a set is compact](hyp:hK), [another set is open](hyp:hU), and
[the compact set is contained in the open set](hyp:hKU), then
[there is a compact open set containing the former and contained in the latter](goal). -/
theorem exists_compact_open_between_compact_and_open
    [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ V : Set X, IsCompact V ∧ IsOpen V ∧ K ⊆ V ∧ V ⊆ U := by
  classical
  let V (x : X) : Set X :=
    if hx : x ∈ K then Classical.choose (exists_compact_open_nhds hU (hKU hx)) else ∅
  have hV (x : X) : IsCompact (V x) ∧ IsOpen (V x) ∧ V x ⊆ U := by
    by_cases hx : x ∈ K
    · rcases Classical.choose_spec (exists_compact_open_nhds hU (hKU hx)) with
        ⟨hcompact, hopen, _hxV, hVU⟩
      exact ⟨by simpa [V, hx] using hcompact, by simpa [V, hx] using hopen,
        by simpa [V, hx] using hVU⟩
    · simp [V, hx]
  have hcover : K ⊆ ⋃ x, V x := by
    intro x hx
    refine mem_iUnion.2 ⟨x, ?_⟩
    simpa [V, hx] using
      (Classical.choose_spec (exists_compact_open_nhds hU (hKU hx))).2.2.1
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V (fun x ↦ (hV x).2.1) hcover
  refine ⟨⋃ x ∈ s, V x, s.isCompact_biUnion (fun x hx ↦ (hV x).1),
    isOpen_biUnion (fun x hx ↦ (hV x).2.1), hs, ?_⟩
  intro y hy
  rcases mem_iUnion₂.1 hy with ⟨x, hx, hy⟩
  exact (hV x).2.2 hy

end Papers.LiminaryCharacterization20261113.Helpers
