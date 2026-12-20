module

public import Papers.LiminaryCharacterization20261113.Helpers.CompactOpenCover
public import Papers.LiminaryCharacterization20261113.Helpers.CompactOpenIndicators

/-!
# Support-preserving compact-open step approximation

A compactly supported C0 coefficient whose support lies in an open set is uniformly approximated
by a finite compact-open step function supported in the same open set.
-/

@[expose] public section

open Set Filter Topology
open Papers.LiminaryCharacterization20261113.Helpers
open scoped Function ZeroAtInfty

namespace Papers.LiminaryCharacterization20261113.Helpers.ContinuousField

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [TotallyDisconnectedSpace X]

/-- Suppose a complex-valued continuous function vanishing at infinity is
[zero outside a set K](hyp:hzero), where [K is compact](hyp:hK), [U is open](hyp:hU), and
[K is contained in U](hyp:hKU). For [a positive error tolerance](hyp:hε),
[there is a finite sum of constant multiples of indicators of pairwise disjoint compact
open subsets of U whose error is strictly below the tolerance at every point](goal). -/
theorem exists_compactOpen_stepApprox_of_supported
    (f : C₀(X, ℂ)) (K U : Set X) (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hzero : ∀ x, x ∉ K → f x = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ W : Fin n → Set X,
      ∃ hW : ∀ i, IsCompact (W i) ∧ IsOpen (W i),
      ∃ c : Fin n → ℂ,
      Pairwise (Disjoint on W) ∧
      (∀ i, W i ⊆ U) ∧
      ∀ x, ‖f x - ∑ i, c i *
        compactOpenIndicatorComplex (W i) (hW i).1 ⟨(hW i).1.isClosed, (hW i).2⟩ x‖ < ε := by
  classical
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let N (y : {x // x ∈ K}) : Set X := f ⁻¹' Metric.ball (f y.1) δ ∩ U
  have hNopen (y : {x // x ∈ K}) : IsOpen (N y) :=
    (Metric.isOpen_ball.preimage (map_continuous f)).inter hU
  have hyN (y : {x // x ∈ K}) : y.1 ∈ N y := by
    constructor
    · simp [Metric.mem_ball, hδ]
    · exact hKU y.2
  let V (y : {x // x ∈ K}) : Set X :=
    Classical.choose (exists_compact_open_nhds (hNopen y) (hyN y))
  have hV (y : {x // x ∈ K}) :
      IsCompact (V y) ∧ IsOpen (V y) ∧ y.1 ∈ V y ∧ V y ⊆ N y :=
    Classical.choose_spec (exists_compact_open_nhds (hNopen y) (hyN y))
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V (fun y ↦ (hV y).2.1) (by
    intro x hx
    exact mem_iUnion.2 ⟨⟨x, hx⟩, (hV ⟨x, hx⟩).2.2.1⟩)
  let J := {y : {x // x ∈ K} // y ∈ s}
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let n := Fintype.card J
  let Vfin : Fin n → Set X := fun i ↦ V (e.symm i).1
  have hVfin (i : Fin n) : IsCompact (Vfin i) ∧ IsOpen (Vfin i) :=
    ⟨(hV (e.symm i).1).1, (hV (e.symm i).1).2.1⟩
  have hKcover : K ⊆ ⋃ i, Vfin i := by
    intro x hx
    rcases mem_iUnion₂.1 (hs hx) with ⟨y, hys, hxy⟩
    let z : J := ⟨y, hys⟩
    refine mem_iUnion.2 ⟨e z, ?_⟩
    simpa [Vfin, e] using hxy
  obtain ⟨W, hW, hWsub, hUnion, hPairwise⟩ :=
    compactOpen_disjointRefinement Vfin hVfin
  have hKcoverW : K ⊆ ⋃ i, W i := by rw [hUnion]; exact hKcover
  let parent (i : Fin n) : Fin n := Classical.choose (hWsub i)
  have hparent (i : Fin n) : W i ⊆ Vfin (parent i) := Classical.choose_spec (hWsub i)
  let center (i : Fin n) : X := (e.symm (parent i)).1.1
  have hcenterK (i : Fin n) : center i ∈ K := (e.symm (parent i)).1.2
  let c (i : Fin n) : ℂ := f (center i)
  refine ⟨n, W, hW, c, hPairwise, ?_, ?_⟩
  · intro i x hx
    have hVU : Vfin (parent i) ⊆ U :=
      (hV (e.symm (parent i)).1).2.2.2.trans Set.inter_subset_right
    exact hVU (hparent i hx)
  · intro x
    let indicator (i : Fin n) : C₀(X, ℂ) :=
      compactOpenIndicatorComplex (W i) (hW i).1 ⟨(hW i).1.isClosed, (hW i).2⟩
    have hindicator (i : Fin n) : indicator i x = if x ∈ W i then (1 : ℂ) else 0 := by
      exact compactOpenIndicatorComplex_apply (W i) (hW i).1
        ⟨(hW i).1.isClosed, (hW i).2⟩ x
    by_cases hx : x ∈ ⋃ i, W i
    · obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
      have hsum : ∑ j : Fin n, c j * indicator j x = c i := by
        rw [Finset.sum_eq_single i]
        · simp [hindicator, hxi]
        · intro j hj hji
          have hdis : Disjoint (W i) (W j) := hPairwise hji.symm
          have hxj : x ∉ W j := fun hxj ↦ (Set.disjoint_left.mp hdis) hxi hxj
          simp [hindicator, hxj]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ i))
      rw [hsum]
      have hxV : x ∈ Vfin (parent i) := hparent i hxi
      have hxN : x ∈ N ((e.symm (parent i)).1) :=
        (hV (e.symm (parent i)).1).2.2.2 hxV
      change x ∈ f ⁻¹' Metric.ball (f (center i)) δ ∩ U at hxN
      have hxball : f x ∈ Metric.ball (f (center i)) δ := hxN.1
      have hdist : dist (f x) (f (center i)) < δ := Metric.mem_ball.mp hxball
      have hn : ‖f x - f (center i)‖ < δ := by simpa [dist_eq_norm] using hdist
      dsimp [δ] at hn
      linarith
    · have hxK : x ∉ K := by
        intro hxK
        exact hx (hKcoverW hxK)
      have hfx : f x = 0 := hzero x hxK
      have hsum : ∑ i : Fin n, c i * indicator i x = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hxi : x ∉ W i := by
          intro hxi
          exact hx (mem_iUnion.2 ⟨i, hxi⟩)
        simp [hindicator, hxi]
      rw [hfx, hsum]
      simpa [δ] using hδ

end Papers.LiminaryCharacterization20261113.Helpers.ContinuousField
