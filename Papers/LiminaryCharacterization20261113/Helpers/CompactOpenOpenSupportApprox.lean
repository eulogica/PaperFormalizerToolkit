module

public import Papers.LiminaryCharacterization20261113.Helpers.CompactOpenSupportedApprox

/-!
# Compact-open step approximation with open support constraints

An arbitrary C0 coefficient vanishing outside an open set is first cut off on a compact-open
neighborhood of its large-value set. The compactly supported result then gives a step
approximation whose cells remain inside the prescribed open set.
-/

@[expose] public section

open Set Filter Topology
open Papers.LiminaryCharacterization20261113.Helpers
open scoped Function ZeroAtInfty

namespace Papers.LiminaryCharacterization20261113.Helpers.ContinuousField

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [TotallyDisconnectedSpace X]

/-- If a complex-valued continuous function vanishing at infinity is
[zero outside a specified set](hyp:hzero), that set is [open](hyp:hU), and the error tolerance
is [positive](hyp:hε), then [a finite sum of constant multiples of indicators of pairwise
disjoint compact open sets contained in that set approximates the function with error
strictly below the tolerance at every point](goal). -/
theorem exists_compactOpen_stepApprox_of_vanishing_off_open
    (f : C₀(X, ℂ)) (U : Set X) (hU : IsOpen U)
    (hzero : ∀ x, x ∉ U → f x = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ W : Fin n → Set X,
      ∃ hW : ∀ i, IsCompact (W i) ∧ IsOpen (W i),
      ∃ c : Fin n → ℂ,
        Pairwise (Disjoint on W) ∧
        (∀ i, W i ⊆ U) ∧
        ∀ x, ‖f x - ∑ i, c i *
          compactOpenIndicatorComplex (W i) (hW i).1 ⟨(hW i).1.isClosed, (hW i).2⟩ x‖ < ε := by
  classical
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have htail : ∀ᶠ x in cocompact X, dist (f x) 0 < δ :=
    Metric.tendsto_nhds.mp (zero_at_infty f) δ hδ
  obtain ⟨T, hTcompact, hTout⟩ := mem_cocompact.mp htail
  let K : Set X := {x | δ ≤ dist (f x) 0}
  have hKclosed : IsClosed K :=
    isClosed_Ici.preimage ((map_continuous f).dist continuous_const)
  have hKT : K ⊆ T := by
    intro x hx
    change δ ≤ dist (f x) 0 at hx
    by_contra hxT
    have htailx : dist (f x) 0 < δ := hTout hxT
    exact (not_lt_of_ge hx) htailx
  have hKcompact : IsCompact K := hTcompact.of_isClosed_subset hKclosed hKT
  have hKU : K ⊆ U := by
    intro x hx
    change δ ≤ dist (f x) 0 at hx
    by_contra hxU
    have hfx : f x = 0 := hzero x hxU
    have hdist : dist (f x) 0 = 0 := by simp [hfx]
    have hle : δ ≤ 0 := by simpa [hdist] using hx
    exact (not_le_of_gt hδ) hle
  obtain ⟨V, hVcompact, hVopen, hKV, hVU⟩ :=
    exists_compact_open_between_compact_and_open hKcompact hU hKU
  have hVclopen : IsClopen V := ⟨hVcompact.isClosed, hVopen⟩
  let indicator : C₀(X, ℂ) := compactOpenIndicatorComplex V hVcompact hVclopen
  let g : C₀(X, ℂ) := indicator * f
  have hzeroV (x : X) (hx : x ∉ V) : g x = 0 := by
    have hi := compactOpenIndicatorComplex_apply V hVcompact hVclopen x
    simp [g, indicator, hi, hx]
  have hclose (x : X) : ‖f x - g x‖ < δ := by
    by_cases hx : x ∈ V
    · have hi := compactOpenIndicatorComplex_apply V hVcompact hVclopen x
      simp [g, indicator, hi, hx, hδ]
    · have hxK : x ∉ K := fun hxK ↦ hx (hKV hxK)
      have hnot : ¬ δ ≤ dist (f x) 0 := by
        intro hle
        exact hxK (by change δ ≤ dist (f x) 0; exact hle)
      have hsmall : dist (f x) 0 < δ := lt_of_not_ge hnot
      have hnorm : ‖f x‖ < δ := by simpa [dist_eq_norm] using hsmall
      rw [hzeroV x hx]
      simpa using hnorm
  obtain ⟨n, W, hW, c, hpair, hWU, hstep⟩ :=
    exists_compactOpen_stepApprox_of_supported g V V hVcompact hVopen
      (Subset.rfl) hzeroV δ hδ
  refine ⟨n, W, hW, c, hpair, ?_, ?_⟩
  · intro i x hx
    exact hVU (hWU i hx)
  · intro x
    calc
      ‖f x - ∑ i, c i *
          compactOpenIndicatorComplex (W i) (hW i).1 ⟨(hW i).1.isClosed, (hW i).2⟩ x‖
        = ‖(f x - g x) + (g x - ∑ i, c i *
            compactOpenIndicatorComplex (W i) (hW i).1 ⟨(hW i).1.isClosed, (hW i).2⟩ x)‖ := by
              congr 1
              ring
      _ ≤ ‖f x - g x‖ + ‖g x - ∑ i, c i *
            compactOpenIndicatorComplex (W i) (hW i).1 ⟨(hW i).1.isClosed, (hW i).2⟩ x‖ :=
          norm_add_le _ _
      _ < δ + δ := add_lt_add (hclose x) (hstep x)
      _ < ε := by dsimp [δ]; linarith

end Papers.LiminaryCharacterization20261113.Helpers.ContinuousField
