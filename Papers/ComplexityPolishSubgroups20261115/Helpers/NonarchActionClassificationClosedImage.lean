module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchActionClassificationRepresentation
public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishEmbeddingGDelta
public import Papers.ComplexityPolishSubgroups20261115.Foundations.GDeltaSubgroup

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.NonarchAction

open Set Filter Topology

/-- Inside the closure of the image, a Polish inducing homomorphism has dense
Gδ range. The dense Gδ subgroup criterion then makes the range the entire closure. -/
theorem isClosed_range_of_polish_isInducing {G P : Type*} [Group G] [Group P]
    [TopologicalSpace G] [PolishSpace G] [TopologicalSpace P] [PolishSpace P]
    [IsTopologicalGroup P] (ρ : G →* P) (hInducing : IsInducing ρ) :
    IsClosed (range ρ) := by
  let C := ρ.range.topologicalClosure
  let r : G →* C := ρ.codRestrict C (fun g ↦ subset_closure ⟨g, rfl⟩)
  let _ : PolishSpace C := ρ.range.isClosed_topologicalClosure.polishSpace
  have hR : IsInducing r := IsInducing.subtypeVal.of_comp_iff.mp hInducing
  have hDense : DenseRange r := by
    rw [DenseRange, Subtype.dense_iff, ← range_comp]
    change (C : Set P) ⊆ closure (range ρ)
    exact Subset.rfl
  have hGDelta : IsGδ (r.range : Set C) := isGδ_range_of_dense_isInducing hR hDense
  have hTop : r.range = ⊤ := subgroup_eq_top_of_dense_isGδ r.range hGDelta hDense
  have hSub : closure (range ρ) ⊆ range ρ := by
    intro p hp
    let q : C := ⟨p, hp⟩
    have hq : q ∈ r.range := by rw [hTop]; exact Subgroup.mem_top _
    obtain ⟨g, hg⟩ := hq
    exact ⟨g, congrArg Subtype.val hg⟩
  rw [← subset_antisymm hSub subset_closure]
  exact isClosed_closure

theorem cosetRepresentation_isClosedEmbedding {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] (U : ℕ → OpenSubgroup G)
    (hBasis : ∀ V ∈ 𝓝 (1 : G), ∃ n, (U n : Set G) ⊆ V) :
    IsClosedEmbedding (cosetRepresentation U) := by
  have hInducing := cosetRepresentation_isInducing U hBasis
  exact ⟨hInducing.isEmbedding, isClosed_range_of_polish_isInducing _ hInducing⟩

/-- A permutation belonging to the range on every finite initial segment
belongs to the closed range itself. -/
theorem mem_closedPermRange_of_initial_segments {A : Type*} (f : A → Equiv.Perm ℕ)
    (hClosed : IsClosed (range f)) {σ : Equiv.Perm ℕ}
    (hApprox : ∀ n, ∃ a, ∀ i : Fin n, f a i.val = σ i.val) :
    σ ∈ range f := by
  choose a ha using hApprox
  have hPointwise : Tendsto (fun n : ℕ ↦ (f (a n) : ℕ → ℕ)) atTop (𝓝 (σ : ℕ → ℕ)) := by
    apply tendsto_pi_nhds.mpr
    intro k
    have hEvent : (fun _ : ℕ ↦ σ k) =ᶠ[atTop] (fun n : ℕ ↦ f (a n) k) := by
      refine eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩
      exact (ha n ⟨k, (Nat.lt_succ_self k).trans_le hn⟩).symm
    exact tendsto_const_nhds.congr' hEvent
  have hInducing : IsInducing (fun π : Equiv.Perm ℕ ↦ (π : ℕ → ℕ)) :=
    ⟨permPairTopology_eq_forwardPointwise⟩
  have hLimit : Tendsto (fun n ↦ f (a n)) atTop (𝓝 σ) :=
    hInducing.tendsto_nhds_iff.mpr hPointwise
  exact hClosed.mem_of_tendsto hLimit (Eventually.of_forall fun n ↦ ⟨a n, rfl⟩)

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.NonarchAction
