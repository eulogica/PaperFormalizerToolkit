module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelSecondLevel
public import Mathlib.Topology.Bases

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BorelHierarchy

open Set Filter Topology TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [SecondCountableTopology X] [TopologicalSpace Y]

/-- A countable family of ambient traces covers a set given pointwise by trace neighborhoods. -/
theorem exists_countable_trace_cover (f : X → Y) (U : Set X) (P : Set Y → Prop)
    (hEmpty : P ∅)
    (hBasis : ∀ x ∈ U, ∃ C : Set Y, P C ∧ f ⁻¹' C ∈ 𝓝 x ∧ f ⁻¹' C ⊆ U) :
    ∃ B : ℕ → Set Y, (∀ n, P (B n)) ∧ f ⁻¹' (⋃ n, B n) = U := by
  classical
  by_cases hU : U.Nonempty
  · choose C hC hN hSub using fun x : U ↦ hBasis x x.property
    let F (x : U) : Set U := Subtype.val ⁻¹' (f ⁻¹' C x)
    have hF (x : U) : F x ∈ 𝓝 x :=
      preimage_coe_mem_nhds_subtype.2 (mem_nhdsWithin_of_mem_nhds (hN x))
    obtain ⟨s, hs, hCover⟩ := TopologicalSpace.countable_cover_nhds hF
    have hAt (x : U) : ∃ y ∈ s, x ∈ F y := by
      have h : x ∈ ⋃ y ∈ s, F y := by rw [hCover]; exact mem_univ _
      simpa only [mem_iUnion, exists_prop] using h
    have hsne : s.Nonempty := by
      obtain ⟨x, hx⟩ := hU
      obtain ⟨y, hy, _⟩ := hAt ⟨x, hx⟩
      exact ⟨y, hy⟩
    obtain ⟨enum, hEnum⟩ := hs.exists_eq_range hsne
    refine ⟨fun n ↦ C (enum n), fun n ↦ hC (enum n), ?_⟩
    ext x
    change f x ∈ ⋃ n, C (enum n) ↔ x ∈ U
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact hSub (enum n) hn
    · intro hx
      obtain ⟨y, hy, hxy⟩ := hAt ⟨x, hx⟩
      rw [hEnum] at hy
      obtain ⟨n, rfl⟩ := hy
      exact ⟨n, hxy⟩
  · have hEq := Set.not_nonempty_iff_eq_empty.mp hU
    refine ⟨fun _ ↦ ∅, fun _ ↦ hEmpty, ?_⟩
    simp [hEq]

/-- If every point has a neighborhood given by the trace of a closed set still inside
the set, the set is the trace of an ambient Fσ set. -/
theorem exists_isSigma_two_preimage_of_closed_neighborhoods (f : X → Y) (U : Set X)
    (hBasis : ∀ x ∈ U, ∃ C : Set Y, IsClosed C ∧ f ⁻¹' C ∈ 𝓝 x ∧ f ⁻¹' C ⊆ U) :
    ∃ B : Set Y, IsSigma Y 2 B ∧ f ⁻¹' B = U := by
  obtain ⟨B, hB, hEq⟩ := exists_countable_trace_cover f U IsClosed isClosed_empty hBasis
  exact ⟨⋃ n, B n, isSigma_two_iff_exists_closed.mpr ⟨B, hB, rfl⟩, hEq⟩

end Papers.ComplexityPolishSubgroups20261115.BorelHierarchy
