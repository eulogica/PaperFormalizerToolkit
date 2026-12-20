module

public import Papers.DixmierSpectra260926319v2.Certificate.UniformOrbitFusionWindow
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Measurable selection of a fusion neighborhood

For fixed codes of the prefix words, shift, and preceding window, all geometric
tests are fixed. Only membership of the representative and the finite list of
scheduled open hits vary with the Borel parameter.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Topology TopologicalSpace
open scoped Classical

variable {D G X I J : Type*} [MeasurableSpace D]
  [Group G] [MulAction G X] [TopologicalSpace G] [SeparableSpace G]
  [MetricSpace X] [SecondCountableTopology X] [ContinuousSMul G X]
  [MeasurableSpace X] [BorelSpace X] [Finite I] [Finite J]

/-- The least qualifying window index at TeX 3692–3694 is measurable. The open
guards are prescribed opens when requested, and the whole space otherwise. -/
theorem exists_measurable_orbitFusionWindow_index
    (r : D → X) (hr : Measurable r) (B : ℕ → Set X)
    (hB : ∀ k, IsOpen (B k)) (hBasis : ∀ V : countableBasis X, V.val ∈ range B)
    (Γ : ℕ → G) (prefixCode : D → I → ℕ)
    (hPrefixCode : ∀ s, Measurable (fun d ↦ prefixCode d s))
    (previous shift : D → ℕ) (hPrevious : Measurable previous) (hShift : Measurable shift)
    (hInside : ∀ d, r d ∈ B (previous d))
    (hShiftInside : ∀ d, denseSeq G (shift d) • r d ∈ B (previous d))
    {K : Set (X × X)} (hK : IsClosed K)
    (hCross : ∀ d (s u : I),
      (Γ (prefixCode d s) • r d, Γ (prefixCode d u) • (denseSeq G (shift d) • r d)) ∉ K)
    (W : J → Set X) (hW : ∀ j, IsOpen (W j))
    (requested : D → J → Prop) (hRequested : ∀ j, Measurable (fun d ↦ requested d j))
    (hGuard : ∀ d (b : Bool × I) j, requested d j →
      orbitFusionBranch (fun s ↦ Γ (prefixCode d s)) (denseSeq G (shift d)) b • r d ∈ W j)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ next : D → ℕ, Measurable next ∧ ∀ d,
      OrbitFusionWindow (r d) (B (previous d)) (B (next d))
        (fun s ↦ Γ (prefixCode d s)) (denseSeq G (shift d)) K
        (fun j ↦ if requested d j then W j else univ) ε := by
  classical
  let Code := ℕ × ℕ × (I → ℕ)
  let codes (d : D) : Code := (previous d, shift d, prefixCode d)
  let guards (d : D) (j : J) : Set X := if requested d j then W j else univ
  let test (k : Code) (i : ℕ) (d : D) : Prop :=
    OrbitFusionWindow (r d) (B k.1) (B i) (fun s ↦ Γ (k.2.2 s))
      (denseSeq G k.2.1) K (guards d) ε
  have hExists (d : D) : ∃ i, test (codes d) i d := by
    have hOpen (j : J) : IsOpen (guards d j) := by
      by_cases h : requested d j
      · simpa only [guards, if_pos h] using hW j
      · simp [guards, h]
    have hHit (b : Bool × I) (j : J) :
        orbitFusionBranch (fun s ↦ Γ (prefixCode d s)) (denseSeq G (shift d)) b • r d ∈ guards d j := by
      by_cases h : requested d j
      · simpa only [guards, if_pos h] using hGuard d b j h
      · simp [guards, h]
    obtain ⟨V, hV⟩ := exists_orbitFusionWindow (r d) (hB (previous d)) (hInside d)
      (fun s ↦ Γ (prefixCode d s)) (denseSeq G (shift d)) (hShiftInside d) hK
      (hCross d) (guards d) hOpen hHit ε hε
    obtain ⟨i, hi⟩ := hBasis V
    have hTest : test (codes d) i d := by
      simpa only [test, codes, hi] using hV
    exact ⟨i, hTest⟩
  have hFixed (k : Code) (i : ℕ) : Measurable (test k i) := by
    let g : I → G := fun s ↦ Γ (k.2.2 s)
    let a : G := denseSeq G k.2.1
    let geometry : Prop :=
      ∃ x : X, OrbitFusionWindow x (B k.1) (B i) g a K (fun _ : J ↦ univ) ε
    let hit (b : Bool × I) (j : J) : Prop :=
      MapsTo (fun x ↦ orbitFusionBranch g a b • x) (closure (B i)) (W j)
    have hEq : test k i = fun d ↦
        r d ∈ B i ∧ geometry ∧ ∀ (b : Bool × I) (j : J), requested d j → hit b j := by
      funext d
      apply propext
      constructor
      · intro h
        refine ⟨h.mem, ⟨r d, ⟨h.mem, h.closure_subset, h.shifted_subset, h.small, h.avoids,
          fun _ _ _ _ ↦ mem_univ _⟩⟩, ?_⟩
        intro b j hd
        simpa only [hit, guards, if_pos hd] using h.hits b j
      · rintro ⟨hm, ⟨_, hGeo⟩, hHit⟩
        refine ⟨hm, hGeo.closure_subset, hGeo.shifted_subset, hGeo.small, hGeo.avoids, ?_⟩
        intro b j
        by_cases hd : requested d j
        · simpa only [hit, guards, if_pos hd] using hHit b j hd
        · simp only [guards, if_neg hd]
          exact fun _ _ ↦ mem_univ _
    rw [hEq]
    refine (hr (hB i).measurableSet).mem.and (measurable_const.and ?_)
    exact Measurable.forall fun b : Bool × I ↦ Measurable.forall fun j : J ↦
      (hRequested j).imp measurable_const
  have hTest (i : ℕ) : MeasurableSet {d : D | test (codes d) i d} := by
    have hEq : {d : D | test (codes d) i d} =
        ⋃ k : Code, {d : D | previous d = k.1 ∧ shift d = k.2.1 ∧
          (∀ s, prefixCode d s = k.2.2 s) ∧ test k i d} := by
      ext d
      constructor
      · intro h
        exact Set.mem_iUnion.2 ⟨codes d, rfl, rfl, fun _ ↦ rfl, h⟩
      · intro h
        obtain ⟨k, hp, hs, hg, hd⟩ := Set.mem_iUnion.1 h
        have hCode : codes d = k := Prod.ext hp (Prod.ext hs (funext hg))
        change test (codes d) i d
        rw [hCode]
        exact hd
    rw [hEq]
    exact MeasurableSet.iUnion fun k ↦
      ((hPrevious.eq_const k.1).and ((hShift.eq_const k.2.1).and
        ((Measurable.forall fun s ↦ (hPrefixCode s).eq_const (k.2.2 s)).and (hFixed k i)))).setOf
  exact ⟨fun d ↦ Nat.find (hExists d), measurable_find hExists hTest,
    fun d ↦ Nat.find_spec (hExists d)⟩

end Papers.DixmierSpectra260926319v2.Certificate

end
