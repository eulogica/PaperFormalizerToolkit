module

public import Papers.DixmierSpectra260926319v2.Certificate.OrbitClosureSelector
public import Papers.DixmierSpectra260926319v2.Certificate.UniformOrbitFusionShift
public import Papers.DixmierSpectra260926319v2.Certificate.UniformOrbitFusionWindowSelection
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.List

/-!
# The measurable recursion of window and prefix data

A group word is coded by a finite list of indices in the dense sequence. A zero
bit keeps the word, and a one bit appends the chosen shift. The measurable shift
and neighborhood selections give the successive stage data.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Topology TopologicalSpace

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [SeparableSpace G]
  [MetricSpace X]

/-- The group value of a coded finite word in the dense sequence. -/
noncomputable def orbitFusionWordValue (G : Type*) [Group G] [TopologicalSpace G] [SeparableSpace G]
    (k : ℕ) : G :=
  (((Encodable.decode (α := List ℕ) k).getD []).map (denseSeq G)).prod

/-- Append one dense-sequence index to a coded group word. -/
def orbitFusionAppendCode (k j : ℕ) : ℕ :=
  Encodable.encode ((Encodable.decode (α := List ℕ) k).getD [] ++ [j])

theorem orbitFusionWordValue_append (k j : ℕ) :
    orbitFusionWordValue G (orbitFusionAppendCode k j) =
      orbitFusionWordValue G k * denseSeq G j := by
  simp [orbitFusionWordValue, orbitFusionAppendCode, List.prod_append]

local notation "𝒟" => GoodOrbitClosure G (inferInstance : TopologicalSpace X)

/-- The open orbit-hit guard, vacuous when the basis open misses the parameter closure. -/
noncomputable def orbitFusionGuard (B : ℕ → Set X) (C : 𝒟) (j : ℕ) : Set X := by
  classical
  exact if (B j ∩ C.val).Nonempty then {x | ∃ g : G, g • x ∈ B j} else univ

/-- The stage data of the uniform fusion. The scale (1/(n+1)) gives the same
vanishing diameter requirement as the manuscript's dyadic scale. -/
structure OrbitFusionData (r : 𝒟 → X) (B : ℕ → Set X) (K : ClosedOrbitCover G X) where
  windowIndex : ℕ → 𝒟 → ℕ
  shiftIndex : ℕ → 𝒟 → ℕ
  prefixCode : (n : ℕ) → 𝒟 → (Fin n → Bool) → ℕ
  measurable_windowIndex : ∀ n, Measurable (windowIndex n)
  measurable_shiftIndex : ∀ n, Measurable (shiftIndex n)
  measurable_prefixCode : ∀ n s, Measurable (fun C ↦ prefixCode n C s)
  initial_window : ∀ C, windowIndex 0 C = 0
  initial_prefix : ∀ C s, orbitFusionWordValue G (prefixCode 0 C s) = 1
  center_mem : ∀ n C, r C ∈ B (windowIndex n C)
  prefix_step : ∀ n C (s : Fin (n + 1) → Bool),
    orbitFusionWordValue G (prefixCode (n + 1) C s) =
      orbitFusionBranch (fun u ↦ orbitFusionWordValue G (prefixCode n C u))
        (denseSeq G (shiftIndex n C)) (s (Fin.last n), fun i ↦ s i.castSucc)
  window_step : ∀ n C,
    OrbitFusionWindow (r C) (B (windowIndex n C)) (B (windowIndex (n + 1) C))
      (fun s ↦ orbitFusionWordValue G (prefixCode n C s)) (denseSeq G (shiftIndex n C))
      (K.piece n) (fun j : Fin (n + 1) ↦ orbitFusionGuard B C j.val) (1 / (n + 1 : ℝ))

private structure OrbitFusionStage (r : 𝒟 → X) (B : ℕ → Set X) (n : ℕ) where
  windowIndex : 𝒟 → ℕ
  prefixCode : 𝒟 → (Fin n → Bool) → ℕ
  measurable_windowIndex : Measurable windowIndex
  measurable_prefixCode : ∀ s, Measurable (fun C ↦ prefixCode C s)
  center_mem : ∀ C, r C ∈ B (windowIndex C)

private structure OrbitFusionTransition
    (r : 𝒟 → X) (B : ℕ → Set X) (K : ClosedOrbitCover G X)
    (n : ℕ) (a : OrbitFusionStage r B n) where
  next : OrbitFusionStage r B (n + 1)
  shiftIndex : 𝒟 → ℕ
  measurable_shiftIndex : Measurable shiftIndex
  prefix_step : ∀ C (s : Fin (n + 1) → Bool),
    orbitFusionWordValue G (next.prefixCode C s) =
      orbitFusionBranch (fun u ↦ orbitFusionWordValue G (a.prefixCode C u))
        (denseSeq G (shiftIndex C)) (s (Fin.last n), fun i ↦ s i.castSucc)
  window_step : ∀ C,
    OrbitFusionWindow (r C) (B (a.windowIndex C)) (B (next.windowIndex C))
      (fun s ↦ orbitFusionWordValue G (a.prefixCode C s)) (denseSeq G (shiftIndex C))
      (K.piece n) (fun j : Fin (n + 1) ↦ orbitFusionGuard B C j.val) (1 / (n + 1 : ℝ))

section Recursion

variable [PolishSpace X] [ContinuousSMul G X] [MeasurableSpace X] [BorelSpace X]

/-- The two least-index selections assemble the measurable fusion recursion
of TeX 3665–3694. -/
theorem nonempty_orbitFusionData (K : ClosedOrbitCover G X)
    (r : 𝒟 → X) (hr : Measurable r)
    (hC : ∀ C, closure (MulAction.orbit G (r C)) = C.val)
    (B : ℕ → Set X) (hB : ∀ n, IsOpen (B n)) (hB0 : B 0 = univ)
    (hBasis : ∀ V : countableBasis X, V.val ∈ range B) :
    Nonempty (OrbitFusionData r B K) := by
  classical
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let Γ := orbitFusionWordValue G
  let init : OrbitFusionStage r B 0 :=
    { windowIndex := fun _ ↦ 0
      prefixCode := fun _ _ ↦ Encodable.encode ([] : List ℕ)
      measurable_windowIndex := measurable_const
      measurable_prefixCode := fun _ ↦ measurable_const
      center_mem := fun C ↦ hB0.symm ▸ mem_univ (r C) }
  have hStep (n : ℕ) (a : OrbitFusionStage r B n) : Nonempty (OrbitFusionTransition r B K n a) := by
    let g (C : 𝒟) (s : Fin n → Bool) : G := Γ (a.prefixCode C s)
    have hg (s : Fin n → Bool) : Measurable (fun C ↦ g C s) :=
      (measurable_of_countable Γ).comp (a.measurable_prefixCode s)
    obtain ⟨shift, hShift, hAvoid⟩ := exists_measurable_cross_avoiding_index K n id r hr hC
      g hg B hB a.windowIndex a.measurable_windowIndex a.center_mem
    let W (j : Fin (n + 1)) : Set X := {x | ∃ g : G, g • x ∈ B j.val}
    let requested (C : 𝒟) (j : Fin (n + 1)) : Prop := (B j.val ∩ C.val).Nonempty
    have hW (j : Fin (n + 1)) : IsOpen (W j) := orbit_hit_isOpen (G := G) (hB j.val)
    have hRequested (j : Fin (n + 1)) : Measurable (fun C ↦ requested C j) :=
      (GoodOrbitClosure.measurableSet_hit (G := G) (hB j.val)).mem
    have hGuard (C : 𝒟) (b : Bool × (Fin n → Bool)) (j : Fin (n + 1))
        (h : requested C j) : orbitFusionBranch (g C) (denseSeq G (shift C)) b • r C ∈ W j := by
      obtain ⟨x, hxB, hxC⟩ := h
      have hxCl : x ∈ closure (MulAction.orbit G (r C)) := (hC C).symm ▸ hxC
      obtain ⟨y, hyB, hyOrbit⟩ := (mem_closure_iff.1 hxCl) (B j.val) (hB j.val) hxB
      have hy : y ∈ MulAction.orbit G (orbitFusionBranch (g C) (denseSeq G (shift C)) b • r C) := by
        rw [MulAction.orbit_smul]
        exact hyOrbit
      obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.1 hy
      exact ⟨u, hu.symm ▸ hyB⟩
    obtain ⟨next, hNext, hWindow⟩ := exists_measurable_orbitFusionWindow_index
      r hr B hB hBasis Γ a.prefixCode a.measurable_prefixCode a.windowIndex shift
      a.measurable_windowIndex hShift a.center_mem (fun C ↦ (hAvoid C).1)
      (K.closed_piece n) (fun C ↦ (hAvoid C).2) W hW requested hRequested hGuard
      (1 / (n + 1 : ℝ)) (by positivity)
    let words (C : 𝒟) (s : Fin (n + 1) → Bool) : ℕ :=
      if s (Fin.last n) then orbitFusionAppendCode (a.prefixCode C (fun i ↦ s i.castSucc)) (shift C)
      else a.prefixCode C (fun i ↦ s i.castSucc)
    have hWords (s : Fin (n + 1) → Bool) : Measurable (fun C ↦ words C s) := by
      have hParent := a.measurable_prefixCode (fun i ↦ s i.castSucc)
      by_cases h : s (Fin.last n)
      · have hAppend : Measurable (fun p : ℕ × ℕ ↦ orbitFusionAppendCode p.1 p.2) :=
          measurable_of_countable _
        simpa only [words, if_pos h, Function.comp_def] using
          hAppend.comp (hParent.prodMk hShift)
      · simpa only [words, if_neg h] using hParent
    let successor : OrbitFusionStage r B (n + 1) :=
      ⟨next, words, hNext, hWords, fun C ↦ (hWindow C).mem⟩
    refine ⟨⟨successor, shift, hShift, ?_, hWindow⟩⟩
    intro C s
    by_cases h : s (Fin.last n) <;>
      simp [successor, words, orbitFusionBranch, Γ, h, orbitFusionWordValue_append]
  let step (n : ℕ) (a : OrbitFusionStage r B n) : OrbitFusionTransition r B K n a :=
    Classical.choice (hStep n a)
  let stages : ∀ n, OrbitFusionStage r B n :=
    Nat.rec init (fun n a ↦ (step n a).next)
  refine ⟨{
    windowIndex := fun n ↦ (stages n).windowIndex
    shiftIndex := fun n ↦ (step n (stages n)).shiftIndex
    prefixCode := fun n ↦ (stages n).prefixCode
    measurable_windowIndex := fun n ↦ (stages n).measurable_windowIndex
    measurable_shiftIndex := fun n ↦ (step n (stages n)).measurable_shiftIndex
    measurable_prefixCode := fun n ↦ (stages n).measurable_prefixCode
    initial_window := fun _ ↦ rfl
    initial_prefix := ?_
    center_mem := fun n ↦ (stages n).center_mem
    prefix_step := fun n ↦ (step n (stages n)).prefix_step
    window_step := fun n ↦ (step n (stages n)).window_step }⟩
  intro C s
  change orbitFusionWordValue G (Encodable.encode ([] : List ℕ)) = 1
  simp [orbitFusionWordValue]

/-- Choose a basis with the whole space at index zero, the measurable orbit
representative, and the successive fusion data on all good closures. -/
theorem exists_orbitFusionData (K : ClosedOrbitCover G X) :
    ∃ (r : 𝒟 → X) (B : ℕ → Set X), Measurable r ∧
      (∀ C, closure (MulAction.orbit G (r C)) = C.val) ∧
      (∀ n, IsOpen (B n)) ∧ B 0 = univ ∧
      (∀ V : countableBasis X, V.val ∈ range B) ∧ Nonempty (OrbitFusionData r B K) := by
  obtain ⟨r, hr, hC⟩ := exists_measurable_denseOrbitRepresentative (G := G) (X := X)
  obtain ⟨U, hRange⟩ := ((countable_countableBasis X).insert (univ : Set X)).exists_eq_range
    ⟨univ, Set.mem_insert _ _⟩
  let B (n : ℕ) : Set X := Nat.casesOn n univ U
  have hB (n : ℕ) : IsOpen (B n) := by
    cases n with
    | zero => exact isOpen_univ
    | succ n =>
      have hn : U n ∈ insert (univ : Set X) (countableBasis X) := hRange.symm ▸ mem_range_self n
      rcases Set.mem_insert_iff.1 hn with h | h
      · change IsOpen (U n)
        rw [h]
        exact isOpen_univ
      · exact (isBasis_countableBasis X).isOpen h
  have hBasis (V : countableBasis X) : V.val ∈ range B := by
    have h : V.val ∈ range U := hRange ▸ Set.mem_insert_of_mem _ V.property
    obtain ⟨n, hn⟩ := h
    exact ⟨n + 1, hn⟩
  exact ⟨r, B, hr, hC, hB, rfl, hBasis, nonempty_orbitFusionData K r hr hC B hB rfl hBasis⟩

end Recursion

end Papers.DixmierSpectra260926319v2.Certificate

end
