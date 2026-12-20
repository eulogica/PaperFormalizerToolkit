module

public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Fusion across increasing Polish topologies

The neighborhoods shrink in all metrics considered so far. Their closures in each
of those metrics are buffered inside the scheduled open hit sets. The countably
many metric limits agree in the initial Hausdorff topology.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Filter Topology TopologicalSpace

private noncomputable def stageDist {X : Type*} (t : TopologicalSpace X)
    (h : @PolishSpace X t) (x y : X) : ℝ :=
  letI := t
  letI := h
  letI := upgradeIsCompletelyMetrizable X
  dist x y

/-- An open neighborhood contains an arbitrarily small open neighborhood whose closure
still lies in the original neighborhood. -/
theorem exists_buffered_metric_window {X : Type*} [MetricSpace X] {x : X} {W : Set X}
    (hOpen : IsOpen W) (hx : x ∈ W) (ε : ℝ) (hε : 0 < ε) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ W ∧
      ∀ u ∈ V, ∀ v ∈ V, dist u v < ε := by
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hOpen x hx
  let ρ : ℝ := min (r / 2) (ε / 3)
  have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρr : ρ < r := (min_le_left _ _).trans_lt (by linarith)
  have hρε : ρ ≤ ε / 3 := min_le_right _ _
  refine ⟨Metric.ball x ρ, Metric.isOpen_ball, Metric.mem_ball_self hρ, ?_, ?_⟩
  · apply (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
    intro y hy
    exact hrW (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hy).trans_lt hρr))
  · intro u hu v hv
    have hu' := Metric.mem_ball.1 hu
    have hv' := Metric.mem_ball.1 hv
    have ht := dist_triangle u x v
    rw [dist_comm x v] at ht
    linarith

private theorem exists_buffered_stage_window {X : Type*} (t : TopologicalSpace X)
    (hPolish : @PolishSpace X t) {x : X} {W : Set X}
    (hOpen : @IsOpen X t W) (hx : x ∈ W) (ε : ℝ) (hε : 0 < ε) :
    ∃ V : Set X, @IsOpen X t V ∧ x ∈ V ∧ @closure X t V ⊆ W ∧
      ∀ u ∈ V, ∀ v ∈ V, stageDist t hPolish u v < ε := by
  letI := t
  letI := hPolish
  letI := upgradeIsCompletelyMetrizable X
  exact exists_buffered_metric_window hOpen hx ε hε

private structure ClosureFusionStage {X : Type*}
    (t : ℕ → TopologicalSpace X) (hPolish : ∀ n, @PolishSpace X (t n))
    (C : ℕ → Set X) (W : ℕ → ℕ → Set X) (n : ℕ) where
  point : X
  mem_closed : point ∈ C n
  window : Set X
  open_window : @IsOpen X (t n) window
  mem_window : point ∈ window
  small : ∀ i ≤ n, ∀ u ∈ window, ∀ v ∈ window,
    stageDist (t i) (hPolish i) u v < 1 / (n + 1 : ℝ)
  buffered : ∀ i ≤ n, ∀ k ≤ n, @closure X (t i) window ⊆ W i k

private theorem exists_closureFusionStage {X : Type*}
    (t : ℕ → TopologicalSpace X) (hIncreasing : Antitone t)
    (hPolish : ∀ n, @PolishSpace X (t n)) (C : ℕ → Set X)
    (hClosed : ∀ n, @IsClosed X (t n) (C n))
    (W : ℕ → ℕ → Set X) (hW : ∀ i k, @IsOpen X (t i) (W i k))
    (hDense : ∀ n i k, i ≤ n →
      @Dense (C n) ((t n).induced Subtype.val) (Subtype.val ⁻¹' W i k))
    (n : ℕ) (U : Set X) (hU : @IsOpen X (t n) U) (hHit : (U ∩ C n).Nonempty) :
    ∃ s : ClosureFusionStage t hPolish C W n, s.window ⊆ U := by
  classical
  letI : TopologicalSpace X := t n
  letI : PolishSpace X := hPolish n
  letI : PolishSpace (C n) := (hClosed n).polishSpace
  let tests (p : Fin (n + 1) × ℕ) : Set (C n) := Subtype.val ⁻¹' W p.1.val p.2
  have hTestsOpen (p : Fin (n + 1) × ℕ) : IsOpen (tests p) :=
    ((hW p.1.val p.2).mono (hIncreasing (Nat.le_of_lt_succ p.1.isLt))).preimage
      continuous_subtype_val
  have hTestsDense : Dense (⋂ p, tests p) := dense_iInter_of_isOpen hTestsOpen
    (fun p ↦ hDense n p.1.val p.2 (Nat.le_of_lt_succ p.1.isLt))
  obtain ⟨z, hzU, hzC⟩ := hHit
  obtain ⟨x, hxTests, hxU⟩ := hTestsDense.exists_mem_open
    (hU.preimage (continuous_subtype_val : Continuous (Subtype.val : C n → X)))
    ⟨⟨z, hzC⟩, hzU⟩
  let target (i : Fin (n + 1)) : Set X := ⋂ k : Fin (n + 1), W i.val k.val
  have hWindow (i : Fin (n + 1)) :
      ∃ V : Set X, @IsOpen X (t i.val) V ∧ x.val ∈ V ∧
        @closure X (t i.val) V ⊆ target i ∧
        ∀ u ∈ V, ∀ v ∈ V, stageDist (t i.val) (hPolish i.val) u v < 1 / (n + 1 : ℝ) := by
    have hTargetOpen : @IsOpen X (t i.val) (target i) := by
      letI : TopologicalSpace X := t i.val
      exact isOpen_iInter_of_finite (fun k : Fin (n + 1) ↦ hW i.val k.val)
    have hxTarget : x.val ∈ target i :=
      Set.mem_iInter.2 fun k ↦ Set.mem_iInter.1 hxTests (i, k.val)
    exact exists_buffered_stage_window (t i.val) (hPolish i.val) hTargetOpen hxTarget
      (1 / (n + 1 : ℝ)) (by positivity)
  choose V hV hxV hVBuffer hVSmall using hWindow
  let next : Set X := U ∩ ⋂ i, V i
  have hNext : @IsOpen X (t n) next :=
    hU.inter (isOpen_iInter_of_finite fun i ↦
      (hV i).mono (hIncreasing (Nat.le_of_lt_succ i.isLt)))
  have hSub (i : Fin (n + 1)) : next ⊆ V i := fun _ hz ↦ Set.mem_iInter.1 hz.2 i
  refine ⟨⟨x.val, x.property, next, hNext, ⟨hxU, Set.mem_iInter.2 hxV⟩, ?_, ?_⟩,
    inter_subset_left⟩
  · intro i hi u hu v hv
    let j : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    exact hVSmall j u (hSub j hu) v (hSub j hv)
  · intro i hi k hk y hy
    let j : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    have hyV : y ∈ @closure X (t i) (V j) := by
      letI : TopologicalSpace X := t i
      exact closure_mono (hSub j) hy
    exact Set.mem_iInter.1 (hVBuffer j hyV) ⟨k, Nat.lt_succ_of_le hk⟩

/-- Compatible dense inclusions of closed sets admit a common point that meets all
scheduled open requirements. This is the metric fusion used at TeX 3757–3776. -/
theorem exists_point_of_compatible_closures {X : Type*}
    (t : ℕ → TopologicalSpace X) (hIncreasing : Antitone t)
    (hPolish : ∀ n, @PolishSpace X (t n)) (C : ℕ → Set X)
    (hClosed : ∀ n, @IsClosed X (t n) (C n)) (hNonempty : (C 0).Nonempty)
    (hCompatible : ∀ n, @closure X (t n) (C (n + 1)) = C n)
    (W : ℕ → ℕ → Set X) (hW : ∀ i k, @IsOpen X (t i) (W i k))
    (hDense : ∀ n i k, i ≤ n →
      @Dense (C n) ((t n).induced Subtype.val) (Subtype.val ⁻¹' W i k)) :
    ∃ x : X, (∀ i, x ∈ C i) ∧ ∀ i k, x ∈ W i k := by
  classical
  have hFirst : ∃ s : ClosureFusionStage t hPolish C W 0, s.window ⊆ univ := by
    letI : TopologicalSpace X := t 0
    exact exists_closureFusionStage t hIncreasing hPolish C hClosed W hW hDense 0 univ isOpen_univ
      (by simpa only [univ_inter] using hNonempty)
  have hStep (n : ℕ) (s : ClosureFusionStage t hPolish C W n) :
      ∃ s' : ClosureFusionStage t hPolish C W (n + 1), s'.window ⊆ s.window := by
    have hs : s.point ∈ @closure X (t n) (C (n + 1)) := (hCompatible n).symm ▸ s.mem_closed
    have hHit : (s.window ∩ C (n + 1)).Nonempty := by
      letI : TopologicalSpace X := t n
      exact (mem_closure_iff.1 hs) s.window s.open_window s.mem_window
    exact exists_closureFusionStage t hIncreasing hPolish C hClosed W hW hDense
      (n + 1) s.window (s.open_window.mono (hIncreasing (Nat.le_succ n))) hHit
  let stages : ∀ n, ClosureFusionStage t hPolish C W n :=
    Nat.rec (Classical.choose hFirst) (fun n s ↦ Classical.choose (hStep n s))
  have hWindows : Antitone (fun n ↦ (stages n).window) := by
    apply antitone_nat_of_succ_le
    intro n
    exact Classical.choose_spec (hStep n (stages n))
  have hSets : Antitone C := antitone_nat_of_succ_le fun n ↦
    hCompatible n ▸ @subset_closure X (t n) (C (n + 1))
  let x (n : ℕ) : X := (stages n).point
  have hTail (n : ℕ) : ∀ᶠ m in atTop, x m ∈ (stages n).window :=
    (eventually_ge_atTop n).mono fun m hm ↦ hWindows hm (stages m).mem_window
  have hLimits (i : ℕ) : ∃ y : X, Tendsto x atTop (@nhds X (t i) y) := by
    letI := t i
    letI := hPolish i
    letI := upgradeIsCompletelyMetrizable X
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    let n := max i N
    have hCast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right i N
    have hBound : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith only [hCast])
    refine ⟨n, fun m hm k hk ↦ ?_⟩
    exact ((stages n).small i (le_max_left i N) (x m) (hWindows hm (stages m).mem_window)
      (x k) (hWindows hk (stages k).mem_window)).trans (hBound.trans_lt hN)
  choose y hy using hLimits
  have hSame (i : ℕ) : y i = y 0 := by
    letI := t 0
    letI := hPolish 0
    exact tendsto_nhds_unique
      ((hy i).mono_right (nhds_mono (hIncreasing (Nat.zero_le i)))) (hy 0)
  have hLimit (i : ℕ) : Tendsto x atTop (@nhds X (t i) (y 0)) := hSame i ▸ hy i
  refine ⟨y 0, ?_, ?_⟩
  · intro i
    letI : TopologicalSpace X := t i
    exact (hClosed i).mem_of_tendsto (hLimit i)
      ((eventually_ge_atTop i).mono fun m hm ↦ hSets hm (stages m).mem_closed)
  · intro i k
    let n := max i k
    have hMem : y 0 ∈ @closure X (t i) (stages n).window := by
      letI : TopologicalSpace X := t i
      have hC : @IsClosed X (t i) (@closure X (t i) (stages n).window) := isClosed_closure
      exact hC.mem_of_tendsto (hLimit i)
        ((hTail n).mono fun _ hm ↦ subset_closure hm)
    exact (stages n).buffered i (le_max_left i k) k (le_max_right i k) hMem

end Papers.DixmierSpectra260926319v2.Certificate

end
