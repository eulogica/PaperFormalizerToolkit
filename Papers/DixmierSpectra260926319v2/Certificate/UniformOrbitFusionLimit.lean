module

public import Papers.DixmierSpectra260926319v2.Certificate.UniformOrbitFusionData
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Limits of the fusion branches

The translates of the closed windows are nested, and the stage diameter bounds
force the translates of the central point to converge. The resulting branch
limit belongs to all closed windows, depends measurably on both parameters,
and has the prescribed orbit closure.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter Set Topology TopologicalSpace

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G]
  [SeparableSpace G] [MetricSpace X]



local notation "𝒟[" G ", " X "]" => GoodOrbitClosure G (inferInstance : TopologicalSpace X)

namespace OrbitFusionData

variable {r : 𝒟[G, X] → X} {B : ℕ → Set X} {K : ClosedOrbitCover G X}
  (d : OrbitFusionData r B K)

/-- The group word at stage `n` along an infinite branch. -/
noncomputable def branchWord (n : ℕ) (C : 𝒟[G, X]) (a : ℕ → Bool) : G :=
  orbitFusionWordValue G (d.prefixCode n C (fun i : Fin n ↦ a i.val))

/-- The translated closed neighborhood at stage `n`. -/
def branchClosed (n : ℕ) (C : 𝒟[G, X]) (a : ℕ → Bool) : Set X :=
  (fun x ↦ d.branchWord n C a • x) '' closure (B (d.windowIndex n C))

theorem branchWord_succ (n : ℕ) (C : 𝒟[G, X]) (a : ℕ → Bool) :
    d.branchWord (n + 1) C a =
      orbitFusionBranch (fun s ↦ orbitFusionWordValue G (d.prefixCode n C s))
        (denseSeq G (d.shiftIndex n C)) (a n, fun i : Fin n ↦ a i.val) :=
  d.prefix_step n C (fun i ↦ a i.val)

theorem isClosed_branchClosed [ContinuousSMul G X] (n : ℕ) (C : 𝒟[G, X]) (a : ℕ → Bool) :
    IsClosed (d.branchClosed n C a) :=
  (Homeomorph.smul (d.branchWord n C a)).isClosed_image.2 isClosed_closure

theorem center_mem_branchClosed (n : ℕ) (C : 𝒟[G, X]) (a : ℕ → Bool) :
    d.branchWord n C a • r C ∈ d.branchClosed n C a :=
  ⟨r C, subset_closure (d.center_mem n C), rfl⟩

theorem branchClosed_succ_subset (n : ℕ) (C : 𝒟[G, X]) (a : ℕ → Bool) :
    d.branchClosed (n + 1) C a ⊆ d.branchClosed n C a := by
  rintro y ⟨x, hx, rfl⟩
  rw [d.branchWord_succ]
  cases hb : a n with
  | false =>
    exact ⟨x, subset_closure ((d.window_step n C).closure_subset hx),
      by simp [branchWord, orbitFusionBranch, hb]⟩
  | true =>
    exact ⟨denseSeq G (d.shiftIndex n C) • x,
      subset_closure ((d.window_step n C).shifted_subset hx),
      by simp [branchWord, orbitFusionBranch, hb, mul_smul]⟩

theorem antitone_branchClosed (C : 𝒟[G, X]) (a : ℕ → Bool) :
    Antitone (fun n ↦ d.branchClosed n C a) :=
  antitone_nat_of_succ_le (fun n ↦ d.branchClosed_succ_subset n C a)

theorem dist_le_of_mem_branchClosed_succ (n : ℕ) (C : 𝒟[G, X]) (a : ℕ → Bool)
    {x y : X} (hx : x ∈ d.branchClosed (n + 1) C a) (hy : y ∈ d.branchClosed (n + 1) C a) :
    dist x y ≤ 2 * (1 / (n + 1 : ℝ)) / 3 := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  rw [d.branchWord_succ]
  exact (d.window_step n C).small (a n, fun i : Fin n ↦ a i.val) u hu v hv

theorem cauchySeq_branchCenter (C : 𝒟[G, X]) (a : ℕ → Bool) :
    CauchySeq (fun n ↦ d.branchWord n C a • r C) := by
  refine Metric.cauchySeq_iff.2 (fun ε hε ↦ ?_)
  have hScale : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := (hScale.eventually (gt_mem_nhds hε)).exists
  change 1 / (n + 1 : ℝ) < ε at hn
  refine ⟨n + 1, fun m hm k hk ↦ ?_⟩
  have hBound := d.dist_le_of_mem_branchClosed_succ n C a
    (d.antitone_branchClosed C a hm (d.center_mem_branchClosed m C a))
    (d.antitone_branchClosed C a hk (d.center_mem_branchClosed k C a))
  have hNonneg : 0 ≤ (1 / (n + 1 : ℝ)) := by positivity
  exact hBound.trans_lt ((show 2 * (1 / (n + 1 : ℝ)) / 3 ≤ 1 / (n + 1 : ℝ) by
    linarith only [hNonneg]).trans_lt hn)

section Complete

variable [CompleteSpace X]

/-- The limit selected by completeness for each closed-window branch. -/
noncomputable def branchLimit (C : 𝒟[G, X]) (a : ℕ → Bool) : X :=
  (cauchySeq_tendsto_of_complete (d.cauchySeq_branchCenter C a)).choose

theorem tendsto_branchLimit (C : 𝒟[G, X]) (a : ℕ → Bool) :
    Tendsto (fun n ↦ d.branchWord n C a • r C) atTop (𝓝 (d.branchLimit C a)) :=
  (cauchySeq_tendsto_of_complete (d.cauchySeq_branchCenter C a)).choose_spec

theorem branchLimit_mem_branchClosed [ContinuousSMul G X] (n : ℕ) (C : 𝒟[G, X]) (a : ℕ → Bool) :
    d.branchLimit C a ∈ d.branchClosed n C a :=
  (d.isClosed_branchClosed n C a).mem_of_tendsto (d.tendsto_branchLimit C a)
    ((eventually_ge_atTop n).mono fun m hm ↦
      d.antitone_branchClosed C a hm (d.center_mem_branchClosed m C a))

theorem continuous_branchLimit [ContinuousSMul G X] (C : 𝒟[G, X]) :
    Continuous (d.branchLimit C) := by
  refine continuous_iff_continuousAt.2 (fun a ↦ Metric.continuousAt_iff'.2 ?_)
  intro ε hε
  have hScale : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := (hScale.eventually (gt_mem_nhds hε)).exists
  change 1 / (n + 1 : ℝ) < ε at hn
  let V : Set (ℕ → Bool) :=
    ⋂ i : Fin (n + 1), (fun b : ℕ → Bool ↦ b i.val) ⁻¹' {a i.val}
  have hV : IsOpen V :=
    isOpen_iInter_of_finite fun i ↦ (isOpen_discrete {a i.val}).preimage (continuous_apply i.val)
  have hMem : a ∈ V := mem_iInter.2 fun _ ↦ rfl
  refine Filter.mem_of_superset (hV.mem_nhds hMem) ?_
  intro b hb
  have hPrefix : (fun i : Fin (n + 1) ↦ b i.val) = (fun i : Fin (n + 1) ↦ a i.val) :=
    funext fun i ↦ mem_iInter.1 hb i
  have hWord : d.branchWord (n + 1) C b = d.branchWord (n + 1) C a := by
    unfold branchWord
    rw [hPrefix]
  have hClosed : d.branchClosed (n + 1) C b = d.branchClosed (n + 1) C a := by
    unfold branchClosed
    rw [hWord]
  have hb' : d.branchLimit C b ∈ d.branchClosed (n + 1) C a :=
    hClosed ▸ d.branchLimit_mem_branchClosed (n + 1) C b
  have hBound := d.dist_le_of_mem_branchClosed_succ n C a hb'
    (d.branchLimit_mem_branchClosed (n + 1) C a)
  have hNonneg : 0 ≤ (1 / (n + 1 : ℝ)) := by positivity
  exact hBound.trans_lt ((show 2 * (1 / (n + 1 : ℝ)) / 3 ≤ 1 / (n + 1 : ℝ) by
    linarith only [hNonneg]).trans_lt hn)

theorem measurable_branchLimit [ContinuousSMul G X] [MeasurableSpace X] [BorelSpace X]
    (hr : Measurable r) : Measurable (fun p : 𝒟[G, X] × (ℕ → Bool) ↦ d.branchLimit p.1 p.2) := by
  apply measurable_of_tendsto_metrizable (f := fun n p ↦ d.branchWord n p.1 p.2 • r p.1)
  · intro n U hU
    let branchPrefix (p : 𝒟[G, X] × (ℕ → Bool)) (i : Fin n) : Bool := p.2 i.val
    have hPrefix : Measurable branchPrefix :=
      measurable_pi_lambda _ fun i ↦ (measurable_pi_apply i.val).comp measurable_snd
    let code (p : 𝒟[G, X] × (ℕ → Bool)) : ℕ := d.prefixCode n p.1 (branchPrefix p)
    let T (s : Fin n → Bool) (k : ℕ) : Set (𝒟[G, X] × (ℕ → Bool)) :=
      branchPrefix ⁻¹' {s} ∩
        ((fun p ↦ d.prefixCode n p.1 s) ⁻¹' {k} ∩
          (fun p ↦ orbitFusionWordValue G k • r p.1) ⁻¹' U)
    have hT (s : Fin n → Bool) (k : ℕ) : MeasurableSet (T s k) :=
      (hPrefix (measurableSet_singleton s)).inter
        (((d.measurable_prefixCode n s).comp measurable_fst (measurableSet_singleton k)).inter
          (((continuous_const_smul (orbitFusionWordValue G k)).measurable.comp
            (hr.comp measurable_fst)) hU))
    have hUnion : (fun p : 𝒟[G, X] × (ℕ → Bool) ↦ d.branchWord n p.1 p.2 • r p.1) ⁻¹' U =
        ⋃ s, ⋃ k, T s k := by
      ext p
      simp only [T, mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      constructor
      · intro hp
        exact ⟨branchPrefix p, code p, rfl, rfl, hp⟩
      · rintro ⟨s, k, hs, hk, hp⟩
        subst s
        subst k
        exact hp
    rw [hUnion]
    exact MeasurableSet.iUnion (fun s ↦ MeasurableSet.iUnion (hT s))
  · exact tendsto_pi_nhds.2 (fun p ↦ d.tendsto_branchLimit p.1 p.2)

theorem closure_orbit_branchLimit [ContinuousSMul G X] [SecondCountableTopology X]
    (hC : ∀ C, closure (MulAction.orbit G (r C)) = C.val)
    (hBasis : ∀ V : countableBasis X, V.val ∈ range B)
    (C : 𝒟[G, X]) (a : ℕ → Bool) :
    closure (MulAction.orbit G (d.branchLimit C a)) = C.val := by
  classical
  have hLimit : d.branchLimit C a ∈ closure (MulAction.orbit G (r C)) :=
    isClosed_closure.mem_of_tendsto (d.tendsto_branchLimit C a)
      (Eventually.of_forall fun n ↦ subset_closure
        (MulAction.mem_orbit_iff.2 ⟨d.branchWord n C a, rfl⟩))
  refine Subset.antisymm ?_ ?_
  · rw [← hC C]
    apply closure_minimal _ isClosed_closure
    intro y hy
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 hy
    have hMaps : MapsTo (fun x ↦ g • x) (MulAction.orbit G (r C)) (MulAction.orbit G (r C)) := by
      intro x hx
      obtain ⟨k, rfl⟩ := MulAction.mem_orbit_iff.1 hx
      exact MulAction.mem_orbit_iff.2 ⟨g * k, mul_smul _ _ _⟩
    exact hMaps.closure (continuous_const_smul g) hLimit
  · intro x hx
    rw [mem_closure_iff]
    intro U hU hxU
    obtain ⟨V, hV, hxV, hVU⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hxU hU
    obtain ⟨n, hn⟩ := hBasis ⟨V, hV⟩
    change B n = V at hn
    have hRequest : (B n ∩ C.val).Nonempty := ⟨x, hn.symm ▸ hxV, hx⟩
    obtain ⟨y, hy, hEq⟩ := d.branchLimit_mem_branchClosed (n + 1) C a
    have hHit := (d.window_step n C).hits (a n, fun i : Fin n ↦ a i.val) (Fin.last n) hy
    have hEq' : orbitFusionBranch (fun s ↦ orbitFusionWordValue G (d.prefixCode n C s))
        (denseSeq G (d.shiftIndex n C)) (a n, fun i : Fin n ↦ a i.val) • y =
        d.branchLimit C a := by
      simpa only [d.branchWord_succ] using hEq
    change orbitFusionBranch (fun s ↦ orbitFusionWordValue G (d.prefixCode n C s))
      (denseSeq G (d.shiftIndex n C)) (a n, fun i : Fin n ↦ a i.val) • y ∈
        orbitFusionGuard B C n at hHit
    rw [hEq'] at hHit
    have hGuard : d.branchLimit C a ∈ orbitFusionGuard B C n := hHit
    obtain ⟨g, hg⟩ := (show ∃ g : G, g • d.branchLimit C a ∈ B n by
      simpa only [orbitFusionGuard, if_pos hRequest, mem_setOf_eq] using hGuard)
    exact ⟨g • d.branchLimit C a, hVU (hn ▸ hg), MulAction.mem_orbit_iff.2 ⟨g, rfl⟩⟩

end Complete

end OrbitFusionData

end Papers.DixmierSpectra260926319v2.Certificate

end
