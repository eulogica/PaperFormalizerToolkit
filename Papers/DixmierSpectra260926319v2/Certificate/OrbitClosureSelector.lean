module

public import Papers.DixmierSpectra260926319v2.Certificate.OrbitClosureBorel
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# A Borel dense-orbit representative

The selector chooses the least basis index satisfying the next hit and closure-buffer
test. The approximants are fixed points of these basis opens. They converge to a
point of the given closed set whose orbit meets every basic open meeting the set.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Filter Topology TopologicalSpace
open scoped Pointwise

section Selector

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G]
  [t : TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X] [MeasurableSpace X] [BorelSpace X]

/-- The first-index search in TeX 3648–3664 is a Borel choice of a dense-orbit point
from the good-closure carrier. -/
theorem exists_measurable_denseOrbitRepresentative :
    ∃ r : GoodOrbitClosure G t → X, Measurable r ∧
      ∀ C, closure (MulAction.orbit G (r C)) = C.val := by
  classical
  by_cases hX : Nonempty X
  swap
  · letI : IsEmpty (GoodOrbitClosure G t) :=
      ⟨fun C ↦ hX ⟨C.property.choose⟩⟩
    exact ⟨isEmptyElim, measurable_of_empty _, fun C ↦ isEmptyElim C⟩
  letI := upgradeIsCompletelyMetrizable X
  obtain ⟨U, hU, hBasisU⟩ := (exists_nat_open_basis (X := X))
  let B (k : ℕ) : Set X := Nat.casesOn k univ U
  have hB (k : ℕ) : IsOpen (B k) := by
    cases k with
    | zero => exact isOpen_univ
    | succ k => exact hU k
  have hBasis {V : Set X} (hV : IsOpen V) {x : X} (hx : x ∈ V) :
      ∃ i, x ∈ B i ∧ B i ⊆ V := by
    obtain ⟨i, hi, hSub⟩ := hBasisU V hV x hx
    exact ⟨i + 1, hi, hSub⟩
  let D := GoodOrbitClosure G t
  let O (n : ℕ) : Set X := {x | ∃ g : G, g • x ∈ B n}
  let W (C : D) (n : ℕ) : Set X := if (B n ∩ C.val).Nonempty then O n else univ
  have hO (n : ℕ) : IsOpen (O n) := orbit_hit_isOpen (G := G) (hB n)
  have hW (C : D) (n : ℕ) : IsOpen (W C n) := by
    by_cases h : (B n ∩ C.val).Nonempty
    · simpa only [W, if_pos h] using hO n
    · simpa only [W, if_neg h] using (isOpen_univ : IsOpen (univ : Set X))
  have hClosed (C : D) : IsClosed C.val := by
    obtain ⟨x, _, hC⟩ := C.property
    rw [hC]
    exact isClosed_closure
  have hNonempty (C : D) : C.val.Nonempty := by
    obtain ⟨x, _, hC⟩ := C.property
    exact ⟨x, hC.symm ▸ subset_closure (MulAction.mem_orbit_self x)⟩
  have hWDense (C : D) (n : ℕ) : Dense (Subtype.val ⁻¹' W C n : Set C.val) := by
    obtain ⟨a, _, hC⟩ := C.property
    by_cases h : (B n ∩ C.val).Nonempty
    · have hHit := h
      obtain ⟨z, hzB, hzC⟩ := hHit
      have hzCl : z ∈ closure (MulAction.orbit G a) := hC ▸ hzC
      obtain ⟨w, hwB, hwOrbit⟩ := (mem_closure_iff.1 hzCl) (B n) (hB n) hzB
      have hImage : MulAction.orbit G a ⊆
          (Subtype.val : C.val → X) '' (Subtype.val ⁻¹' W C n) := by
        intro y hy
        have hyC : y ∈ C.val := hC.symm ▸ subset_closure hy
        have hOrbit : MulAction.orbit G y = MulAction.orbit G a := MulAction.orbit_eq_iff.2 hy
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (hOrbit.symm ▸ hwOrbit)
        have hyW : y ∈ W C n := by
          rw [show W C n = O n from if_pos h]
          exact ⟨g, hg.symm ▸ hwB⟩
        exact ⟨⟨y, hyC⟩, hyW, rfl⟩
      exact Subtype.dense_iff.2 fun y hy ↦ closure_mono hImage (hC ▸ hy)
    · simpa only [W, if_neg h, preimage_univ] using (dense_univ : Dense (univ : Set C.val))
  let size (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  let geometry (n k i : ℕ) : Prop :=
    closure (B i) ⊆ B k ∧ ∀ x ∈ B i, ∀ y ∈ B i, dist x y < size n
  let Rule (n k i : ℕ) (C : D) : Prop :=
    (B i ∩ C.val).Nonempty ∧ geometry n k i ∧ closure (B i) ⊆ W C n
  have hRuleExists (n k : ℕ) (C : D) (hk : (B k ∩ C.val).Nonempty) :
      ∃ i, Rule n k i C := by
    obtain ⟨z, hzB, hzC⟩ := hk
    obtain ⟨x, hxW, hxB⟩ := (hWDense C n).exists_mem_open
      ((hB k).preimage (continuous_subtype_val : Continuous (Subtype.val : C.val → X)))
      ⟨⟨z, hzC⟩, hzB⟩
    obtain ⟨V, hV, hxV, hVBuffer, hVSmall⟩ := exists_buffered_metric_window
      ((hB k).inter (hW C n)) (show x.val ∈ B k ∩ W C n from ⟨hxB, hxW⟩)
      (size n) (by dsimp [size]; positivity)
    obtain ⟨i, hxI, hiV⟩ := hBasis hV hxV
    have hBuffer : closure (B i) ⊆ B k ∩ W C n := (closure_mono hiV).trans hVBuffer
    exact ⟨i, ⟨x.val, hxI, x.property⟩,
      ⟨hBuffer.trans inter_subset_left, fun y hy z hz ↦ hVSmall y (hiV hy) z (hiV hz)⟩,
      hBuffer.trans inter_subset_right⟩
  have hRuleMeas (n k i : ℕ) : MeasurableSet {C : D | Rule n k i C} := by
    have hLast : MeasurableSet {C : D | closure (B i) ⊆ W C n} := by
      by_cases hSub : closure (B i) ⊆ O n
      · have hEq : {C : D | closure (B i) ⊆ W C n} = univ := by
          ext C
          by_cases h : (B n ∩ C.val).Nonempty <;> simp [W, h, hSub]
        rw [hEq]
        exact MeasurableSet.univ
      · have hEq : {C : D | closure (B i) ⊆ W C n} = (GoodOrbitClosure.hit (G := G) t (B n))ᶜ := by
          ext C
          change (closure (B i) ⊆ W C n) ↔ ¬ (B n ∩ C.val).Nonempty
          by_cases h : (B n ∩ C.val).Nonempty <;> simp [W, h, hSub]
        rw [hEq]
        exact (GoodOrbitClosure.measurableSet_hit (hB n)).compl
    rcases Classical.em (geometry n k i) with hGeo | hGeo
    · have hEq : {C : D | Rule n k i C} =
          GoodOrbitClosure.hit t (B i) ∩ {C : D | closure (B i) ⊆ W C n} := by
        ext C
        change Rule n k i C ↔ (B i ∩ C.val).Nonempty ∧ closure (B i) ⊆ W C n
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hGeo, h.2⟩⟩
      rw [hEq]
      exact (GoodOrbitClosure.measurableSet_hit (hB i)).inter hLast
    · have hEq : {C : D | Rule n k i C} = ∅ := by
        ext C
        change Rule n k i C ↔ False
        exact ⟨fun h ↦ hGeo h.2.1, False.elim⟩
      rw [hEq]
      exact MeasurableSet.empty
  let Stage := {a : D → ℕ // Measurable a ∧ ∀ C, (B (a C) ∩ C.val).Nonempty}
  let initial : Stage := ⟨fun _ ↦ 0, measurable_const, fun C ↦ by
    change (univ ∩ C.val).Nonempty
    simpa only [univ_inter] using hNonempty C⟩
  have hStep (n : ℕ) (a : Stage) : ∃ b : Stage, ∀ C, Rule n (a.val C) (b.val C) C := by
    have hExists (C : D) : ∃ i, Rule n (a.val C) i C := hRuleExists n (a.val C) C (a.property.2 C)
    have hMeas (i : ℕ) : MeasurableSet {C : D | Rule n (a.val C) i C} := by
      have hEq : {C : D | Rule n (a.val C) i C} =
          ⋃ k : ℕ, a.val ⁻¹' {k} ∩ {C : D | Rule n k i C} := by
        ext C
        constructor
        · intro h
          exact Set.mem_iUnion.2 ⟨a.val C, rfl, h⟩
        · intro h
          obtain ⟨k, hk, hRuleK⟩ := Set.mem_iUnion.1 h
          have hK : a.val C = k := hk
          change Rule n (a.val C) i C
          rw [hK]
          exact hRuleK
      rw [hEq]
      exact MeasurableSet.iUnion fun k ↦ (a.property.1 (MeasurableSet.singleton k)).inter (hRuleMeas n k i)
    let decideRule (C : D) (i : ℕ) : Decidable (Rule n (a.val C) i C) :=
      Classical.propDecidable _
    let b (C : D) : ℕ := @Nat.find (fun i ↦ Rule n (a.val C) i C) (decideRule C) (hExists C)
    have hb (C : D) : Rule n (a.val C) (b C) C :=
      @Nat.find_spec (fun i ↦ Rule n (a.val C) i C) (decideRule C) (hExists C)
    have hbMeas : Measurable b :=
      @measurable_find D _ (fun C i ↦ Rule n (a.val C) i C) decideRule hExists hMeas
    exact ⟨⟨b, hbMeas, fun C ↦ (hb C).1⟩, hb⟩
  let indices : ℕ → Stage := Nat.rec initial (fun n a ↦ Classical.choose (hStep n a))
  let window (C : D) (n : ℕ) : Set X := B ((indices n).val C)
  have hSelected (n : ℕ) (C : D) : Rule n ((indices n).val C) ((indices (n + 1)).val C) C :=
    Classical.choose_spec (hStep n (indices n)) C
  have hNested (C : D) : Antitone (window C) :=
    antitone_nat_of_succ_le fun n ↦ subset_closure.trans (hSelected n C).2.1.1
  have hCenters (i : ℕ) : ∃ x : X, (B i).Nonempty → x ∈ B i := by
    by_cases h : (B i).Nonempty
    · obtain ⟨x, hx⟩ := h
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨Classical.choice hX, fun hn ↦ (h hn).elim⟩
  choose center hCenter using hCenters
  let approx (n : ℕ) (C : D) : X := center ((indices n).val C)
  have hApprox (n : ℕ) : Measurable (approx n) :=
    (measurable_of_countable center).comp (indices n).property.1
  have haWindow (n : ℕ) (C : D) : approx n C ∈ window C n := by
    obtain ⟨z, hz, _⟩ := (indices n).property.2 C
    exact hCenter _ ⟨z, hz⟩
  have hCauchy (C : D) : CauchySeq (fun n ↦ approx n C) := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N + 1, fun m hm k hk ↦ ?_⟩
    have hM := hNested C hm (haWindow m C)
    have hK := hNested C hk (haWindow k C)
    exact ((hSelected N C).2.1.2 _ hM _ hK).trans hN
  have hLimit (C : D) : ∃ x : X, Tendsto (fun n ↦ approx n C) atTop (𝓝 x) :=
    cauchySeq_tendsto_of_complete (hCauchy C)
  choose r hr using hLimit
  refine ⟨r, measurable_of_tendsto_metrizable hApprox (tendsto_pi_nhds.2 hr), ?_⟩
  intro C
  have hrC : r C ∈ C.val := by
    have hrClosure : r C ∈ closure C.val := by
      apply mem_closure_iff.2
      intro V hV hrV
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.1 hV (r C) hrV
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hr C) (ε / 2) (by linarith)
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by linarith)
      let n := max N M
      have hCast : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N M
      have hSmall : size n < ε / 2 := by
        change 1 / ((n : ℝ) + 1) < ε / 2
        have hDenom : (M : ℝ) + 1 ≤ (n : ℝ) + 1 := add_le_add hCast (le_refl (1 : ℝ))
        exact (one_div_le_one_div_of_le (by positivity) hDenom).trans_lt hM
      have hNear := hN (n + 1) ((le_max_left N M).trans (Nat.le_succ n))
      obtain ⟨y, hy, hyC⟩ := (indices (n + 1)).property.2 C
      have hDist : dist y (approx (n + 1) C) < size n :=
        (hSelected n C).2.1.2 _ hy _ (haWindow (n + 1) C)
      have hTriangle := dist_triangle y (approx (n + 1) C) (r C)
      exact ⟨y, hBall (Metric.mem_ball.2 (by linarith)), hyC⟩
    exact (hClosed C).closure_eq ▸ hrClosure
  have hrW (n : ℕ) : r C ∈ W C n := by
    apply (hSelected n C).2.2
    exact isClosed_closure.mem_of_tendsto (hr C)
      ((eventually_ge_atTop (n + 1)).mono fun m hm ↦ subset_closure (hNested C hm (haWindow m C)))
  apply Set.Subset.antisymm
  · apply closure_minimal ?_ (hClosed C)
    intro z hz
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 hz
    obtain ⟨a, _, hC⟩ := C.property
    have hrg : g • r C ∈ closure (MulAction.orbit G a) :=
      smul_closure_orbit_subset g a ⟨r C, hC ▸ hrC, rfl⟩
    exact hC.symm ▸ hrg
  · intro z hz
    apply mem_closure_iff.2
    intro V hV hzV
    obtain ⟨n, hzB, hSub⟩ := hBasis hV hzV
    have hHit : (B n ∩ C.val).Nonempty := ⟨z, hzB, hz⟩
    have hrO : r C ∈ O n := by simpa only [W, if_pos hHit] using hrW n
    obtain ⟨g, hg⟩ := hrO
    exact ⟨g • r C, hSub hg, MulAction.mem_orbit_iff.2 ⟨g, rfl⟩⟩

end Selector

section CountableJoin

variable {G X : Type*} [Group G] [MulAction G X] [tG : TopologicalSpace G]

/-- Composing the Borel dense-orbit selector with the measurable inverse gives the
common representative in the inverse-limit lemma, TeX 3792–3793. -/
theorem exists_measurable_compatibleOrbitRepresentative (t : ℕ → TopologicalSpace X)
    (hIncreasing : Antitone t) (hPolish : ∀ n, @PolishSpace X (t n))
    (hAction : ∀ n, @ContinuousSMul G X _ tG (t n))
    (hJoinPolish : @PolishSpace X (iInf t)) (hJoinAction : @ContinuousSMul G X _ tG (iInf t))
    (K : @ClosedOrbitCover G X _ _ (t 0)) :
    ∃ r : CompatibleOrbitClosures G t → X, @Measurable _ _ inferInstance (@borel X (iInf t)) r ∧
      ∀ C n, @closure X (t n) (MulAction.orbit G (r C)) = (C.val n).val := by
  letI : TopologicalSpace X := iInf t
  letI : PolishSpace X := hJoinPolish
  letI : ContinuousSMul G X := hJoinAction
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  obtain ⟨r, hr, hSpec⟩ := exists_measurable_denseOrbitRepresentative (G := G) (X := X)
  let e := orbitClosureInverseLimitMeasurableEquiv t hIncreasing hPolish hAction
    hJoinPolish hJoinAction K
  refine ⟨r ∘ e.symm, hr.comp e.symm.measurable, ?_⟩
  intro C n
  have hCoord : @closure X (t n) (e.symm C).val = (C.val n).val :=
    congrArg (fun D : CompatibleOrbitClosures G t ↦ (D.val n).val) (e.apply_symm_apply C)
  calc
    @closure X (t n) (MulAction.orbit G (r (e.symm C))) =
        @closure X (t n) (@closure X (iInf t) (MulAction.orbit G (r (e.symm C)))) :=
      (coarsen_closure_eq (iInf_le t n) _).symm
    _ = (C.val n).val := (congrArg (@closure X (t n)) (hSpec (e.symm C))).trans hCoord

end CountableJoin

end Papers.DixmierSpectra260926319v2.Certificate

end
