module
public import Papers.PedersenFellMooreRanks.Helpers.WeightedSpaces
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.Semicontinuity.Basic

/-! # GeneralWeightSequenceCriterion

Full-scope paper-owned weighted-space proofs; no literature axiom is introduced.
-/
@[expose] public section

namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology
universe u
variable {X : Type u} [TopologicalSpace X] [SecondCountableTopology X]
-- @node: helper:exists-subsequence-clusterPoints-are-limits
/-- Every sequence in a second-countable space [has a subsequence that converges to each of
its cluster points](goal). -/
lemma exists_subsequence_clusterPoints_are_limits (z : ℕ → X) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ x, MapClusterPt x atTop (z ∘ f) → Tendsto (z ∘ f) atTop (𝓝 x) := by
  classical
  let : TopologicalSpace Bool := ⊥
  let : DiscreteTopology Bool := ⟨rfl⟩
  let I := TopologicalSpace.countableBasis X
  let profile : ℕ → (I → Bool) := fun n U ↦ decide (z n ∈ U.1)
  obtain ⟨p, f, hf, hconv⟩ := CompactSpace.tendsto_subseq profile
  refine ⟨f, hf, ?_⟩
  intro x hx
  apply tendsto_nhds.mpr
  intro V hV hxV
  obtain ⟨U, hU, hxU, hUV⟩ := (TopologicalSpace.isBasis_countableBasis X).isOpen_iff.mp hV x hxV
  let i : I := ⟨U, hU⟩
  have heq : ∀ᶠ n in atTop, profile (f n) i = p i :=
    ((continuous_apply i).tendsto p |>.comp hconv)
      (isOpen_discrete ({p i} : Set Bool) |>.mem_nhds (Set.mem_singleton _))
  have hp : p i = true := by
    by_contra hp
    have hnot : ∀ᶠ n in atTop, z (f n) ∉ U := by
      filter_upwards [heq] with n hn
      intro hm
      have ht : profile (f n) i = true := by simp [profile, i, hm]
      exact hp (hn.symm.trans ht)
    have hfreq : ∃ᶠ n in atTop, z (f n) ∈ U :=
      hx.frequently ((TopologicalSpace.isOpen_of_mem_countableBasis hU).mem_nhds hxU)
    obtain ⟨n, hn, hnn⟩ := (hfreq.and_eventually hnot).exists
    exact hnn hn
  filter_upwards [heq] with n hn
  apply hUV
  have ht : decide (z (f n) ∈ U) = true := hn.trans hp
  exact of_decide_eq_true ht
end Papers.PedersenFellMooreRanks



namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology
universe u
variable {X : Type u} [TopologicalSpace X]
omit [TopologicalSpace X] in
-- @node: helper:finiteSubsum-mono-set
/-- If [one set is contained in another](hyp:hLM), then [the supremum of finite sums of
nonnegative extended-integer weights over the smaller set is at most that over the larger
set](goal). -/
lemma finiteSubsum_mono_set (w : X → ℕ∞) {L M : Set X} (hLM : L ⊆ M) :
    finiteSubsum X w L ≤ finiteSubsum X w M := by
  classical
  let e : L ↪ M := ⟨Set.inclusion hLM, Set.inclusion_injective hLM⟩
  apply iSup_le
  intro E
  have he : ∑ x ∈ E, w x.1 = ∑ y ∈ E.map e, w y.1 := by
    simp [e]
  exact he.le.trans (le_iSup (fun A : Finset M ↦ ∑ y ∈ A, w y.1) (E.map e))

variable [SecondCountableTopology X]
-- @node: helper:weight-inequality-iff-clusterPoints-are-limits
/-- In a second-countable space, [the weight inequality for all sequences is equivalent to
requiring it only for sequences that converge to every one of their cluster points](goal):
the supremum of finite weight sums over all limits is bounded by the lower limit of the
sequence's weights. -/
lemma weight_inequality_iff_clusterPoints_are_limits (w : X → ℕ∞) :
    Assumptions.weight_inequality X w ↔
      ∀ z : ℕ → X,
        (∀ x, MapClusterPt x atTop z → Tendsto z atTop (𝓝 x)) →
        finiteSubsum X w (sequenceLimits X z) ≤ liminf (w ∘ z) atTop := by
  constructor
  · intro hw z _
    exact hw z
  · intro hw z
    obtain ⟨φ, hφw, hφ⟩ := exists_seq_tendsto_liminf (f := atTop) (u := w ∘ z)
    obtain ⟨f, hf, hcluster⟩ := exists_subsequence_clusterPoints_are_limits (z ∘ φ)
    have hm : sequenceLimits X z ⊆ sequenceLimits X ((z ∘ φ) ∘ f) := by
      intro x hx
      exact (hx.comp hφ).comp hf.tendsto_atTop
    have hlim : liminf (w ∘ ((z ∘ φ) ∘ f)) atTop = liminf (w ∘ z) atTop :=
      (hφw.comp hf.tendsto_atTop).liminf_eq
    calc
      finiteSubsum X w (sequenceLimits X z) ≤
          finiteSubsum X w (sequenceLimits X ((z ∘ φ) ∘ f)) :=
        finiteSubsum_mono_set w hm
      _ ≤ liminf (w ∘ ((z ∘ φ) ∘ f)) atTop := hw _ hcluster
      _ = liminf (w ∘ z) atTop := hlim
end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology
universe u
variable {X : Type u} [TopologicalSpace X] [SecondCountableTopology X]
-- @node: helper:weight-lowerSemicontinuous
/-- If [the supremum of finite weight sums over the limits of each sequence is bounded by
the lower limit of its weights](hyp:hw), then [the weight function is lower
semicontinuous](goal). -/
lemma weight_lowerSemicontinuous (w : X → ℕ∞)
    (hw : Assumptions.weight_inequality X w) : LowerSemicontinuous w := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro a
  apply isSeqClosed_iff_isClosed.mp
  intro z x hz hx
  have hsingle : w x ≤ finiteSubsum X w (sequenceLimits X z) := by
    let t : sequenceLimits X z := ⟨x, hx⟩
    simpa [finiteSubsum, t] using
      (le_iSup (fun E : Finset (sequenceLimits X z) ↦ ∑ y ∈ E, w y.1) {t})
  have hlim : liminf (w ∘ z) atTop ≤ a :=
    liminf_le_of_frequently_le' (Eventually.frequently
      (Eventually.of_forall fun n ↦ hz n))
  exact hsingle.trans ((hw z).trans hlim)
end Papers.PedersenFellMooreRanks

