module
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Algebra.Order.Floor.Extended

/-!
# Weighted Fell spaces
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open Filter Set
open scoped Topology ENNReal

-- @env: S1
variable (X : Type u) [TopologicalSpace X] -- @realizes X(topological carrier)

namespace Assumptions
-- @node: ass:fell-t0
/-- For [the topological space X](hyp:X), [the T0 condition](goal) requires that any two
distinct points can be distinguished by an open set containing just one of them. -/
def fell_t0 : Prop := T0Space X
-- @node: ass:fell-second-countable
/-- For [the topological space X](hyp:X), [second countability](goal) means that its
topology has a countable basis of open sets. -/
def fell_second_countable : Prop := SecondCountableTopology X
-- @node: ass:fell-locally-compact
/-- For [the topological space X](hyp:X), [local compactness](goal) means that each point
has a neighborhood basis consisting of compact sets. -/
def fell_locally_compact : Prop := LocallyCompactSpace X
-- @node: ass:fell-hereditarily-baire
/-- For [the topological space X](hyp:X), [the hereditary Baire condition](goal) requires
that every closed subspace is a Baire space: every countable intersection of dense open
subsets of that subspace is dense. -/
def fell_hereditarily_baire : Prop := ∀ C : Set X, IsClosed C → BaireSpace C
end Assumptions

-- @node: def:definition-1
/-- For [the topological space X](hyp:X), [the Fell-space property](goal) requires
[T0 separation](step:1), [a countable basis](step:2),
[local compactness](step:3), and [the Baire property for every closed
subspace](step:4). -/
structure FellSpace : Prop where
  t0 : Assumptions.fell_t0 X -- @realizes X(T0 separation)
  secondCountable : Assumptions.fell_second_countable X -- @realizes X(countable basis)
  locallyCompact : Assumptions.fell_locally_compact X -- @realizes X(compact neighborhood basis)
  hereditarilyBaire : Assumptions.fell_hereditarily_baire X -- @realizes X(closed subspaces Baire)

/-- For [the topological space X](hyp:X) and [a sequence z in X](hyp:z),
[the set of sequence limits](goal) consists of all points to which the entire sequence
converges. -/
def sequenceLimits (z : ℕ → X) : Set X := -- @realizes x_i(sequence in X)
  {x | Tendsto z atTop (𝓝 x)} -- @realizes L(all limits of z)

/-- For [a space X](hyp:X), [an extended-natural-valued weight w](hyp:w), and
[a subset L of X](hyp:L), [the unordered sum of w over L](goal) is the supremum of
the sums over all finite subsets of L, including the empty subset. -/
noncomputable def finiteSubsum (w : X → ℕ∞) (L : Set X) : ℕ∞ :=
  ⨆ E : Finset L, ∑ x ∈ E, w x.1

namespace Assumptions
-- @node: ass:weight-inequality
/-- For [the topological space X](hyp:X) and [an extended-natural-valued weight w](hyp:w),
[the weight inequality](goal) requires that, for every sequence, the sum of the weights
over all its limits is at most the lower limit of its successive weights. -/
def weight_inequality (w : X → ℕ∞) : Prop := -- @realizes w(extended-natural weight)
  ∀ z : ℕ → X, finiteSubsum X w (sequenceLimits X z) ≤ liminf (w ∘ z) atTop

-- @node: helper:legacy-pin-16
/-- For [a space X](hyp:X), [the extended-natural summation identity](goal) says that
for every extended-natural-valued weight and subset, the unordered sum equals the
supremum of its finite subsums. -/
def pin_16 : Prop := ∀ (w : X → ℕ∞) (L : Set X),
  finiteSubsum X w L = ⨆ E : Finset L, ∑ x ∈ E, w x.1

-- keep: Preserve pin_16_holds as the proved inhabitant of the retained pinned-reading API in WeightedSpaces; the whole-paper certificate includes these proof endpoints independently of calls from its main numerical theorems.
/-- [For every extended-natural-valued weight and subset of X, the unordered sum equals
the supremum of its finite subsums](goal). -/
lemma pin_16_holds : Assumptions.pin_16 X := by
  intro w L
  rfl

-- @node: helper:legacy-pin-17
/-- For [a space X](hyp:X), [the extended-nonnegative-real summation identity](goal)
says that every sum of nonnegative extended-real weights over a subset equals the
supremum of the sums over its finite subsets. -/
def pin_17 : Prop := ∀ (w : X → ℝ≥0∞) (L : Set X),
  (∑' x : L, w x.1) = ⨆ E : Finset L, ∑ x ∈ E, w x.1

-- The identity recorded as pin_17 is the standard unordered-sum formula for ENNReal.
omit [TopologicalSpace X] in
-- keep: Preserve pin_17_holds as the proved inhabitant of the retained pinned-reading API in WeightedSpaces; the whole-paper certificate includes these proof endpoints independently of calls from its main numerical theorems.
/-- [Every sum of nonnegative extended-real weights over a subset of X equals the
supremum of its finite subsums](goal). -/
lemma pin_17_holds : Assumptions.pin_17 X := by
  intro w L
  exact ENNReal.tsum_eq_iSup_sum

-- @node: ass:pin-31
/-- For [the topological space X](hyp:X), [the sequence-limit conversion identity](goal)
says that converting the extended-natural sum of weights over all limits of any sequence
to an extended nonnegative real gives the supremum of the finite sums of converted weights. -/
def pin_31 : Prop := ∀ (w : X → ℕ∞) (z : ℕ → X),
  (finiteSubsum X w (sequenceLimits X z)).toENNReal =
    ⨆ E : Finset (sequenceLimits X z), ∑ x ∈ E, (w x.1).toENNReal

-- @node: ass:pin-32
/-- For [the topological space X](hyp:X), [the second sequence-limit summation
condition](goal) is the same conversion identity: for every weight and sequence,
converting the extended-natural sum over its limits gives the supremum of finite
sums of the converted weights. -/
def pin_32 : Prop := pin_31 X

-- @node: ass:polish-local-constancy
/-- For [the topological space X](hyp:X) and [a natural-valued weight w](hyp:w),
[local constancy of the weight](goal) means that each point has a neighborhood on which
w is constant. -/
def polish_local_constancy (w : X → ℕ) : Prop := IsLocallyConstant w
end Assumptions

-- @node: def:weight
/-- On [the topological space X](hyp:X), for [an extended-natural-valued function w](hyp:w)
and [a countable basis for the topology](hyp:_secondCountable), [the weight property](goal)
requires [that the sum of w over all limits of any sequence is at most the lower limit
of its successive weights](step:1). -/
structure Weight (w : X → ℕ∞) (_secondCountable : SecondCountableTopology X) : Prop where
  inequality : Assumptions.weight_inequality X w

-- @node: def:weight-support
/-- For [a space X](hyp:X) and [an extended-natural-valued weight w](hyp:w),
[the support data](goal) consist of [the set where w is positive](step:1),
[the assertion that w is finite everywhere](step:2), and [the assertion that its
positive support is all of X](step:3). -/
def weightSupportData (w : X → ℕ∞) : Set X × Prop × Prop :=
  ({x | 0 < w x}, (∀ x, w x ≠ ⊤), {x | 0 < w x} = univ)

/-- The qualifications are intrinsic to this subtype, rather than extra core assumptions. -/
-- @node: def:preliminary
structure PreliminarySpace (w : X → ℕ) : Prop where
  qualification : ∃ F : FellSpace X,
    Weight X (fun x ↦ (w x : ℕ∞)) F.secondCountable ∧ -- @realizes w_X(weight inequality)
      ∀ x, 0 < w x -- @realizes w_X(positive natural-valued weight)

-- @node: polish_of_locallyCompact_secondCountable
/-- [Every locally compact, second-countable Hausdorff space admits a complete separable
metric inducing its topology](goal). -/
lemma polish_of_locallyCompact_secondCountable [LocallyCompactSpace X]
    [SecondCountableTopology X] [T2Space X] : PolishSpace X := by
  let K := CompactExhaustion.choice X
  let c : X → OnePoint X := (↑)
  let V : ℕ → Set (OnePoint X) := fun n ↦ (c '' K n)ᶜ
  let B := (fun s : Set X ↦ c '' s) '' TopologicalSpace.countableBasis X ∪ range V
  have hV (n : ℕ) : IsOpen (V n) :=
    OnePoint.isOpen_compl_image_coe.mpr ⟨(K.isCompact n).isClosed, K.isCompact n⟩
  have hB : TopologicalSpace.IsTopologicalBasis B := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ (⟨s, hs, rfl⟩ | ⟨n, rfl⟩)
      · exact OnePoint.isOpen_image_coe.mpr (TopologicalSpace.isOpen_of_mem_countableBasis hs)
      · exact hV n
    · intro a U ha hU
      induction a using OnePoint.rec with
      | infty =>
        obtain ⟨s, hs, hsub⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp (hU.mem_nhds ha)
        obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hs.2
        refine ⟨V n, Or.inr (mem_range_self n), OnePoint.infty_notMem_image_coe, ?_⟩
        apply Subset.trans (compl_subset_compl.mpr (image_mono hn))
        rwa [OnePoint.compl_image_coe]
      | coe x =>
        have ho : IsOpen (c ⁻¹' U) := OnePoint.continuous_coe.isOpen_preimage _ hU
        obtain ⟨s, hs, hx, hsub⟩ :=
          (TopologicalSpace.isBasis_countableBasis X).isOpen_iff.mp ho x ha
        exact ⟨c '' s, Or.inl ⟨s, hs, rfl⟩, mem_image_of_mem c hx, image_subset_iff.mpr hsub⟩
  have : SecondCountableTopology (OnePoint X) := hB.secondCountableTopology
    (((TopologicalSpace.countable_countableBasis X).image _).union (countable_range V))
  have : PolishSpace (OnePoint X) := by
    let := TopologicalSpace.metrizableSpaceMetric (OnePoint X)
    infer_instance
  have : PolishSpace (range c) := OnePoint.isOpenEmbedding_coe.isOpen_range.polishSpace
  exact OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.isClosedEmbedding.polishSpace

-- @node: lem:polish
/-- If [a positive natural-valued weight makes X a preliminary weighted space](hyp:hX)
and [the weight is locally constant](hyp:hw), [X admits a complete separable metric
inducing its topology](goal). -/
lemma polish_of_locallyConstant (w : X → ℕ) (hX : PreliminarySpace X w)
    (hw : Assumptions.polish_local_constancy X w) :
    PolishSpace X := by
  classical
  obtain ⟨F, hweight, hpos⟩ := hX.qualification
  have : SecondCountableTopology X := F.secondCountable
  have : LocallyCompactSpace X := F.locallyCompact
  have hunique (z : ℕ → X) {x y : X} (hx : Tendsto z atTop (𝓝 x))
      (hy : Tendsto z atTop (𝓝 y)) : x = y := by
    by_contra hne
    let a : sequenceLimits X z := ⟨x, hx⟩
    let b : sequenceLimits X z := ⟨y, hy⟩
    have hab : a ≠ b := fun h ↦ hne (congrArg Subtype.val h)
    have hpair : (w x : ℕ∞) + (w y : ℕ∞) ≤ finiteSubsum X (fun t ↦ (w t : ℕ∞))
        (sequenceLimits X z) := by
      simpa [finiteSubsum, Finset.sum_insert, hab, a, b] using
        (le_iSup (fun E : Finset (sequenceLimits X z) ↦ ∑ t ∈ E, (w t.1 : ℕ∞)) {a, b})
    have hlim : liminf ((fun t ↦ (w t : ℕ∞)) ∘ z) atTop = (w x : ℕ∞) := by
      change liminf (fun n ↦ (w (z n) : ℕ∞)) atTop = (w x : ℕ∞)
      have hloc : IsLocallyConstant w := hw
      rw [liminf_congr ((hx.eventually (hloc.eventually_eq x)).mono
        (fun _ h ↦ congrArg (fun n : ℕ ↦ (n : ℕ∞)) h)), liminf_const]
    have hle := hpair.trans (hweight.inequality z)
    rw [hlim, ← ENat.natCast_add, ENat.natCast_le_natCast] at hle
    exact (Nat.not_le_of_lt (Nat.lt_add_of_pos_right (hpos y))) hle
  have : T2Space X := t2_iff_nhds.mpr fun {x y} h ↦ by
    have := h
    obtain ⟨z, hz⟩ := Filter.exists_seq_tendsto (𝓝 x ⊓ 𝓝 y)
    exact hunique z (hz.mono_right inf_le_left) (hz.mono_right inf_le_right)
  exact polish_of_locallyCompact_secondCountable X


-- @node: finiteSubsum_toENNReal
/-- [Converting the unordered sum of extended-natural weights over L to an extended
nonnegative real gives the sum over L of the individually converted weights](goal). -/
lemma finiteSubsum_toENNReal (w : X → ℕ∞) (L : Set X) :
    (finiteSubsum X w L).toENNReal = ∑' x : L, (w x.1).toENNReal := by
  rw [finiteSubsum, ENNReal.tsum_eq_iSup_sum, ENat.toENNReal_iSup]
  exact iSup_congr fun E ↦ map_sum ENat.toENNRealRingHom _ E

/-- [For every weight and sequence in X, converting the extended-natural sum over all
sequence limits gives the supremum of finite sums of the converted weights](goal). -/
lemma pin_31_holds : Assumptions.pin_31 X := by
  intro w z
  rw [finiteSubsum_toENNReal, ENNReal.tsum_eq_iSup_sum]

-- keep: Preserve pin_32_holds as the proved inhabitant of ass:pin-32; the whole-paper certificate includes these proof endpoints independently of calls from its main numerical theorems.
/-- [The second sequence-limit summation condition holds: converting the extended-natural
sum over all limits gives the supremum of finite sums of converted weights](goal). -/
lemma pin_32_holds : Assumptions.pin_32 X := pin_31_holds X

end Papers.PedersenFellMooreRanks
