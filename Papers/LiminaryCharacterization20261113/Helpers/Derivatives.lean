module

public import Papers.LiminaryCharacterization20261113.Helpers.WeightedSpaces
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Order.TransfiniteIteration
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Topology.Metrizable.Urysohn

/-! # Local-constancy derivatives and ordinal invariants -/

@[expose] public section

universe u
namespace Papers.LiminaryCharacterization20261113
open Set Filter Order
open scoped Topology Cardinal Ordinal

-- @env: S1
variable {X : Type u} [TopologicalSpace X]

-- @node: def:local-constancy-locus
/-- For [an extended natural-number weight](hyp:w) on [a topological space](hyp:X) and
[a subset of that space](hyp:Y), the [local-constancy locus](goal) consists of the points
in the subset around which the weight is constant within the subset. -/
def localConstancyLocus (w : X → ℕ∞) (Y : Set X) : Set X :=
  {y | y ∈ Y ∧ ∀ᶠ z in 𝓝[Y] y, w z = w y}
  -- @realizes Y(subspace carrying the restricted weight)
  -- @realizes y(point of the subspace)
  -- @realizes Y_{\mathrm{lc}}(relative local constancy locus)

/-- Given [an extended natural-number weight](hyp:w) on [a topological space](hyp:X) and
[a subset ordered by reverse inclusion](hyp:Y), the [weight-removal operation](goal)
removes the points where the weight is locally constant relative to that subset and
returns the remaining subset, still ordered by reverse inclusion. -/
def weightRemoval (w : X → ℕ∞) (Y : OrderDual (Set X)) : OrderDual (Set X) :=
  OrderDual.toDual (OrderDual.ofDual Y \ localConstancyLocus w (OrderDual.ofDual Y))

-- @node: def:derivative
/-- For [an extended natural-number weight](hyp:w) on [a topological space](hyp:X), the
[derivative at an ordinal stage](goal) is obtained by iterating local-constancy removal
from the whole space up to [that ordinal](hyp:α), taking intersections at limit stages. -/
noncomputable def weightDerivative (w : X → ℕ∞) (α : Ordinal.{u}) : Set X :=
  OrderDual.ofDual (transfiniteIterate (weightRemoval w) α (OrderDual.toDual Set.univ))
  -- @realizes \partial_\alpha(transfinite local-constancy derivative)

/-- For [an extended natural-number weight](hyp:w) on [a topological space](hyp:X) and
[an ordinal stage](hyp:α), the [stratum at that stage](goal) consists of the points in
that derivative that disappear from the next derivative. -/
noncomputable def weightStratum (w : X → ℕ∞) (α : Ordinal.{u}) : Set X :=
  weightDerivative w α \ weightDerivative w (α + 1)
  -- @realizes \sigma_\alpha(successive derivative difference)

-- @node: def:canonical-space-rank
/-- For [an extended natural-number weight](hyp:w) on [a topological space](hyp:X) and
[a point of that space](hyp:x), the [point order](goal) is the least ordinal whose
stratum contains the point, with value zero if there is no such ordinal. -/
noncomputable def pointOrder (w : X → ℕ∞) (x : X) : Ordinal.{u} :=
  sInf {α | x ∈ weightStratum w α}
  -- @realizes o_{(X,w)}(stratum index)

/-- For [an extended natural-number weight](hyp:w) on [a topological space](hyp:X) and
[a point of that space](hyp:x), the [point rank](goal) is the ordinal product of the first
infinite ordinal and the point's order, in that order, followed by ordinal addition of its weight
converted to a natural number; an infinite weight is converted to zero. -/
noncomputable def pointRank (w : X → ℕ∞) (x : X) : Ordinal.{u} :=
  omegaMul (pointOrder w x) + (w x).toNat
  -- @realizes r_{(X,w)}(omega times point order plus finite weight)

/-- For [an extended natural-number weight](hyp:w) on [a topological space](hyp:X), the
[space length](goal) is the least ordinal at which the derivative of the positive-weight
subspace is empty, with value zero if no such ordinal exists. -/
noncomputable def spaceLength (w : X → ℕ∞) : Ordinal.{u} :=
  sInf {α | weightDerivative (fun x : Function.support w => w x.1) α = ∅}
  -- @realizes o(first empty derivative on positive support)

/-- For [an extended natural-number weight](hyp:w) on [a topological space](hyp:X), the
[space rank](goal) is the supremum of the point ranks computed within the positive-weight
subspace. -/
noncomputable def spaceRank (w : X → ℕ∞) : Ordinal.{u} :=
  ⨆ x : Function.support w, pointRank (fun y : Function.support w => w y.1) x
  -- @realizes r(supremum of point ranks on positive support)

-- @node: def:last-stratum
/-- For [an extended natural-number weight](hyp:w) on [a topological space](hyp:X) and
[an ordinal stratum index](hyp:β), the [last-stratum rank expression](goal) is the ordinal
product of the first infinite ordinal and that index, in that order, followed by ordinal addition of
the supremum of the natural-number weights in that stratum, with infinite weights
converted to zero. -/
noncomputable def lastStratumRank (w : X → ℕ∞) (β : Ordinal.{u}) : Ordinal.{u} :=
  omegaMul β + ⨆ x : weightStratum w β, ((w x.1).toNat : Ordinal.{u})
  -- @realizes \beta(last nonempty stratum index)

-- @node: ass:locally-constant-polish-weight
/-- For [an extended natural-number weight](hyp:w) on [a topological space](hyp:X), the
[locally constant weight property](goal) means that every point has a neighborhood on
which the weight is constant. -/
def LocallyConstantWeight (w : X → ℕ∞) : Prop := IsLocallyConstant w

/-- [Every locally compact, second-countable Hausdorff space admits a complete separable
metric inducing its topology](goal). -/
-- @node: polish_of_locallyCompact_secondCountable
lemma polish_of_locallyCompact_secondCountable [_root_.LocallyCompactSpace X]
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

-- @node: lem:locally-constant-polish
/-- If [the space is second countable, locally compact and T0, its closed subspaces are
Baire, and the weight is positive and finite and satisfies the sequence-limit weight
inequality](hyp:hX), and [the weight is locally constant](hyp:hw), then [the space is
locally compact and admits a complete separable metric inducing its topology](goal). -/
lemma polish_of_locallyConstant (w : X → ℕ∞) (hX : PreliminarySpace X w)
    (hw : LocallyConstantWeight w) : _root_.LocallyCompactSpace X ∧ PolishSpace X := by
  classical
  have : SecondCountableTopology X := hX.secondCountable
  have : _root_.LocallyCompactSpace X := hX.locallyCompact
  have hunique (z : ℕ → X) {x y : X} (hx : Tendsto z atTop (𝓝 x))
      (hy : Tendsto z atTop (𝓝 y)) : x = y := by
    by_contra hne
    let a : sequenceLimits z := ⟨x, hx⟩
    let b : sequenceLimits z := ⟨y, hy⟩
    have hab : a ≠ b := fun h ↦ hne (congrArg Subtype.val h)
    have hpair : w x + w y ≤ finiteSubsum w (sequenceLimits z) := by
      simpa [finiteSubsum, Finset.sum_insert, hab, a, b] using
        (le_iSup (fun E : Finset (sequenceLimits z) ↦ ∑ t ∈ E, w t.1) {a, b})
    have hlim : liminf (w ∘ z) atTop = w x := by
      change liminf (fun n ↦ w (z n)) atTop = w x
      have hloc : IsLocallyConstant w := hw
      have heq : (fun n ↦ w (z n)) =ᶠ[atTop] (fun _ ↦ w x) :=
        hx.eventually (hloc.eventually_eq x)
      rw [liminf_congr heq, liminf_const]
    have hle := hpair.trans (hX.inequality z)
    rw [hlim] at hle
    have hnat := ENat.toNat_le_toNat hle (hX.finite x)
    rw [ENat.toNat_add (hX.finite x) (hX.finite y)] at hnat
    have hpos : 0 < (w y).toNat := by
      have h := hX.positive y
      rw [← ENat.natCast_toNat (hX.finite y)] at h
      exact_mod_cast h
    exact (Nat.not_le_of_lt (Nat.lt_add_of_pos_right hpos)) hnat
  have : T2Space X := t2_iff_nhds.mpr fun {x y} h ↦ by
    have := h
    obtain ⟨z, hz⟩ := Filter.exists_seq_tendsto (𝓝 x ⊓ 𝓝 y)
    exact hunique z (hz.mono_right inf_le_left) (hz.mono_right inf_le_right)
  exact ⟨hX.locallyCompact, polish_of_locallyCompact_secondCountable⟩

-- @node: localConstancyLocus_iff
/-- [A point belongs to the relative local-constancy locus of a weight on a subset
exactly when it belongs to that subset and has an open neighborhood on whose intersection
with the subset the weight equals its value at the point](goal). -/
lemma localConstancyLocus_iff (w : X → ℕ∞) (Y : Set X) (x : X) :
    x ∈ localConstancyLocus w Y ↔ x ∈ Y ∧
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y, y ∈ U ∩ Y → w y = w x := by
  change (x ∈ Y ∧ {z | w z = w x} ∈ 𝓝[Y] x) ↔ _
  rw [mem_nhdsWithin]
  rfl

-- @node: derivative_weight_sublevel_isClosed
/-- If [the space is second countable, locally compact and T0, its closed subspaces are
Baire, and the weight is positive and finite and satisfies the sequence-limit weight
inequality](hyp:hX), then [the points whose natural-number weight is at most any given
natural-number threshold form a closed set](goal). -/
lemma derivative_weight_sublevel_isClosed (w : X → ℕ∞)
    (hX : PreliminarySpace X w) (n : ℕ) : IsClosed {x | (w x).toNat ≤ n} := by
  classical
  have : SecondCountableTopology X := hX.secondCountable
  apply isSeqClosed_iff_isClosed.mp
  intro z x hz hx
  have hsingle : w x ≤ finiteSubsum w (sequenceLimits z) := by
    exact le_iSup_of_le ({⟨x, hx⟩} : Finset (sequenceLimits z)) (by simp)
  have hlim : liminf (w ∘ z) atTop ≤ (n : ℕ∞) := by
    apply Filter.liminf_le_of_frequently_le'
    exact Filter.Eventually.frequently (Filter.Eventually.of_forall fun k ↦ by
      change w (z k) ≤ (n : ℕ∞)
      rw [← ENat.natCast_toNat (hX.finite (z k))]
      exact_mod_cast (show (w (z k)).toNat ≤ n from hz k))
  exact ENat.toNat_le_of_le_natCast (hsingle.trans ((hX.inequality z).trans hlim))

-- @node: localConstancyLocus_isOpen_subtype
/-- [The points where a weight is locally constant relative to a subset form an open
set in the topology of that subset](goal). -/
lemma localConstancyLocus_isOpen_subtype (w : X → ℕ∞) (Y : Set X) :
    IsOpen {y : Y | (y : X) ∈ localConstancyLocus w Y} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨hxY, U, hU, hxU, hconst⟩ := (localConstancyLocus_iff w Y x.1).mp hx
  filter_upwards [(hU.preimage continuous_subtype_val).mem_nhds hxU] with y hy
  apply (localConstancyLocus_iff w Y y.1).mpr
  exact ⟨y.2, U, hU, hy, fun z hz ↦ (hconst z hz).trans (hconst y ⟨hy, y.2⟩).symm⟩

-- @node: derivative_step_isClosed
/-- If [a subset is closed](hyp:hY), then [removing the points where the weight is
locally constant relative to that subset leaves a closed set in the ambient space](goal). -/
lemma derivative_step_isClosed (w : X → ℕ∞) (Y : Set X) (hY : IsClosed Y) :
    IsClosed (Y \ localConstancyLocus w Y) := by
  have hrel : IsClosed {y : Y | (y : X) ∉ localConstancyLocus w Y} := by
    change IsClosed ({y : Y | (y : X) ∈ localConstancyLocus w Y}ᶜ)
    exact (localConstancyLocus_isOpen_subtype w Y).isClosed_compl
  let f : Y → X := Subtype.val
  have hEmb : Topology.IsClosedEmbedding f := Topology.IsClosedEmbedding.subtypeVal hY
  have hmap : IsClosedMap f := hEmb.isClosedMap
  have hclosed : IsClosed
      (f '' {y : Y | (y : X) ∉ localConstancyLocus w Y}) :=
    hmap _ hrel
  have himage :
      f '' {y : Y | (y : X) ∉ localConstancyLocus w Y} =
        Y \ localConstancyLocus w Y := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hxY, hxNot⟩
      exact ⟨⟨x, hxY⟩, hxNot, rfl⟩
  rwa [← himage]

-- @node: weightDerivative_zero
/-- [The weight derivative at stage zero is the whole space](goal). -/
lemma weightDerivative_zero (w : X → ℕ∞) : weightDerivative w 0 = univ := by
  unfold weightDerivative
  rw [show (0 : Ordinal.{u}) = ⊥ from rfl, transfiniteIterate_bot]
  rfl

-- @node: weightDerivative_succ
/-- [The weight derivative at the next ordinal stage is the current derivative with
its relative local-constancy locus removed](goal). -/
lemma weightDerivative_succ (w : X → ℕ∞) (α : Ordinal.{u}) :
    weightDerivative w (α + 1) =
      weightDerivative w α \ localConstancyLocus w (weightDerivative w α) := by
  unfold weightDerivative
  rw [show α + 1 = Order.succ α from rfl,
    transfiniteIterate_succ _ _ _ (not_isMax α)]
  rfl

-- @node: weightDerivative_limit
/-- At [a nonzero limit ordinal](hyp:hα), [the weight derivative is the intersection
of the derivatives at all earlier ordinal stages](goal). -/
lemma weightDerivative_limit (w : X → ℕ∞) (α : Ordinal.{u})
    (hα : Order.IsSuccLimit α) :
    weightDerivative w α = ⋂ β : Iio α, weightDerivative w β.1 := by
  unfold weightDerivative
  rw [transfiniteIterate_limit _ _ _ hα]
  rfl

-- @node: weightStratum_eq_localConstancyLocus
/-- [The stratum at an ordinal stage is exactly the local-constancy locus of the weight
relative to the derivative at that stage](goal). -/
lemma weightStratum_eq_localConstancyLocus (w : X → ℕ∞) (α : Ordinal.{u}) :
    weightStratum w α = localConstancyLocus w (weightDerivative w α) := by
  rw [weightStratum, weightDerivative_succ]
  exact sdiff_sdiff_eq_self (fun _ hx ↦ hx.1)

-- @node: weightDerivative_isClosed
/-- [Every ordinal-stage weight derivative is closed in the ambient space](goal). -/
lemma weightDerivative_isClosed (w : X → ℕ∞) (α : Ordinal.{u}) :
    IsClosed (weightDerivative w α) := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [weightDerivative_zero]; exact isClosed_univ
  | add_one α ih => rw [weightDerivative_succ]; exact derivative_step_isClosed w _ ih
  | limit α hα ih =>
      rw [weightDerivative_limit w α hα]
      exact isClosed_iInter fun β ↦ ih β.1 β.2

omit [TopologicalSpace X] in
-- @node: exists_max_nat_on_set
/-- If [a subset is nonempty](hyp:hne) and [a natural-number-valued function is bounded
above there by a fixed natural number](hyp:hbound), then [some point of the subset attains
the largest value of the function on that subset](goal). -/
lemma exists_max_nat_on_set (w : X → ℕ) (S : Set X) (n : ℕ)
    (hne : S.Nonempty) (hbound : ∀ x ∈ S, w x ≤ n) :
    ∃ x ∈ S, ∀ y ∈ S, w y ≤ w x := by
  induction n generalizing S with
  | zero =>
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, fun y hy => ?_⟩
    have hxy := hbound y hy
    have hxx := hbound x hx
    omega
  | succ n ih =>
    by_cases htop : ∃ x ∈ S, w x = n + 1
    · obtain ⟨x, hx, hxw⟩ := htop
      exact ⟨x, hx, fun y hy => by rw [hxw]; exact hbound y hy⟩
    · have hbound' : ∀ x ∈ S, w x ≤ n := by
        intro x hx
        have hxle := hbound x hx
        by_contra hxnot
        have hge : n + 1 ≤ w x := by omega
        exact htop ⟨x, hx, le_antisymm hxle hge⟩
      exact ih S hne hbound'

-- @node: localConstancyLocus_nonempty_of_nonempty_closed
/-- If [the space is second countable, locally compact and T0, its closed subspaces are
Baire, and the weight is positive and finite and satisfies the sequence-limit weight
inequality](hyp:hX), then every [closed subset](hyp:hY) that is [nonempty](hyp:hYne)
[contains a point around which the weight is constant relative to that subset](goal). -/
lemma localConstancyLocus_nonempty_of_nonempty_closed
    (w : X → ℕ∞) (hX : PreliminarySpace X w) (Y : Set X)
    (hY : IsClosed Y) (hYne : Y.Nonempty) :
    (localConstancyLocus w Y).Nonempty := by
  classical
  let : SecondCountableTopology X := hX.secondCountable
  let : BaireSpace Y := hX.hereditarilyBaire Y hY
  have hYne' : Nonempty Y := by
    obtain ⟨x, hx⟩ := hYne
    exact ⟨⟨x, hx⟩⟩
  let : Nonempty Y := hYne'
  let v : X → ℕ := fun x ↦ (w x).toNat
  have hv (x : X) : (v x : ℕ∞) = w x := ENat.natCast_toNat (hX.finite x)
  have hclosed (n : ℕ) : IsClosed {y : Y | v y ≤ n} := by
    have hc := derivative_weight_sublevel_isClosed w hX n
    exact hc.preimage continuous_subtype_val
  have hcover : (⋃ n : ℕ, {y : Y | v y ≤ n}) = (Set.univ : Set Y) := by
    ext y
    simp only [mem_iUnion, mem_ofPred, mem_univ]
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨v y, le_rfl⟩
  obtain ⟨n, x, hxint⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  have hIntOpen : IsOpen (interior {y : Y | v y ≤ n}) := isOpen_interior
  obtain ⟨O, hOopen, hOpre⟩ := isOpen_induced_iff.mp hIntOpen
  have hxO : (x : Y) ∈ (Subtype.val : Y → X) ⁻¹' O := by
    rw [hOpre]
    exact hxint
  have hVne : (O ∩ Y).Nonempty := ⟨x, hxO, x.property⟩
  have hVbound : ∀ y ∈ O ∩ Y, v y ≤ n := by
    intro y hy
    let y' : Y := ⟨y, hy.2⟩
    have hyO : y' ∈ (Subtype.val : Y → X) ⁻¹' O := hy.1
    rw [hOpre] at hyO
    exact (interior_subset : interior ({z : Y | v z ≤ n} : Set Y) ⊆
      {z : Y | v z ≤ n}) hyO
  obtain ⟨a, ha, hmax⟩ := exists_max_nat_on_set v (O ∩ Y) n hVne hVbound
  simp only [localConstancyLocus_iff, Set.nonempty_def]
  by_cases hzero : v a = 0
  · refine ⟨a, ha.2, O, hOopen, ha.1, ?_⟩
    intro y hy
    have hmaxy := hmax y ⟨hy.1, hy.2⟩
    exact (hv y).symm.trans ((congrArg (fun k : ℕ ↦ (k : ℕ∞)) (by omega : v y = v a)).trans (hv a))
  · let U := O ∩ {y | v y ≤ v a - 1}ᶜ
    have haU : a ∈ U := by
      refine ⟨ha.1, ?_⟩
      change ¬ v a ≤ v a - 1
      omega
    have hUopen : IsOpen U :=
      hOopen.inter (derivative_weight_sublevel_isClosed w hX (v a - 1)).isOpen_compl
    refine ⟨a, ha.2, U, hUopen, haU, ?_⟩
    intro y hy
    have hmaxy := hmax y ⟨hy.1.1, hy.2⟩
    have hlow : ¬ v y ≤ v a - 1 := hy.1.2
    exact (hv y).symm.trans ((congrArg (fun k : ℕ ↦ (k : ℕ∞)) (by omega : v y = v a)).trans (hv a))

-- @node: weightDerivative_antitone
/-- [As the ordinal stage increases, the weight derivatives decrease by inclusion](goal). -/
lemma weightDerivative_antitone (w : X → ℕ∞) : Antitone (weightDerivative w) := by
  exact monotone_transfiniteIterate (weightRemoval w) (OrderDual.toDual univ)
    (fun _ ↦ sdiff_subset)

-- @node: weightStratum_nonempty_of_derivative_nonempty
/-- If [the space is second countable, locally compact and T0, its closed subspaces are
Baire, and the weight is positive and finite and satisfies the sequence-limit weight
inequality](hyp:hX), and [the derivative at an ordinal stage is nonempty](hyp:hα), then
[the stratum at that same stage is nonempty](goal). -/
lemma weightStratum_nonempty_of_derivative_nonempty
    (w : X → ℕ∞) (hX : PreliminarySpace X w) (α : Ordinal.{u})
    (hα : (weightDerivative w α).Nonempty) :
    (weightStratum w α).Nonempty := by
  rw [weightStratum_eq_localConstancyLocus]
  exact localConstancyLocus_nonempty_of_nonempty_closed w hX _
    (weightDerivative_isClosed w α) hα

-- @node: exists_basis_meeting_stratum_disjoint_next
/-- In a second-countable space, if [a weight stratum is nonempty](hyp:hα), then
[some member of the chosen countable topological basis meets that stratum and is
disjoint from the next derivative](goal). -/
lemma exists_basis_meeting_stratum_disjoint_next
    [SecondCountableTopology X] (w : X → ℕ∞) (α : Ordinal.{u})
    (hα : (weightStratum w α).Nonempty) :
    ∃ b ∈ TopologicalSpace.countableBasis X,
      (b ∩ weightStratum w α).Nonempty ∧
        b ∩ weightDerivative w (α + 1) = ∅ := by
  classical
  obtain ⟨x, hx⟩ := hα
  have hxStratum := hx
  rw [weightStratum_eq_localConstancyLocus w α] at hx
  have hxLC := hx
  obtain ⟨hxD, U, hU, hxU, hconst⟩ := (localConstancyLocus_iff _ _ _).mp hxLC
  obtain ⟨b, hb, hxb, hbU⟩ :=
    (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open hxU hU
  refine ⟨b, hb, ⟨x, ⟨hxb, hxStratum⟩⟩, ?_⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  rcases hy with ⟨hyb, hyNext⟩
  have hyU : y ∈ U := hbU hyb
  rw [weightDerivative_succ] at hyNext
  obtain ⟨hyD, hyNot⟩ := hyNext
  have hyconst : w y = w x := hconst y ⟨hyU, hyD⟩
  have hyLC : y ∈ localConstancyLocus w (weightDerivative w α) := by
    apply (localConstancyLocus_iff _ _ _).mpr
    refine ⟨hyD, U, hU, hyU, ?_⟩
    intro z hz
    exact (hconst z hz).trans hyconst.symm
  exact hyNot hyLC

-- @node: weightDerivative_exhausts_countable
/-- If [the space is second countable, locally compact and T0, its closed subspaces are
Baire, and the weight is positive and finite and satisfies the sequence-limit weight
inequality](hyp:hX), then [the weight derivative is empty at some ordinal stage with
at most countably many predecessors](goal). -/
lemma weightDerivative_exhausts_countable (w : X → ℕ∞) (hX : PreliminarySpace X w) :
    ∃ α : Ordinal.{u}, α.card ≤ Cardinal.aleph0 ∧ weightDerivative w α = ∅ := by
  classical
  let : SecondCountableTopology X := hX.secondCountable
  let S : Set (Ordinal.{u}) := {α | (weightStratum w α).Nonempty}
  have hS : S.Countable := by
    let chooseBasis : (a : S) → {b : Set X // b ∈ TopologicalSpace.countableBasis X} :=
      fun a => by
        let h := exists_basis_meeting_stratum_disjoint_next w a.1 a.2
        exact ⟨Classical.choose h, (Classical.choose_spec h).1⟩
    have hmeet (a : S) :
        ((chooseBasis a).1 ∩ weightStratum w a.1).Nonempty := by
      let h := exists_basis_meeting_stratum_disjoint_next w a.1 a.2
      exact (Classical.choose_spec h).2.1
    have hdisjoint (a : S) :
        (chooseBasis a).1 ∩ weightDerivative w (a.1 + 1) = ∅ := by
      let h := exists_basis_meeting_stratum_disjoint_next w a.1 a.2
      exact (Classical.choose_spec h).2.2
    have hinj : Function.Injective chooseBasis := by
      intro a c hac
      by_contra hne
      have hneval : a.1 ≠ c.1 := by
        intro heq
        exact hne (Subtype.ext heq)
      have hval : (chooseBasis a).1 = (chooseBasis c).1 := congrArg Subtype.val hac
      rcases lt_or_gt_of_ne hneval with hlt | hgt
      · obtain ⟨x, hx⟩ := hmeet c
        have hxD : x ∈ weightDerivative w c.1 := hx.2.1
        have hxLower : x ∈ weightDerivative w (a.1 + 1) :=
          weightDerivative_antitone w (add_one_le_of_lt hlt) hxD
        have hxBasis : x ∈ (chooseBasis a).1 := by
          rw [hval]
          exact hx.1
        have hcontra : x ∈ (chooseBasis a).1 ∩ weightDerivative w (a.1 + 1) :=
          ⟨hxBasis, hxLower⟩
        rw [hdisjoint a] at hcontra
        exact hcontra
      · obtain ⟨x, hx⟩ := hmeet a
        have hxD : x ∈ weightDerivative w a.1 := hx.2.1
        have hxLower : x ∈ weightDerivative w (c.1 + 1) :=
          weightDerivative_antitone w (add_one_le_of_lt hgt) hxD
        have hxBasis : x ∈ (chooseBasis c).1 := by
          rw [← hval]
          exact hx.1
        have hcontra : x ∈ (chooseBasis c).1 ∩ weightDerivative w (c.1 + 1) :=
          ⟨hxBasis, hxLower⟩
        rw [hdisjoint c] at hcontra
        exact hcontra
    let : Countable {b : Set X // b ∈ TopologicalSpace.countableBasis X} :=
      (TopologicalSpace.countable_countableBasis X).to_subtype
    have : Countable S := hinj.countable
    exact Set.to_countable S
  let : Countable S := hS.to_subtype
  have hpredCount (a : S) : (Set.Iio a.1).Countable := by
    have hDa : (weightDerivative w a.1).Nonempty := by
      obtain ⟨x, hx⟩ := a.2
      exact ⟨x, hx.1⟩
    let f : Set.Iio a.1 → S := fun β =>
      ⟨β.1, weightStratum_nonempty_of_derivative_nonempty w hX β.1
        ⟨Classical.choose hDa,
          weightDerivative_antitone w (le_of_lt β.2) (Classical.choose_spec hDa)⟩⟩
    have hf : Function.Injective f := by
      intro β γ h
      apply Subtype.ext
      simpa [f] using congrArg Subtype.val h
    let : Countable (Set.Iio a.1) := hf.countable
    exact Set.to_countable (Set.Iio a.1)
  have hcard (a : S) : a.1.card ≤ Cardinal.aleph0 := by
    have h := (hpredCount a).le_aleph0
    rw [Cardinal.mk_Iio_ordinal] at h
    exact Cardinal.lift_le_aleph0.mp h
  have hsucc (a : S) : a.1 + 1 < ω₁ := by
    rw [Cardinal.lt_omega_iff_card_lt, Cardinal.lt_aleph_one_iff, Ordinal.card_add_one]
    by_cases heq : a.1.card = Cardinal.aleph0
    · rw [heq, Cardinal.add_one_eq (le_rfl : Cardinal.aleph0 ≤ Cardinal.aleph0)]
    · have hlt : a.1.card < Cardinal.aleph0 := lt_of_le_of_ne (hcard a) heq
      exact (Cardinal.add_one_lt_of_lt (le_rfl : Cardinal.aleph0 ≤ Cardinal.aleph0) hlt).le
  let γ : Ordinal.{u} := ⨆ a : S, a.1 + 1
  have hγlt : γ < ω₁ := by
    apply Ordinal.iSup_lt_omega_one
    exact hsucc
  have hempty : weightDerivative w γ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hstr : (weightStratum w γ).Nonempty :=
      weightStratum_nonempty_of_derivative_nonempty w hX γ ⟨x, hx⟩
    have hle : γ + 1 ≤ γ := by
      change (⟨γ, hstr⟩ : S).1 + 1 ≤ ⨆ a : S, a.1 + 1
      exact Ordinal.le_iSup (fun a : S => a.1 + 1) ⟨γ, hstr⟩
    exact (not_le_of_gt (lt_add_one γ)) hle
  have hγcard : γ.card ≤ Cardinal.aleph0 := by
    rw [Cardinal.lt_omega_iff_card_lt, Cardinal.lt_aleph_one_iff] at hγlt
    exact hγlt
  exact ⟨γ, hγcard, hempty⟩

-- @node: locallyCompact_polish_of_locallyClosed_locallyConstant
/-- If [the ambient space is second countable, locally compact and T0, its closed
subspaces are Baire, and the weight is positive and finite and satisfies the
sequence-limit weight inequality](hyp:hX), [a subset is the intersection of an open
set and a closed set](hyp:hS), and [the weight restricted to that subset is locally
constant](hyp:hloc), then [the subset is locally compact and admits a complete separable
metric inducing its subspace topology](goal). -/
lemma locallyCompact_polish_of_locallyClosed_locallyConstant (w : X → ℕ∞)
    (hX : PreliminarySpace X w) (S : Set X) (hS : IsLocallyClosed S)
    (hloc : IsLocallyConstant (fun x : S ↦ w x.1)) :
    _root_.LocallyCompactSpace S ∧ PolishSpace S := by
  classical
  have : SecondCountableTopology X := hX.secondCountable
  have : _root_.LocallyCompactSpace X := hX.locallyCompact
  have : _root_.LocallyCompactSpace S := hS.locallyCompactSpace
  have huniq (z : ℕ → S) {x y : S} (hx : Tendsto z atTop (𝓝 x))
      (hy : Tendsto z atTop (𝓝 y)) : x = y := by
    by_contra hne
    let z' : ℕ → X := fun n ↦ (z n).1
    have hx' : Tendsto z' atTop (𝓝 x.1) :=
      (continuous_subtype_val.tendsto x).comp hx
    have hy' : Tendsto z' atTop (𝓝 y.1) :=
      (continuous_subtype_val.tendsto y).comp hy
    let a : sequenceLimits z' := ⟨x.1, hx'⟩
    let b : sequenceLimits z' := ⟨y.1, hy'⟩
    have hxy : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
    have hab : a ≠ b := fun h ↦ hxy (congrArg (fun t : sequenceLimits z' ↦ t.1) h)
    have hpair : w x.1 + w y.1 ≤ finiteSubsum w (sequenceLimits z') := by
      simpa [finiteSubsum, Finset.sum_insert, hab, a, b] using
        (le_iSup (fun E : Finset (sequenceLimits z') ↦ ∑ t ∈ E, w t.1) {a, b})
    have hlim : liminf (w ∘ z') atTop = w x.1 := by
      change liminf (fun n ↦ w (z n).1) atTop = w x.1
      have heq : (fun n ↦ w (z n).1) =ᶠ[atTop] (fun _ ↦ w x.1) :=
        hx.eventually (hloc.eventually_eq x)
      rw [liminf_congr heq, liminf_const]
    have hle := hpair.trans (hX.inequality z')
    rw [hlim] at hle
    have hnat := ENat.toNat_le_toNat hle (hX.finite x.1)
    rw [ENat.toNat_add (hX.finite x.1) (hX.finite y.1)] at hnat
    have hpos : 0 < (w y.1).toNat := by
      have h := hX.positive y.1
      rw [← ENat.natCast_toNat (hX.finite y.1)] at h
      exact_mod_cast h
    exact (Nat.not_le_of_lt (Nat.lt_add_of_pos_right hpos)) hnat
  have : T2Space S := t2_iff_nhds.mpr fun {x y} h ↦ by
    have := h
    obtain ⟨z, hz⟩ := Filter.exists_seq_tendsto (𝓝 x ⊓ 𝓝 y)
    exact huniq z (hz.mono_right inf_le_left) (hz.mono_right inf_le_right)
  exact ⟨inferInstance, polish_of_locallyCompact_secondCountable⟩

-- @node: weightStratum_isLocallyClosed
/-- [Every ordinal-stage weight stratum is the intersection of an open set and a closed
set in the ambient space](goal). -/
lemma weightStratum_isLocallyClosed (w : X → ℕ∞) (α : Ordinal.{u}) :
    IsLocallyClosed (weightStratum w α) := by
  let D := weightDerivative w α
  have hlocalOpen : IsOpen {x : D | x.1 ∈ weightStratum w α} := by
    rw [weightStratum_eq_localConstancyLocus]
    exact localConstancyLocus_isOpen_subtype w D
  obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.mp hlocalOpen
  refine ⟨U, D, hU, weightDerivative_isClosed w α, ?_⟩
  ext x
  constructor
  · intro hx
    have hxD : x ∈ D := hx.1
    have hxU : (⟨x, hxD⟩ : D) ∈ Subtype.val ⁻¹' U := by
      rw [hpre]
      exact hx
    exact ⟨hxU, hxD⟩
  · rintro ⟨hxU, hxD⟩
    have hx' : (⟨x, hxD⟩ : D) ∈ Subtype.val ⁻¹' U := hxU
    rw [hpre] at hx'
    exact hx'

-- @node: weightStratum_isLocallyConstant
/-- [The weight restricted to any ordinal-stage stratum is locally constant in that
stratum's subspace topology](goal). -/
lemma weightStratum_isLocallyConstant (w : X → ℕ∞) (α : Ordinal.{u}) :
    IsLocallyConstant (fun x : weightStratum w α ↦ w x.1) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hxlocal : x.1 ∈ localConstancyLocus w (weightDerivative w α) := by
    rw [← weightStratum_eq_localConstancyLocus]
    exact x.2
  obtain ⟨_, U, hU, hxU, hconst⟩ := (localConstancyLocus_iff _ _ _).mp hxlocal
  filter_upwards [(hU.preimage continuous_subtype_val).mem_nhds hxU] with y hy
  exact hconst y.1 ⟨hy, y.2.1⟩

-- @node: lem:exhaustion
/-- If [the space is second countable, locally compact and T0, its closed subspaces are
Baire, and the weight is positive and finite and satisfies the sequence-limit weight
inequality](hyp:hX), then [some derivative before the first uncountable ordinal is empty,
and every ordinal-stage stratum is locally compact, admits a complete separable metric
inducing its topology, and has locally constant restricted weight](goal). -/
lemma derivative_exhausts (w : X → ℕ∞) (hX : PreliminarySpace X w) :
    (∃ α < omegaOne, weightDerivative w α = ∅) ∧
    ∀ α : Ordinal.{u}, _root_.LocallyCompactSpace (weightStratum w α) ∧
      PolishSpace (weightStratum w α) ∧
      IsLocallyConstant (fun x : weightStratum w α => w x.1) := by
  constructor
  · obtain ⟨α, hα, hempty⟩ := weightDerivative_exhausts_countable w hX
    refine ⟨α, ?_, hempty⟩
    change α < (Cardinal.aleph 1).ord
    rw [Cardinal.ord_aleph]
    exact Cardinal.lt_omega_iff_card_lt.mpr
      (Cardinal.lt_aleph_one_iff.mpr hα)
  · intro α
    have hloc := weightStratum_isLocallyConstant w α
    obtain ⟨hlc, hpolish⟩ := locallyCompact_polish_of_locallyClosed_locallyConstant w hX
      (weightStratum w α) (weightStratum_isLocallyClosed w α) hloc
    exact ⟨hlc, hpolish, hloc⟩

end Papers.LiminaryCharacterization20261113
