module
public import Papers.PedersenFellMooreRanks.Helpers.WeightedSpaces
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Ordinal.FixedPointApproximants
public import Mathlib.SetTheory.Ordinal.Exponential

/-!
# Transfinite local-constancy derivatives
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open Filter Set Ordinal Order
open scoped Topology Cardinal Ordinal
-- @env: S1
variable {X : Type u} [TopologicalSpace X]

/-- The [restricted weight](goal) of [a point of the subset](hyp:y) is its original
weight under [the natural-number-valued weight function](hyp:w), restricted to
[that subset](hyp:Y).
@realizes \omega(the first infinite ordinal, on the left of multiplication) -/
def restrictedWeight (w : X → ℕ) (Y : Set X) (y : Y) : ℕ :=
  w y.1 -- @realizes w_Y(inherited weight on the subtype Y)

-- @node: def:local-constancy-locus
/-- For [a natural-number-valued weight function](hyp:w) and [a subset of the space](hyp:Y),
the [local constancy locus](goal) consists of points that [belong to the subset](step:1)
and [have an open neighborhood on whose intersection with the subset the weight equals
the weight at that point](step:2). -/
def localConstancyLocus (w : X → ℕ) (Y : Set X) : Set X := -- @realizes Y(subspace of X)
  {x | x ∈ Y ∧ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ y, y ∈ U ∩ Y → w y = w x} -- @realizes Y_\mathrm{lc}(relative local constancy)

-- @node: weightRemoval_monotone
/-- For [a natural-number-valued weight function](hyp:w), [removing the local constancy
locus preserves inclusion between subsets](goal). -/
lemma weightRemoval_monotone (w : X → ℕ) :
    Monotone (fun Y : Set X ↦ Y \ localConstancyLocus w Y) := by
  rintro A B hAB x ⟨hx, hn⟩
  refine ⟨hAB hx, ?_⟩
  rintro ⟨_, U, hU, hxU, hconst⟩
  exact hn ⟨hx, U, hU, hxU, fun y hy ↦ hconst y ⟨hy.1, hAB hy.2⟩⟩

/-- For [a natural-number-valued weight function](hyp:w), the [weight removal
operation](goal) sends each subset to the points outside its local constancy locus,
and preserves inclusion. -/
def weightRemoval (w : X → ℕ) : Set X →o Set X :=
  ⟨fun Y ↦ Y \ localConstancyLocus w Y, weightRemoval_monotone w⟩

-- @node: def:derivative
/-- For [a natural-number-valued weight function](hyp:w), the [weight derivative](goal)
at [an ordinal stage](hyp:α) starts with the whole space, removes the local constancy
locus at each successor stage, and intersects all earlier derivatives at limit stages. -/
noncomputable def weightDerivative (w : X → ℕ)
    (α : Ordinal.{u}) : Set X := -- @realizes \alpha(ordinal derivative index)
  OrdinalApprox.gfpApprox (weightRemoval w) univ α
  -- @realizes \partial_\alpha X(transfinite weight derivative)

-- @node: def:strata
/-- For [a natural-number-valued weight function](hyp:w), the [weight stratum](goal)
at [an ordinal stage](hyp:α) consists of the points in that stage's derivative that
are absent from the next derivative. -/
noncomputable def weightStratum (w : X → ℕ) (α : Ordinal.{u}) : Set X :=
  weightDerivative w α \ weightDerivative w (α + 1)
  -- @realizes \sigma_\alpha X(successive derivative difference)

/-- For [a natural-number-valued weight function](hyp:w) and [a point of the space](hyp:x),
the [point order](goal) is the infimum of the ordinal stages whose strata contain the point. -/
noncomputable def pointOrder (w : X → ℕ) (x : X) : Ordinal.{u} :=
  sInf {α | x ∈ weightStratum w α} -- @realizes o_X(x)(least stratum stage)

/-- For [a natural-number-valued weight function](hyp:w) and [a point of the space](hyp:x),
the [point rank](goal) is the first infinite ordinal multiplied on the right by the
point's order, followed by ordinal addition of its weight.

@realizes \omega(the first infinite ordinal, on the left of multiplication)
-/
noncomputable def pointRank (w : X → ℕ) (x : X) : Ordinal.{u} :=
  omega0 * pointOrder w x + (w x : Ordinal.{u}) -- @realizes r_X(x)(ordinal rank formula)

/-- For [a natural-number-valued weight function](hyp:w), the [space order](goal)
is the infimum of the ordinal stages at which the weight derivative is empty. -/
noncomputable def spaceOrder (w : X → ℕ) : Ordinal.{u} :=
  sInf {α | weightDerivative w α = ∅} -- @realizes o(X)(least empty derivative)

/-- For [a natural-number-valued weight function](hyp:w), the [space rank](goal)
is the supremum of the ranks of all points in the space. -/
noncomputable def spaceRank (w : X → ℕ) : Ordinal.{u} :=
  ⨆ x, pointRank w x -- @realizes r(X)(supremum of point ranks)

private lemma derivative_weight_sublevel_isClosed (w : X → ℕ)
    (hX : PreliminarySpace X w) (n : ℕ) : IsClosed {x | w x ≤ n} := by
  classical
  obtain ⟨F, hw, _⟩ := hX.qualification
  haveI : SecondCountableTopology X := F.secondCountable
  apply isSeqClosed_iff_isClosed.mp
  intro z x hz hx
  have hsingle : (w x : ℕ∞) ≤ finiteSubsum X (fun y ↦ (w y : ℕ∞))
      (sequenceLimits X z) := by
    let a : sequenceLimits X z := ⟨x, hx⟩
    simpa [finiteSubsum, a] using
      (le_iSup (fun E : Finset (sequenceLimits X z) ↦ ∑ y ∈ E, (w y.1 : ℕ∞)) {a})
  have hlim : Filter.liminf ((fun y ↦ (w y : ℕ∞)) ∘ z) Filter.atTop ≤ (n : ℕ∞) :=
    Filter.liminf_le_of_frequently_le' (Filter.Eventually.frequently
      (Filter.Eventually.of_forall fun k ↦ by
        change (w (z k) : ℕ∞) ≤ (n : ℕ∞)
        exact_mod_cast (show w (z k) ≤ n from hz k)))
  exact_mod_cast hsingle.trans ((hw.inequality z).trans hlim)

private lemma localConstancyLocus_isOpen_subtype (w : X → ℕ) (Y : Set X) :
    IsOpen {y : Y | (y : X) ∈ localConstancyLocus w Y} := by
  classical
  let I := {x : X // x ∈ localConstancyLocus w Y}
  have hprop (x : I) :
      ∃ U : Set X, IsOpen U ∧ (x : X) ∈ U ∧ ∀ y, y ∈ U ∩ Y → w y = w x := by
    rcases x.property with ⟨_, hx⟩
    exact hx
  let U : I → Set X := fun x => Classical.choose (hprop x)
  have hU (x : I) : IsOpen (U x) ∧ (x : X) ∈ U x ∧
      ∀ y, y ∈ U x ∩ Y → w y = w x := Classical.choose_spec (hprop x)
  let V := ⋃ x : I, U x
  have hVopen : IsOpen V := isOpen_iUnion fun x => (hU x).1
  have hV : V ∩ Y = localConstancyLocus w Y := by
    ext z
    constructor
    · rintro ⟨hzV, hzY⟩
      rcases mem_iUnion.mp hzV with ⟨x, hx⟩
      refine ⟨hzY, U x, (hU x).1, hx, ?_⟩
      intro y hy
      exact ((hU x).2.2 y hy).trans ((hU x).2.2 z ⟨hx, hzY⟩).symm
    · rintro ⟨hzY, W, hW, hzW, hconst⟩
      refine ⟨mem_iUnion.mpr ⟨⟨z, ⟨hzY, W, hW, hzW, hconst⟩⟩,
        (hU ⟨z, ⟨hzY, W, hW, hzW, hconst⟩⟩).2.1⟩, hzY⟩
  change IsOpen[TopologicalSpace.induced (Subtype.val : Y → X)
      (inferInstance : TopologicalSpace X)]
    {y : Y | (y : X) ∈ localConstancyLocus w Y}
  rw [isOpen_induced_iff]
  refine ⟨V, hVopen, ?_⟩
  ext z
  change z.1 ∈ V ↔ z.1 ∈ localConstancyLocus w Y
  have hVmem : z.1 ∈ V ∩ Y ↔ z.1 ∈ localConstancyLocus w Y := by rw [hV]
  constructor
  · intro hz
    exact hVmem.mp ⟨hz, z.2⟩
  · intro hz
    exact (hVmem.mpr hz).1

private lemma derivative_step_isClosed (w : X → ℕ) (Y : Set X) (hY : IsClosed Y) :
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

private lemma weightDerivative_succ (w : X → ℕ) (α : Ordinal.{u}) :
    weightDerivative w (α + 1) =
      weightDerivative w α \ localConstancyLocus w (weightDerivative w α) := by
  unfold weightDerivative
  rw [OrdinalApprox.gfpApprox_add_one (weightRemoval w) (subset_univ _) α]
  rfl

-- @node: weightStratum_eq_localConstancyLocus
/-- For [a natural-number-valued weight function](hyp:w) and [an ordinal stage](hyp:α),
[the stratum is exactly the local constancy locus within that stage's derivative](goal). -/
lemma weightStratum_eq_localConstancyLocus (w : X → ℕ) (α : Ordinal.{u}) :
    weightStratum w α = localConstancyLocus w (weightDerivative w α) := by
  unfold weightStratum weightDerivative
  rw [OrdinalApprox.gfpApprox_add_one (weightRemoval w) (subset_univ _) α]
  let Y := OrdinalApprox.gfpApprox (weightRemoval w) univ α
  change Y \ (Y \ localConstancyLocus w Y) = localConstancyLocus w Y
  exact sdiff_sdiff_eq_self (fun _ hx ↦ hx.1)

private lemma weightDerivative_isClosed (w : X → ℕ) (α : Ordinal.{u})
    (hX : PreliminarySpace X w) : IsClosed (weightDerivative w α) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    simp [weightDerivative, OrdinalApprox.gfpApprox_zero]
  | add_one α ih =>
    rw [weightDerivative_succ]
    exact derivative_step_isClosed w _ ih
  | limit α hα ih =>
    unfold weightDerivative
    rw [OrdinalApprox.gfpApprox_of_isSuccLimit (weightRemoval w) hα]
    exact isClosed_iInter fun β => ih β.1 β.2

private lemma exists_max_nat_on_set (w : X → ℕ) (S : Set X) (n : ℕ)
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

private lemma localConstancyLocus_nonempty_of_nonempty_closed
    (w : X → ℕ) (hX : PreliminarySpace X w) (Y : Set X)
    (hY : IsClosed Y) (hYne : Y.Nonempty) :
    (localConstancyLocus w Y).Nonempty := by
  classical
  obtain ⟨F, _, _⟩ := hX.qualification
  letI : SecondCountableTopology X := F.secondCountable
  letI : BaireSpace Y := F.hereditarilyBaire Y hY
  have hYne' : Nonempty Y := by
    obtain ⟨x, hx⟩ := hYne
    exact ⟨⟨x, hx⟩⟩
  letI : Nonempty Y := hYne'
  have hclosed (n : ℕ) : IsClosed {y : Y | w y ≤ n} := by
    have hc := derivative_weight_sublevel_isClosed w hX n
    exact hc.preimage continuous_subtype_val
  have hcover : (⋃ n : ℕ, {y : Y | w y ≤ n}) = (Set.univ : Set Y) := by
    ext y
    simp only [mem_iUnion, mem_setOf_eq, mem_univ]
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨w y, le_rfl⟩
  obtain ⟨n, x, hxint⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  have hIntOpen : IsOpen (interior {y : Y | w y ≤ n}) := isOpen_interior
  obtain ⟨O, hOopen, hOpre⟩ := isOpen_induced_iff.mp hIntOpen
  have hxO : (x : Y) ∈ (Subtype.val : Y → X) ⁻¹' O := by
    rw [hOpre]
    exact hxint
  have hVne : (O ∩ Y).Nonempty := ⟨x, hxO, x.property⟩
  have hVbound : ∀ y ∈ O ∩ Y, w y ≤ n := by
    intro y hy
    let y' : Y := ⟨y, hy.2⟩
    have hyO : y' ∈ (Subtype.val : Y → X) ⁻¹' O := hy.1
    rw [hOpre] at hyO
    exact (interior_subset : interior ({z : Y | w z ≤ n} : Set Y) ⊆
      {z : Y | w z ≤ n}) hyO
  obtain ⟨a, ha, hmax⟩ := exists_max_nat_on_set w (O ∩ Y) n hVne hVbound
  change ∃ x, x ∈ Y ∧ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ y, y ∈ U ∩ Y → w y = w x
  by_cases hzero : w a = 0
  · refine ⟨a, ha.2, O, hOopen, ha.1, ?_⟩
    intro y hy
    have hmaxy := hmax y ⟨hy.1, hy.2⟩
    omega
  · let U := O ∩ {y | w y ≤ w a - 1}ᶜ
    have haU : a ∈ U := by
      refine ⟨ha.1, ?_⟩
      change ¬ w a ≤ w a - 1
      omega
    have hUopen : IsOpen U :=
      hOopen.inter (derivative_weight_sublevel_isClosed w hX (w a - 1)).isOpen_compl
    refine ⟨a, ha.2, U, hUopen, haU, ?_⟩
    intro y hy
    have hmaxy := hmax y ⟨hy.1.1, hy.2⟩
    have hlow : ¬ w y ≤ w a - 1 := hy.1.2
    omega

-- @node: def:definition-4
/-- For [a natural-number-valued weight function](hyp:w), the [order and rank data](goal)
collect the [point orders](step:1), [point ranks](step:2), [space order](step:3),
and [space rank](step:4). -/
noncomputable def orderRankData (w : X → ℕ) :
    (X → Ordinal.{u}) × (X → Ordinal.{u}) × Ordinal.{u} × Ordinal.{u} :=
  (pointOrder w, pointRank w, spaceOrder w, spaceRank w)

namespace Assumptions
-- @node: ass:r-oo-successor-order
/-- For [a natural-number-valued weight function](hyp:w) and [an ordinal](hyp:β),
the [successor-order condition](goal) says that the space order equals that ordinal plus one. -/
def r_oo_successor_order (w : X → ℕ) (β : Ordinal.{u}) : Prop :=
  spaceOrder w = β + 1 -- @realizes \beta(ordinal predecessor of space order)
end Assumptions

-- @node: weightDerivative_antitone
/-- For [a natural-number-valued weight function](hyp:w), [the weight derivatives
decrease by inclusion as the ordinal stage increases](goal). -/
lemma weightDerivative_antitone (w : X → ℕ) : Antitone (weightDerivative w) :=
  OrdinalApprox.gfpApprox_anti_right (weightRemoval w)

private lemma weightStratum_nonempty_of_derivative_nonempty
    (w : X → ℕ) (hX : PreliminarySpace X w) (α : Ordinal.{u})
    (hα : (weightDerivative w α).Nonempty) :
    (weightStratum w α).Nonempty := by
  rw [weightStratum_eq_localConstancyLocus]
  exact localConstancyLocus_nonempty_of_nonempty_closed w hX _
    (weightDerivative_isClosed w α hX) hα

private lemma exists_basis_meeting_stratum_disjoint_next
    [SecondCountableTopology X] (w : X → ℕ) (α : Ordinal.{u})
    (hα : (weightStratum w α).Nonempty) :
    ∃ b ∈ TopologicalSpace.countableBasis X,
      (b ∩ weightStratum w α).Nonempty ∧
        b ∩ weightDerivative w (α + 1) = ∅ := by
  classical
  obtain ⟨x, hx⟩ := hα
  have hxStratum := hx
  rw [weightStratum_eq_localConstancyLocus w α] at hx
  have hxLC := hx
  obtain ⟨hxD, U, hU, hxU, hconst⟩ := hxLC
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
    refine ⟨hyD, U, hU, hyU, ?_⟩
    intro z hz
    exact (hconst z hz).trans hyconst.symm
  exact hyNot hyLC

/-- For [a natural-number-valued weight function](hyp:w), if [the weighted space is
preliminary](hyp:hX), then [the weight derivative is empty at some countable ordinal
stage](goal). -/
lemma preliminary_derivative_exhausts (w : X → ℕ) (hX : PreliminarySpace X w) :
    ∃ α : Ordinal.{u}, α.card ≤ Cardinal.aleph0 ∧ weightDerivative w α = ∅ := by
  classical
  obtain ⟨F, _, _⟩ := hX.qualification
  letI : SecondCountableTopology X := F.secondCountable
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
    letI : Countable {b : Set X // b ∈ TopologicalSpace.countableBasis X} :=
      (TopologicalSpace.countable_countableBasis X).to_subtype
    haveI : Countable S := hinj.countable
    exact Set.to_countable S
  letI : Countable S := hS.to_subtype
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
    letI : Countable (Set.Iio a.1) := hf.countable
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

-- @node: exists_stratum_of_notMem_derivative
/-- For [a natural-number-valued weight function](hyp:w), [a point](hyp:x), and
[an ordinal stage](hyp:α), if [the point is absent from that stage's derivative](hyp:hx),
then [it belongs to a stratum at a strictly earlier stage](goal). -/
lemma exists_stratum_of_notMem_derivative (w : X → ℕ) (x : X)
    (α : Ordinal.{u}) (hx : x ∉ weightDerivative w α) :
    ∃ β < α, x ∈ weightStratum w β := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    exact False.elim (hx (by simp [weightDerivative, OrdinalApprox.gfpApprox_zero]))
  | add_one α ih =>
    by_cases h : x ∈ weightDerivative w α
    · exact ⟨α, lt_add_one α, h, hx⟩
    · obtain ⟨β, hβ, hxβ⟩ := ih h
      exact ⟨β, hβ.trans (lt_add_one α), hxβ⟩
  | limit α hα ih =>
    have heq : weightDerivative w α = ⋂ β : Iio α, weightDerivative w β :=
      OrdinalApprox.gfpApprox_of_isSuccLimit (weightRemoval w) hα
    rw [heq, mem_iInter] at hx
    push Not at hx
    obtain ⟨β, hβ⟩ := hx
    obtain ⟨γ, hγ, hxγ⟩ := ih β.1 β.2 hβ
    exact ⟨γ, hγ.trans β.2, hxγ⟩

-- @node: preliminary_stratum_exists
/-- For [a natural-number-valued weight function](hyp:w), if [the weighted space is
preliminary](hyp:hX), then [a point of the space](hyp:x) [belongs to exactly one
ordinal stratum](goal). -/
lemma preliminary_stratum_exists (w : X → ℕ) (hX : PreliminarySpace X w) (x : X) :
    ∃! α : Ordinal.{u}, x ∈ weightStratum w α := by
  obtain ⟨α, _, hα⟩ := preliminary_derivative_exhausts w hX
  obtain ⟨β, _, hβ⟩ := exists_stratum_of_notMem_derivative w x α (by simp [hα])
  refine ⟨β, hβ, fun γ hγ ↦ ?_⟩
  apply le_antisymm
  · by_contra h
    exact hβ.2 (weightDerivative_antitone w (add_one_le_of_lt (lt_of_not_ge h)) hγ.1)
  · by_contra h
    exact hγ.2 (weightDerivative_antitone w (add_one_le_of_lt (lt_of_not_ge h)) hβ.1)

-- @node: mem_weightStratum_pointOrder
/-- For [a natural-number-valued weight function](hyp:w), if [the weighted space is
preliminary](hyp:hX), then [a point of the space](hyp:x) [belongs to the stratum
indexed by its point order](goal). -/
lemma mem_weightStratum_pointOrder (w : X → ℕ) (hX : PreliminarySpace X w) (x : X) :
    x ∈ weightStratum w (pointOrder w x) := by
  obtain ⟨α, hα, hu⟩ := preliminary_stratum_exists w hX x
  have hs : {β | x ∈ weightStratum w β} = {α} :=
    Set.ext fun β ↦ ⟨fun h ↦ hu β h, fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hα⟩
  simpa only [pointOrder, hs, csInf_singleton] using hα

-- @node: mem_weightDerivative_iff_le_pointOrder
/-- For [a natural-number-valued weight function](hyp:w), if [the weighted space is
preliminary](hyp:hX), then [a point](hyp:x) and [an ordinal stage](hyp:α) satisfy:
[the point belongs to that stage's derivative if and only if the stage is no greater
than the point's order](goal). -/
lemma mem_weightDerivative_iff_le_pointOrder (w : X → ℕ) (hX : PreliminarySpace X w)
    (x : X) (α : Ordinal.{u}) : x ∈ weightDerivative w α ↔ α ≤ pointOrder w x := by
  have hx := mem_weightStratum_pointOrder w hX x
  constructor
  · intro h
    by_contra hn
    exact hx.2 (weightDerivative_antitone w (add_one_le_of_lt (lt_of_not_ge hn)) h)
  · intro h
    exact weightDerivative_antitone w h hx.1

-- @node: helper:preliminary-stratum-polish
/-- For [a natural-number-valued weight function](hyp:w), if [the weighted space is
preliminary](hyp:hX), then at [any ordinal stage](hyp:α), [the stratum with its
subspace topology admits a complete separable metric](goal). -/
lemma preliminary_stratum_polish (w : X → ℕ) (hX : PreliminarySpace X w)
    (α : Ordinal.{u}) : PolishSpace (weightStratum w α) := by
  classical
  obtain ⟨F, hweight, hpos⟩ := hX.qualification
  letI : SecondCountableTopology X := F.secondCountable
  letI : LocallyCompactSpace X := F.locallyCompact
  let D : Set X := weightDerivative w α
  have hDclosed : IsClosed D := weightDerivative_isClosed w α hX
  have hlocalOpen : IsOpen {x : D | x.1 ∈ weightStratum w α} := by
    rw [weightStratum_eq_localConstancyLocus w α]
    exact localConstancyLocus_isOpen_subtype w D
  obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.mp hlocalOpen
  have hstratum_eq : weightStratum w α = U ∩ D := by
    ext x
    constructor
    · intro hx
      have hxD : x ∈ D := by
        rw [weightStratum_eq_localConstancyLocus w α] at hx
        exact hx.1
      have hxU : x ∈ U := by
        have hx' : (⟨x, hxD⟩ : D) ∈ Subtype.val ⁻¹' U := by
          rw [hpre]
          exact hx
        simpa using hx'
      exact ⟨hxU, hxD⟩
    · rintro ⟨hxU, hxD⟩
      have hx' : (⟨x, hxD⟩ : D) ∈ Subtype.val ⁻¹' U := by
        simpa using hxU
      rw [hpre] at hx'
      exact hx'
  have hstratumLocallyClosed : IsLocallyClosed (weightStratum w α) :=
    ⟨U, D, hU, hDclosed, hstratum_eq⟩
  let S := {x : X // x ∈ weightStratum w α}
  have hloc : IsLocallyConstant (fun x : S ↦ w x.1) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hxlocal : x.1 ∈ localConstancyLocus w D := by
      rw [← weightStratum_eq_localConstancyLocus w α]
      exact x.2
    rcases hxlocal with ⟨hxD, V, hV, hxV, hconst⟩
    filter_upwards [(hV.preimage continuous_subtype_val).mem_nhds hxV] with y hy
    let yval : X := y.1
    have hyV : yval ∈ V := by simpa [yval] using hy
    have hyLocal : yval ∈ localConstancyLocus w D := by
      rw [← weightStratum_eq_localConstancyLocus w α]
      exact y.2
    exact hconst yval ⟨hyV, hyLocal.1⟩
  have huniq (z : ℕ → S) {x y : S} (hx : Tendsto z atTop (𝓝 x))
      (hy : Tendsto z atTop (𝓝 y)) : x = y := by
    by_contra hne
    let z' : ℕ → X := fun n ↦ (z n).1
    have hx' : Tendsto z' atTop (𝓝 (x.1)) :=
      (continuous_subtype_val.tendsto x).comp hx
    have hy' : Tendsto z' atTop (𝓝 (y.1)) :=
      (continuous_subtype_val.tendsto y).comp hy
    let a : sequenceLimits X z' := ⟨x.1, hx'⟩
    let b : sequenceLimits X z' := ⟨y.1, hy'⟩
    have hxy : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
    have hab : a ≠ b := fun h ↦
      hxy (congrArg (fun r : sequenceLimits X z' ↦ (r : X)) h)
    have hpair : (w x.1 : ℕ∞) + (w y.1 : ℕ∞) ≤
        finiteSubsum X (fun t ↦ (w t : ℕ∞)) (sequenceLimits X z') := by
      simpa [finiteSubsum, Finset.sum_insert, hab, a, b] using
        (le_iSup (fun E : Finset (sequenceLimits X z') ↦
          ∑ t ∈ E, (w t.1 : ℕ∞)) {a, b})
    have hlim : liminf ((fun q : X ↦ (w q : ℕ∞)) ∘ z') atTop =
        (w x.1 : ℕ∞) := by
      change liminf (fun n ↦ (w (z n).1 : ℕ∞)) atTop = _
      rw [liminf_congr ((hx.eventually (hloc.eventually_eq x)).mono
        (fun _ h ↦ congrArg (fun n : ℕ ↦ (n : ℕ∞)) h)), liminf_const]
    have hle := hpair.trans (hweight.inequality z')
    rw [hlim, ← ENat.natCast_add, ENat.natCast_le_natCast] at hle
    exact (Nat.not_le_of_lt (Nat.lt_add_of_pos_right (hpos y.1))) hle
  letI : LocallyCompactSpace S := hstratumLocallyClosed.locallyCompactSpace
  have hT2 : T2Space S := t2_iff_nhds.mpr fun {x y} h ↦ by
    obtain ⟨z, hz⟩ := Filter.exists_seq_tendsto (𝓝 x ⊓ 𝓝 y)
    exact huniq z (hz.mono_right inf_le_left) (hz.mono_right inf_le_right)
  letI : T2Space S := hT2
  exact polish_of_locallyCompact_secondCountable S

-- @node: preliminary_pointOrder_countable
/-- For [a natural-number-valued weight function](hyp:w), if [the weighted space is
preliminary](hyp:hX), then [a point of the space](hyp:x) [has countable ordinal
order](goal). -/
lemma preliminary_pointOrder_countable (w : X → ℕ) (hX : PreliminarySpace X w) (x : X) :
    (pointOrder w x).card ≤ Cardinal.aleph0 := by
  obtain ⟨α, hα, hempty⟩ := preliminary_derivative_exhausts w hX
  have hlt : pointOrder w x < α := by
    apply lt_of_not_ge
    intro h
    have hx := (mem_weightDerivative_iff_le_pointOrder w hX x α).mpr h
    simp only [hempty, mem_empty_iff_false] at hx
  exact (Ordinal.card_le_card hlt.le).trans hα

-- @node: preliminary_spaceOrder_eq_sup
/-- For [a natural-number-valued weight function](hyp:w), if [the weighted space is
preliminary](hyp:hX), then [its space order is the supremum, over all points, of
the point order plus one](goal). -/
lemma preliminary_spaceOrder_eq_sup (w : X → ℕ) (hX : PreliminarySpace X w) :
    spaceOrder w = ⨆ x, pointOrder w x + 1 := by
  have he (α : Ordinal.{u}) : weightDerivative w α = ∅ ↔
      (⨆ x, pointOrder w x + 1) ≤ α := by
    rw [Ordinal.iSup_le_iff, Set.eq_empty_iff_forall_notMem]
    simp only [mem_weightDerivative_iff_le_pointOrder w hX, not_le, add_one_le_iff]
  have hs : {α | weightDerivative w α = ∅} =
      Ici (⨆ x, pointOrder w x + 1) := Set.ext he
  rw [spaceOrder, hs, csInf_Ici]

-- @node: preliminary_spaceRank_countable
/-- For [a natural-number-valued weight function](hyp:w), if [the weighted space is
preliminary](hyp:hX), then [its space rank is a countable ordinal](goal). -/
lemma preliminary_spaceRank_countable (w : X → ℕ) (hX : PreliminarySpace X w) :
    (spaceRank w).card ≤ Cardinal.aleph0 := by
  obtain ⟨α, hα, hempty⟩ := preliminary_derivative_exhausts w hX
  have hbound : spaceRank w ≤ omega0 * α := by
    apply Ordinal.iSup_le
    intro x
    have hlt : pointOrder w x < α := by
      apply lt_of_not_ge
      intro h
      have hx := (mem_weightDerivative_iff_le_pointOrder w hX x α).mpr h
      simp only [hempty, mem_empty_iff_false] at hx
    calc
      pointRank w x ≤ omega0 * (pointOrder w x + 1) := by
        rw [pointRank, mul_add_one]
        exact ((add_lt_add_iff_left _).2 (natCast_lt_omega0 (w x))).le
      _ ≤ omega0 * α := mul_le_mul_right (add_one_le_of_lt hlt) _
  apply (Ordinal.card_le_card hbound).trans
  rw [Ordinal.card_mul, Ordinal.card_omega0]
  exact (mul_le_mul_right hα Cardinal.aleph0).trans_eq Cardinal.aleph0_mul_aleph0

/-- For [a natural-number-valued weight function](hyp:w), if [the weighted space is
preliminary](hyp:hX), then at [any ordinal stage](hyp:α) [the weight derivative is closed, its
local constancy locus is open in it, and this locus is nonempty if the derivative is
nonempty](goal). -/
theorem preliminary_derivative_closed_locus (w : X → ℕ) (hX : PreliminarySpace X w)
    (α : Ordinal.{u}) :
    IsClosed (weightDerivative w α) ∧
      IsOpen {y : weightDerivative w α | (y : X) ∈ localConstancyLocus w (weightDerivative w α)} ∧
      ((weightDerivative w α).Nonempty →
        (localConstancyLocus w (weightDerivative w α)).Nonempty) :=
  ⟨weightDerivative_isClosed w α hX, localConstancyLocus_isOpen_subtype w _,
    localConstancyLocus_nonempty_of_nonempty_closed w hX _ (weightDerivative_isClosed w α hX)⟩

end Papers.PedersenFellMooreRanks
