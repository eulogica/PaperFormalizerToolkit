module
public import Papers.PedersenFellMooreRanks.Helpers.WeightedRanks
public import Mathlib.Data.Finset.Sort

/-!
# Finite weight ranges
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open Set Ordinal
-- @env: S1
variable {X : Type u} [TopologicalSpace X]
namespace Assumptions
-- @node: ass:finite-weight-range
/-- For [a natural-valued weight on the space](hyp:w), [a list length](hyp:N), and
[a list of that length](hyp:v), [the finite weight range condition](goal) says that
[the list is strictly increasing](step:1) and [every weight occurs in the list](step:2). -/
def finite_weight_range (w : X → ℕ) (N : ℕ) (v : Fin N → ℕ) : Prop :=
  StrictMono v ∧ ∀ x, w x ∈ range v -- @realizes v_i(strictly increasing containing list)
-- @node: ass:bk-1
/-- For [a natural number giving the list length](hyp:N), [the positive-length
condition](goal) requires the length to be at least one. -/
def bk_1 (N : ℕ) : Prop := 1 ≤ N -- @realizes N(positive list length)
-- @node: ass:disjoint-open-range
/-- For [a natural-valued weight on the space](hyp:w) and [a natural-number bound](hyp:N),
[the disjoint open range condition](goal) requires an indexed family of sets such that
[each set is open](step:1), [distinct sets are disjoint](step:2), [their union is the whole
space](step:3), and [on each set the weight takes finitely many values, at most the given
bound](step:4). -/
def disjoint_open_range (w : X → ℕ) (N : ℕ) : Prop :=
  ∃ (ι : Type u) (U : ι → Set X), (∀ i, IsOpen (U i)) ∧ Pairwise (fun i j ↦ Disjoint (U i) (U j)) ∧
    (⋃ i, U i) = Set.univ ∧ ∀ i, (w '' U i).Finite ∧ (w '' U i).ncard ≤ N
end Assumptions

-- @node: preliminary_weight_sublevel_isClosed
/-- If [the space with its weight is a preliminary space](hyp:hX), then [the set of points
whose weight is at most any given natural-number threshold is closed](goal). -/
lemma preliminary_weight_sublevel_isClosed (w : X → ℕ) (hX : PreliminarySpace X w)
    (n : ℕ) : IsClosed {x | w x ≤ n} := by
  classical
  obtain ⟨F, hw, _⟩ := hX.qualification
  have : SecondCountableTopology X := F.secondCountable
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

-- @node: preliminary_maximum_mem_localConstancyLocus
/-- In [a preliminary weighted space](hyp:hX), if [a point belongs to a subset](hyp:hx)
and [its weight is at least the weight of every point in that subset](hyp:hmax), then
[the weight is locally constant at that point relative to the subset](goal). -/
lemma preliminary_maximum_mem_localConstancyLocus (w : X → ℕ)
    (hX : PreliminarySpace X w) (Y : Set X) (x : X) (hx : x ∈ Y)
    (hmax : ∀ y ∈ Y, w y ≤ w x) : x ∈ localConstancyLocus w Y := by
  by_cases hzero : w x = 0
  · exact ⟨hx, univ, isOpen_univ, mem_univ x, fun y hy ↦
      Nat.le_antisymm (hmax y hy.2) (hzero ▸ Nat.zero_le _)⟩
  · refine ⟨hx, {y | w y ≤ w x - 1}ᶜ,
      (preliminary_weight_sublevel_isClosed w hX (w x - 1)).isOpen_compl, ?_, ?_⟩
    · change ¬w x ≤ w x - 1
      omega
    · intro y hy
      have hlo : ¬w y ≤ w x - 1 := hy.1
      have hhi := hmax y hy.2
      omega

-- @node: finiteWeight_derivative_weight_index
/-- In [a preliminary weighted space](hyp:hX), suppose [all weights occur in a strictly
increasing list of length N](hyp:hrange). If [a point survives i rounds of removing points
where the weight is locally constant](hyp:hx), then [its weight is the j-th list entry
for some index j, counted from zero, with j + i less than N](goal). -/
lemma finiteWeight_derivative_weight_index (w : X → ℕ) (hX : PreliminarySpace X w)
    (N : ℕ) (v : Fin N → ℕ) (hrange : Assumptions.finite_weight_range w N v)
    (i : ℕ) (x : X) (hx : x ∈ weightDerivative w (i : Ordinal.{u})) :
    ∃ j : Fin N, w x = v j ∧ j.val + i < N := by
  induction i generalizing x with
  | zero =>
    obtain ⟨j, hj⟩ := hrange.2 x
    exact ⟨j, hj.symm, by simp⟩
  | succ i ih =>
    have hstep : weightDerivative w ((i + 1 : ℕ) : Ordinal.{u}) =
        weightDerivative w (i : Ordinal.{u}) \
          localConstancyLocus w (weightDerivative w (i : Ordinal.{u})) := by
      unfold weightDerivative
      rw [Nat.cast_add, Nat.cast_one,
        OrdinalApprox.gfpApprox_add_one (weightRemoval w) (subset_univ _) (i : Ordinal.{u})]
      rfl
    rw [hstep] at hx
    obtain ⟨j, hj, hji⟩ := ih x hx.1
    refine ⟨j, hj, ?_⟩
    by_contra hn
    apply hx.2
    apply preliminary_maximum_mem_localConstancyLocus w hX _ x hx.1
    intro y hy
    obtain ⟨k, hk, hki⟩ := ih y hy
    have hkj : k ≤ j := by change k.val ≤ j.val; omega
    rw [hk, hj]
    exact hrange.1.monotone hkj

-- @node: lem:finite-weight
/-- In [a preliminary weighted space](hyp:hX), if [the weights lie in a strictly increasing
list of length N](hyp:hrange) and [N is at least one](hyp:hN), then [the space order is at
most N and the space rank is at most the ordinal sum of omega times (N minus one) and the
first list entry](goal).

The multiplication uses the natural number N minus one as its right factor. -/
lemma finiteWeight_rank_bounds (w : X → ℕ) (hX : PreliminarySpace X w) (N : ℕ)
    (v : Fin N → ℕ) (hrange : Assumptions.finite_weight_range w N v)
    (hN : Assumptions.bk_1 N) :
    spaceOrder w ≤ (N : Ordinal.{u}) ∧
      spaceRank w ≤ omega0 * (N - 1 : ℕ) + (v ⟨0, hN⟩ : Ordinal.{u}) := by
  have hlast : N = (N - 1) + 1 := by have := hN; unfold Assumptions.bk_1 at *; omega
  have hempty : weightDerivative w (N : Ordinal.{u}) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨j, _, hj⟩ := finiteWeight_derivative_weight_index w hX N v hrange N x hx
    omega
  have hstr (x : X) : x ∈ weightStratum w (pointOrder w x) := by
    obtain ⟨β, _, hβ⟩ := exists_stratum_of_notMem_derivative w x (N : Ordinal.{u})
      (by simp only [hempty, mem_empty_iff_false, not_false_eq_true])
    exact csInf_mem (s := {α : Ordinal.{u} | x ∈ weightStratum w α}) ⟨β, hβ⟩
  have hpoint (x : X) : pointOrder w x ≤ (N - 1 : ℕ) := by
    have hlt : pointOrder w x < (N : Ordinal.{u}) := by
      apply lt_of_not_ge
      intro hn
      have hx := weightDerivative_antitone w hn (hstr x).1
      simp only [hempty, mem_empty_iff_false] at hx
    rw [hlast, Nat.cast_add, Nat.cast_one] at hlt
    exact Order.lt_add_one_iff.mp hlt
  constructor
  · exact csInf_le' hempty
  · apply Ordinal.iSup_le
    intro x
    by_cases hlt : pointOrder w x < (N - 1 : ℕ)
    · calc
        pointRank w x ≤ omega0 * (pointOrder w x + 1) := by
          rw [pointRank, mul_add_one]
          exact ((add_lt_add_iff_left _).2 (natCast_lt_omega0 (w x))).le
        _ ≤ omega0 * (N - 1 : ℕ) := mul_le_mul_right (Order.add_one_le_of_lt hlt) _
        _ ≤ _ := le_self_add
    · have ho : pointOrder w x = (N - 1 : ℕ) := le_antisymm (hpoint x) (le_of_not_gt hlt)
      have hx : x ∈ weightDerivative w (N - 1 : ℕ) := ho ▸ (hstr x).1
      obtain ⟨j, hj, hji⟩ :=
        finiteWeight_derivative_weight_index w hX N v hrange (N - 1) x hx
      have hjzero : j = ⟨0, hN⟩ := by
        apply Fin.ext
        change j.val = 0
        have : 1 ≤ N := hN
        omega
      rw [pointRank, ho, hj, hjzero]

-- @node: lem:disjoint-open
/-- If [a preliminary weighted space](hyp:hX) has [a disjoint open cover on each member of
which the weight takes finitely many values, at most N](hyp:hcover), then [its space order
is at most N](goal). -/
lemma disjointOpen_order_bound (w : X → ℕ) (hX : PreliminarySpace X w) (N : ℕ)
    (hcover : Assumptions.disjoint_open_range w N) :
    spaceOrder w ≤ (N : Ordinal.{u}) := by
  classical
  obtain ⟨ι, U, hU, _, hUnion, hRange⟩ := hcover
  have hempty : weightDerivative w (N : Ordinal.{u}) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxUnion : x ∈ ⋃ i, U i := hUnion.symm ▸ mem_univ x
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxUnion
    obtain ⟨hfinite, hcard⟩ := hRange i
    let F := hfinite.toFinset
    let v : Fin F.card → ℕ := F.orderEmbOfFin rfl
    have hrange : Assumptions.finite_weight_range (fun y : U i ↦ w y.1) F.card v := by
      refine ⟨(F.orderEmbOfFin rfl).strictMono, ?_⟩
      intro y
      change w y.1 ∈ range (F.orderEmbOfFin rfl)
      rw [Finset.range_orderEmbOfFin]
      exact hfinite.mem_toFinset.mpr ⟨y.1, y.2, rfl⟩
    have hxlocal : (⟨x, hxi⟩ : U i) ∈
        weightDerivative (fun y : U i ↦ w y.1) (N : Ordinal.{u}) := by
      rw [weightDerivative_preimage_open w (hU i)]
      exact hx
    obtain ⟨j, _, hj⟩ := finiteWeight_derivative_weight_index
      (fun y : U i ↦ w y.1) (preliminary_open w hX (U i) (hU i))
      F.card v hrange N ⟨x, hxi⟩ hxlocal
    have hcard' : F.card ≤ N := by
      simpa only [F, ← Set.ncard_eq_toFinset_card] using hcard
    omega
  exact csInf_le' hempty


end Papers.PedersenFellMooreRanks
