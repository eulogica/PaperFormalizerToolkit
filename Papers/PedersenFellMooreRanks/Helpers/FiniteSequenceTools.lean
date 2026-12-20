module
public import Mathlib.Topology.Bases
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Papers.PedersenFellMooreRanks.Helpers.Derivatives

/-! # FiniteSequenceTools

Paper-owned proof helpers for the first-family Fell rank; no new literature axioms.
-/

@[expose] public section

universe u


namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology
-- @node: helper:uniform-neighborhood-of-finite-strata-sequences
/-- For finitely many parameterized strata near a point with a countable neighborhood
basis, let [f map each stratum's parameters into the ambient space](hyp:f) and let
[P assign a property to each parameter in each stratum](hyp:P). Suppose
[every sequence from any one stratum whose images converge to the point
eventually satisfies its stratum's property](hyp:hseq). Then [some neighborhood of the
point makes the property hold for every parameter whose image lies there, uniformly
over all strata](goal). -/
lemma uniform_neighborhood_of_finite_strata_sequences
    {X I : Type*} [TopologicalSpace X] [Finite I] (x : X)
    [IsCountablyGenerated (𝓝 x)] (A : I → Type*) (f : ∀ i, A i → X)
    (P : ∀ i, A i → Prop)
    (hseq : ∀ i (z : ℕ → A i), Tendsto (fun n ↦ f i (z n)) atTop (𝓝 x) →
      ∀ᶠ n in atTop, P i (z n)) :
    ∀ᶠ y in 𝓝 x, ∀ i a, f i a = y → P i a := by
  apply eventually_all.mpr
  intro i
  apply eventually_comap.mp
  apply eventually_iff_seq_eventually.mpr
  intro z hz
  exact hseq i z (tendsto_comap_iff.mp hz)

-- @node: helper:exists-open-uniform-neighborhood-of-finite-strata-sequences
/-- For finitely many parameterized strata near a point with a countable neighborhood
basis, let [f map each stratum's parameters into the ambient space](hyp:f) and let
[P assign a property to each parameter in each stratum](hyp:P). Suppose
[every sequence from any one stratum whose images converge to the point
eventually satisfies its stratum's property](hyp:hseq). Then [there is an open neighborhood
of the point on which all parameters from all strata satisfy their respective properties
whenever their images lie in that neighborhood](goal). -/
lemma exists_open_uniform_neighborhood_of_finite_strata_sequences
    {X I : Type*} [TopologicalSpace X] [Finite I] (x : X)
    [IsCountablyGenerated (𝓝 x)] (A : I → Type*) (f : ∀ i, A i → X)
    (P : ∀ i, A i → Prop)
    (hseq : ∀ i (z : ℕ → A i), Tendsto (fun n ↦ f i (z n)) atTop (𝓝 x) →
      ∀ᶠ n in atTop, P i (z n)) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ i a, f i a ∈ U → P i a := by
  have hevent := uniform_neighborhood_of_finite_strata_sequences x A f P hseq
  obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp hevent
  exact ⟨U, hUopen, hxU, fun i a ha ↦ hUsub ha i a rfl⟩

end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks

open Filter Set Ordinal
open scoped Topology
variable {X : Type u} [TopologicalSpace X]
-- @node: helper:mem-weightDerivative-nat-succ-of-tendsto-with-mem
/-- Suppose [x belongs to the n-th weight derivative](hyp:hx),
[a sequence converges to x](hyp:hz), [its terms eventually belong to that same
derivative](hyp:hmem), and [their weights eventually differ from the weight of x](hyp:hneq).
Then [x belongs to the next weight derivative](goal). -/
lemma mem_weightDerivative_nat_succ_of_tendsto_with_mem
    (w : X → ℕ) (n : ℕ) (x : X)
    (hx : x ∈ weightDerivative w (n : Ordinal.{u}))
    (z : ℕ → X) (hz : Tendsto z atTop (𝓝 x))
    (hmem : ∀ᶠ i in atTop, z i ∈ weightDerivative w (n : Ordinal.{u}))
    (hneq : ∀ᶠ i in atTop, w (z i) ≠ w x) :
    x ∈ weightDerivative w ((n+1 : ℕ) : Ordinal.{u}) := by
  have hstep : weightDerivative w ((n+1 : ℕ) : Ordinal.{u}) =
      weightDerivative w (n : Ordinal.{u}) \
        localConstancyLocus w (weightDerivative w (n : Ordinal.{u})) := by
    unfold weightDerivative
    rw [Nat.cast_add, Nat.cast_one,
      OrdinalApprox.gfpApprox_add_one (weightRemoval w) (subset_univ _) (n : Ordinal.{u})]
    rfl
  rw [hstep]
  refine ⟨hx, ?_⟩
  rintro ⟨_, U, hU, hxU, hc⟩
  have hUevent := hz (hU.mem_nhds hxU)
  obtain ⟨i, hi, hni, hiU⟩ := (hmem.and (hneq.and hUevent)).exists
  exact hni (hc (z i) ⟨hiU, hi⟩)

-- @node: helper:mem-weightDerivative-nat-succ-of-tendsto
/-- If [a sequence converges to x](hyp:hz) and [its terms eventually have weights different
from the weight of x](hyp:hneq), then [for every natural number n, eventual membership of
the sequence in the n-th weight derivative implies that x belongs to the next weight
derivative](goal). -/
lemma mem_weightDerivative_nat_succ_of_tendsto
    (w : X → ℕ) (z : ℕ → X) (x : X) (hz : Tendsto z atTop (𝓝 x))
    (hneq : ∀ᶠ i in atTop, w (z i) ≠ w x) :
    ∀ n : ℕ, (∀ᶠ i in atTop, z i ∈ weightDerivative w (n : Ordinal.{u})) →
      x ∈ weightDerivative w ((n+1 : ℕ) : Ordinal.{u}) := by
  intro n
  induction n with
  | zero =>
    intro hmem
    apply mem_weightDerivative_nat_succ_of_tendsto_with_mem w 0 x _ z hz hmem hneq
    simp [weightDerivative, OrdinalApprox.gfpApprox_zero]
  | succ n ih =>
    intro hmem
    have hmem' : ∀ᶠ i in atTop, z i ∈ weightDerivative w (n : Ordinal.{u}) :=
      hmem.mono fun i hi ↦ weightDerivative_antitone w (by exact_mod_cast Nat.le_succ n) hi
    exact mem_weightDerivative_nat_succ_of_tendsto_with_mem w (n+1) x (ih hmem') z hz hmem hneq

end Papers.PedersenFellMooreRanks




namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology
-- @node: helper:exists-subtype-sequence-eventually-eq
/-- If [a sequence in the ambient space converges to a point of U](hyp:hz) and
[eventually lies in U](hyp:hU), then [there is a sequence taking all its values in U
that converges to the same point in the subspace topology and eventually agrees with
the original sequence](goal). -/
lemma exists_subtype_sequence_eventually_eq
    {X : Type*} [TopologicalSpace X] (U : Set X) (x : U) (z : ℕ → X)
    (hz : Tendsto z atTop (𝓝 x.1)) (hU : ∀ᶠ i in atTop, z i ∈ U) :
    ∃ v : ℕ → U, Tendsto v atTop (𝓝 x) ∧ ∀ᶠ i in atTop, (v i).1 = z i := by
  classical
  let v : ℕ → U := fun i ↦ if h : z i ∈ U then ⟨z i, h⟩ else x
  have heq : ∀ᶠ i in atTop, (v i).1 = z i := hU.mono fun i hi ↦ by
    simp only [v, dif_pos hi]
  refine ⟨v, tendsto_subtype_rng.mpr ((tendsto_congr' heq).mpr hz), heq⟩

end Papers.PedersenFellMooreRanks

