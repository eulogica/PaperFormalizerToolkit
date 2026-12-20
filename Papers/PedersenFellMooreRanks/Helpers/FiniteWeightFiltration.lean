module
public import Papers.PedersenFellMooreRanks.Helpers.WeightedProducts

/-! # Identification of finite weight filtrations

A nested filtration is the actual local-constancy derivative filtration when its
layers are relatively locally constant and points of the next stage are approached
by points of different weight in the current stage. Applications must prove these
geometric inputs. Neither closedness nor preliminary-space hypotheses are needed
for this structural identification.
-/

@[expose] public section

universe u
namespace Papers.PedersenFellMooreRanks
open Set Filter Ordinal Order
open scoped Topology Ordinal
variable {X : Type u} [TopologicalSpace X]

/-- Suppose [the filtration starts with the whole space](hyp:hzero) and
[each stage through N is contained in the preceding stage](hyp:hnest). If
[the weight is locally constant relative to each stage at every point removed in the
next stage](hyp:hloc), and [each point of the next stage is approached by a sequence in
the current stage all of whose terms have different weight from that point](hyp:hseq),
then [the n-th weight derivative equals the n-th filtration stage for every n at most N](goal). -/
lemma weightDerivative_eq_of_finiteFiltration (w : X → ℕ) (C : ℕ → Set X) (N : ℕ)
    (hzero : C 0 = Set.univ)
    (hnest : ∀ n < N, C (n + 1) ⊆ C n)
    (hloc : ∀ n < N, ∀ x ∈ C n \ C (n + 1), x ∈ localConstancyLocus w (C n))
    (hseq : ∀ n < N, ∀ x ∈ C (n + 1), ∃ z : ℕ → X,
      Tendsto z atTop (𝓝 x) ∧ ∀ i, z i ∈ C n ∧ w (z i) ≠ w x) :
    ∀ n ≤ N, weightDerivative w (n : Ordinal.{u}) = C n := by
  intro n
  induction n with
  | zero =>
    intro _
    simpa [weightDerivative, OrdinalApprox.gfpApprox_zero] using hzero.symm
  | succ n ih =>
    intro hn
    have hnN : n < N := Nat.lt_of_succ_le hn
    have hstep : weightDerivative w ((n + 1 : ℕ) : Ordinal.{u}) =
        weightDerivative w (n : Ordinal.{u}) \
          localConstancyLocus w (weightDerivative w (n : Ordinal.{u})) := by
      unfold weightDerivative
      rw [Nat.cast_add, Nat.cast_one,
        OrdinalApprox.gfpApprox_add_one (weightRemoval w) (subset_univ _) (n : Ordinal.{u})]
      rfl
    rw [hstep, ih (Nat.le_of_lt hnN)]
    ext x
    constructor
    · rintro ⟨hx, hnloc⟩
      by_contra hnnext
      exact hnloc (hloc n hnN x ⟨hx, hnnext⟩)
    · intro hx
      refine ⟨hnest n hnN hx, ?_⟩
      rintro ⟨_, U, hU, hxU, hc⟩
      obtain ⟨z, hz, hzi⟩ := hseq n hnN x hx
      have he : ∀ᶠ i in atTop, z i ∈ U := hz (hU.mem_nhds hxU)
      obtain ⟨i, hi⟩ := he.exists
      exact (hzi i).2 (hc (z i) ⟨hi, (hzi i).1⟩)

/-- Suppose [the filtration starts with the whole space](hyp:hzero),
[each stage through N is contained in the preceding stage](hyp:hnest),
[the weight is locally constant relative to each stage at points removed next](hyp:hloc),
and [each point of the next stage is approached within the current stage by a sequence
whose terms all have different weight from that point](hyp:hseq).
If [n is less than N](hyp:hn) and [x lies in stage n but not stage n plus one](hyp:hx),
then [the point order of x for this weight is exactly n](goal). -/
lemma pointOrder_eq_of_finiteFiltration (w : X → ℕ) (C : ℕ → Set X) (N : ℕ)
    (hzero : C 0 = Set.univ)
    (hnest : ∀ n < N, C (n + 1) ⊆ C n)
    (hloc : ∀ n < N, ∀ x ∈ C n \ C (n + 1), x ∈ localConstancyLocus w (C n))
    (hseq : ∀ n < N, ∀ x ∈ C (n + 1), ∃ z : ℕ → X,
      Tendsto z atTop (𝓝 x) ∧ ∀ i, z i ∈ C n ∧ w (z i) ≠ w x)
    (n : ℕ) (hn : n < N) (x : X) (hx : x ∈ C n \ C (n + 1)) :
    pointOrder w x = (n : Ordinal.{u}) := by
  have hd := weightDerivative_eq_of_finiteFiltration w C N hzero hnest hloc hseq
  apply pointOrder_eq_of_mem_stratum w x (n : Ordinal.{u})
  change x ∈ weightDerivative w (n : Ordinal.{u}) \ weightDerivative w ((n : Ordinal.{u}) + 1)
  rw [← Nat.cast_one, ← Nat.cast_add, hd n (Nat.le_of_lt hn), hd (n + 1) hn]
  exact hx

end Papers.PedersenFellMooreRanks
