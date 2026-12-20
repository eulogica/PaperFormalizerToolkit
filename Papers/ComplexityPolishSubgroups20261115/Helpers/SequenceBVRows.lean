module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceL1Separability
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Vanishing bounded-variation rows from actual l1 increments

The increment orientation is r_(n+1)^(-1)*r_n. Its inverse is the tail sum in
Additive G, interpreted in the original group. These are actual rows and limits,
not an assumed Banach/vector model. The stronger BV metric is constructed later.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Set Filter Topology
open scoped ENNReal BigOperators

variable (G : Type*) [NormedCommGroup G] [CompleteSpace G]

private theorem completeAdditive : CompleteSpace (Additive G) := by
  change CompleteSpace G
  infer_instance

theorem l1_entries_summable (f : L1Rows G) :
    Summable (fun n : ℕ ↦ Multiplicative.toAdd f n) := by
  have := completeAdditive G
  exact (lp.memℓp (Multiplicative.toAdd f)).summable_of_one

/-- The genuine vanishing row whose prescribed increments are f. -/
noncomputable def l1Tail (f : L1Rows G) (n : ℕ) : G :=
  Additive.toMul (∑' k : ℕ, Multiplicative.toAdd f (k + n))

theorem l1Tail_recurrence (f : L1Rows G) (n : ℕ) :
    l1Tail G f n = l1RowHom G f n * l1Tail G f (n + 1) := by
  have hs := (summable_nat_add_iff n).2 (l1_entries_summable G f)
  change (∑' k : ℕ, Multiplicative.toAdd f (k + n)) =
    Multiplicative.toAdd f n + ∑' k : ℕ, Multiplicative.toAdd f (k + (n + 1))
  simpa only [zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    hs.tsum_eq_zero_add

theorem l1Tail_increment (f : L1Rows G) :
    CofinalSystem.incrementHom (l1Tail G f) = l1RowHom G f := by
  funext n
  change (l1Tail G f (n + 1))⁻¹ * l1Tail G f n = l1RowHom G f n
  rw [l1Tail_recurrence G f n]
  simp [mul_comm]

omit [CompleteSpace G] in
theorem l1Tail_tendsto_one (f : L1Rows G) : Tendsto (l1Tail G f) atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ ↦ ∑' k : ℕ, Multiplicative.toAdd f (k + n))
    atTop (𝓝 (0 : Additive G))
  exact tendsto_sum_nat_add _

noncomputable def l1TailHom : L1Rows G →* (ℕ → G) where
  toFun := l1Tail G
  map_one' := by
    funext n
    change Additive.toMul (∑' _ : ℕ, (0 : Additive G)) = 1
    simp
  map_mul' f g := by
    funext n
    change (∑' k : ℕ, (Multiplicative.toAdd f (k + n) + Multiplicative.toAdd g (k + n))) =
      (∑' k : ℕ, Multiplicative.toAdd f (k + n)) +
        ∑' k : ℕ, Multiplicative.toAdd g (k + n)
    exact ((summable_nat_add_iff n).2 (l1_entries_summable G f)).tsum_add
      ((summable_nat_add_iff n).2 (l1_entries_summable G g))

theorem l1TailHom_injective : Function.Injective (l1TailHom G) := by
  intro f g h
  apply l1RowHom_injective G
  have hi := congrArg CofinalSystem.incrementHom h
  change CofinalSystem.incrementHom (l1Tail G f) =
    CofinalSystem.incrementHom (l1Tail G g) at hi
  simpa only [l1Tail_increment] using hi

omit [CompleteSpace G] in
/-- Telescoping identifies the tail of a vanishing row's summable increments. -/
theorem bv0_tsum_increment (r : ℕ → G) (hr : Tendsto r atTop (𝓝 1))
    (hs : Summable (fun n : ℕ ↦ Additive.ofMul (CofinalSystem.incrementHom r n))) (n : ℕ) :
    (∑' k : ℕ, Additive.ofMul (CofinalSystem.incrementHom r (k + n))) =
      Additive.ofMul (r n) := by
  have hpartial := ((summable_nat_add_iff n).2 hs).hasSum.tendsto_sum_nat
  have hshift : Tendsto (fun N : ℕ ↦ Additive.ofMul (r (N + n)))
      atTop (𝓝 (0 : Additive G)) := hr.comp (tendsto_add_atTop_nat n)
  have hlim : Tendsto (fun N : ℕ ↦ Additive.ofMul (r n) - Additive.ofMul (r (N + n)))
      atTop (𝓝 (Additive.ofMul (r n) - 0)) := tendsto_const_nhds.sub hshift
  have htel (N : ℕ) :
      (∑ k ∈ Finset.range N, Additive.ofMul (CofinalSystem.incrementHom r (k + n))) =
        Additive.ofMul (r n) - Additive.ofMul (r (N + n)) := by
    change (∑ k ∈ Finset.range N,
      (-Additive.ofMul (r ((k + n) + 1)) + Additive.ofMul (r (k + n)))) = _
    simpa only [sub_eq_add_neg, add_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      zero_add, Nat.add_zero] using Finset.sum_range_sub' (fun k : ℕ ↦ Additive.ofMul (r (k + n))) N
  exact tendsto_nhds_unique hpartial
    (by simpa only [htel, sub_zero] using hlim)

theorem l1TailHom_range :
    Set.range (l1TailHom G) =
      (CofinalSystem.finiteVariationRows (normGroupNorm G) : Set (ℕ → G)) := by
  ext r
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨l1Tail_tendsto_one G f, ?_⟩
    change (∑' n : ℕ, ENNReal.ofReal
      ‖CofinalSystem.incrementHom (l1Tail G f) n‖) < ⊤
    rw [l1Tail_increment]
    exact (l1_norm_summable G f).tsum_ofReal_lt_top
  · intro hr
    obtain ⟨f, hf⟩ := Set.ext_iff.1 (l1RowHom_range G)
      (CofinalSystem.incrementHom r) |>.2 hr.2
    refine ⟨f, ?_⟩
    funext n
    change Additive.toMul (∑' k : ℕ, Multiplicative.toAdd f (k + n)) = r n
    have hentries (k : ℕ) :
        Multiplicative.toAdd f k = Additive.ofMul (CofinalSystem.incrementHom r k) :=
      congrArg Additive.ofMul (congrArg (fun t : ℕ → G ↦ t k) hf)
    simp_rw [hentries]
    exact congrArg Additive.toMul
      (bv0_tsum_increment G r hr.1 (by simpa only [← hentries] using l1_entries_summable G f) n)

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
