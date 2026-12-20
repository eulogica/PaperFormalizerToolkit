module
public import Papers.PedersenFellMooreRanks.Helpers.FiniteFiltrationRanks
public import Papers.PedersenFellMooreRanks.Helpers.WeightedProducts

/-! # Actual finite and unbounded top-order weight profiles
-/

@[expose] public section
noncomputable section

universe u

namespace Papers.PedersenFellMooreRanks
open Ordinal Set
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- For [a natural-valued weight w](hyp:w), [a natural-number order bound m](hyp:m), and
[a natural-number weight bound k](hyp:k), a [finite natural rank profile](goal) means that
[every point has order at most m](step:1), [every point of order m has weight at most k](step:2),
and [some point has both order m and weight k](step:3). -/
def FiniteNaturalRankProfile (w : X → ℕ) (m k : ℕ) : Prop :=
  (∀ x, pointOrder w x ≤ (m : Ordinal.{u})) ∧
  (∀ x, pointOrder w x = (m : Ordinal.{u}) → w x ≤ k) ∧
  ∃ x, pointOrder w x = (m : Ordinal.{u}) ∧ w x = k

/-- If [all point orders are at most m, weights at order m are at most k, and some point
attains both bounds](hyp:h), then [the space rank is ω times m plus k](goal). -/
lemma finiteNaturalRankProfile_spaceRank (w : X → ℕ) (m k : ℕ)
    (h : FiniteNaturalRankProfile w m k) :
    spaceRank w = omega0 * (m : Ordinal.{u}) + (k : Ordinal.{u}) :=
  spaceRank_eq_of_last_finite_order w m k h.1 h.2.1 h.2.2

/-- If [k is positive](hyp:hk) and [the space rank is ω times m plus k](hyp:hr), then
[all point orders are at most m, weights at order m are at most k, and some point attains
both bounds](goal). -/
lemma finiteNaturalRankProfile_of_spaceRank (w : X → ℕ) (m k : ℕ) (hk : 0 < k)
    (hr : spaceRank w = omega0 * (m : Ordinal.{u}) + (k : Ordinal.{u})) :
    FiniteNaturalRankProfile w m k := by
  have hpoint (x : X) : pointRank w x ≤ omega0 * (m : Ordinal.{u}) + (k : Ordinal.{u}) := by
    rw [← hr]
    exact Ordinal.le_iSup (pointRank w) x
  have horder (x : X) : pointOrder w x ≤ (m : Ordinal.{u}) := by
    by_contra hn
    have hge : ((m + 1 : ℕ) : Ordinal.{u}) ≤ pointOrder w x := by
      simpa only [Nat.cast_add, Nat.cast_one] using Order.add_one_le_of_lt (lt_of_not_ge hn)
    have hbad : omega0 * ((m + 1 : ℕ) : Ordinal.{u}) ≤
        omega0 * (m : Ordinal.{u}) + (k : Ordinal.{u}) :=
      (mul_le_mul_right hge omega0).trans (le_self_add.trans (hpoint x))
    have hstrict : omega0 * (m : Ordinal.{u}) + (k : Ordinal.{u}) <
        omega0 * ((m + 1 : ℕ) : Ordinal.{u}) := by
      simpa only [Nat.cast_add, Nat.cast_one, mul_add_one] using
        (add_lt_add_iff_left (omega0 * (m : Ordinal.{u}))).mpr (natCast_lt_omega0 k)
    exact (not_le_of_gt hstrict) hbad
  refine ⟨horder, ?_, ?_⟩
  · intro x hx
    have hp := hpoint x
    rw [pointRank, hx] at hp
    exact_mod_cast ((add_le_add_iff_left _).mp hp)
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hlt : omega0 * (m : Ordinal.{u}) + (l : Ordinal.{u}) < spaceRank w := by
      rw [hr, Nat.cast_succ, ← add_assoc]
      exact lt_add_one _
    obtain ⟨x, hx⟩ := Ordinal.lt_iSup_iff.mp hlt
    have heq : pointRank w x = omega0 * (m : Ordinal.{u}) + ((l + 1 : ℕ) : Ordinal.{u}) := by
      apply le_antisymm (hpoint x)
      simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, ← add_assoc] using
        Order.add_one_le_of_lt hx
    have hord : pointOrder w x = (m : Ordinal.{u}) := by
      apply le_antisymm (horder x)
      by_contra hn
      have hlt : pointOrder w x < (m : Ordinal.{u}) := lt_of_not_ge hn
      have hp : pointRank w x < omega0 * (m : Ordinal.{u}) := by
        apply lt_of_lt_of_le ?_ (mul_le_mul_right (Order.add_one_le_of_lt hlt) omega0)
        rw [pointRank, mul_add_one]
        exact (add_lt_add_iff_left _).mpr (natCast_lt_omega0 (w x))
      rw [heq] at hp
      exact (not_lt_of_ge le_self_add) hp
    refine ⟨x, hord, ?_⟩
    rw [pointRank, hord] at heq
    have hwle := (add_le_add_iff_left (omega0 * (m : Ordinal.{u}))).mp heq.le
    have hwge := (add_le_add_iff_left (omega0 * (m : Ordinal.{u}))).mp heq.ge
    exact_mod_cast (le_antisymm hwle hwge)

/-- If [X with its weight is a preliminary weighted space](hyp:hX) and
[Y with its weight is a preliminary weighted space](hyp:hY), with [all point orders in X
at most m](hyp:hx) and [all point orders in Y at most n](hyp:hy), then [the order of each
pair under the product weight equals the sum of its two point orders](goal). -/
lemma pointOrder_product_of_nat_bounds (wX : X → ℕ) (wY : Y → ℕ)
    (hX : PreliminarySpace X wX) (hY : PreliminarySpace Y wY)
    (m n : ℕ) (hx : ∀ x, pointOrder wX x ≤ (m : Ordinal.{u}))
    (hy : ∀ y, pointOrder wY y ≤ (n : Ordinal.{u})) (x : X) (y : Y) :
    pointOrder (fun p : X × Y ↦ wX p.1 * wY p.2) (x, y) =
      pointOrder wX x + pointOrder wY y :=
  pointOrder_product_finite wX wY hX hY
    (fun t ↦ (hx t).trans_lt (natCast_lt_omega0 m))
    (fun t ↦ (hy t).trans_lt (natCast_lt_omega0 n)) (x, y)

/-- If [X is a preliminary weighted space](hyp:hX) and [Y is a preliminary weighted
space](hyp:hY), with [a finite rank profile having maximal order m and maximal weight k
at that order in X](hyp:hx) and [maximal order n and maximal weight l at that order in Y](hyp:hy),
then [their product weight has maximal order m + n and maximal weight k times l at that
order, with both bounds attained together](goal). -/
lemma finiteNaturalRankProfile_product (wX : X → ℕ) (wY : Y → ℕ)
    (hX : PreliminarySpace X wX) (hY : PreliminarySpace Y wY)
    (m n k l : ℕ) (hx : FiniteNaturalRankProfile wX m k)
    (hy : FiniteNaturalRankProfile wY n l) :
    FiniteNaturalRankProfile (fun p : X × Y ↦ wX p.1 * wY p.2) (m + n) (k * l) := by
  have hp := pointOrder_product_of_nat_bounds wX wY hX hY m n hx.1 hy.1
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x,y⟩
    rw [hp, Nat.cast_add]
    exact add_le_add (hx.1 x) (hy.1 y)
  · rintro ⟨x,y⟩ hxy
    rw [hp] at hxy
    obtain ⟨a, ha⟩ := lt_omega0.mp ((hx.1 x).trans_lt (natCast_lt_omega0 m))
    obtain ⟨b, hb⟩ := lt_omega0.mp ((hy.1 y).trans_lt (natCast_lt_omega0 n))
    have haM : a ≤ m := by exact_mod_cast (ha ▸ hx.1 x)
    have hbN : b ≤ n := by exact_mod_cast (hb ▸ hy.1 y)
    have habCast : ((a + b : ℕ) : Ordinal.{u}) = ((m + n : ℕ) : Ordinal.{u}) := by
      simpa only [ha, hb, Nat.cast_add] using hxy
    have hab : a + b = m + n := by exact_mod_cast habCast
    have haEq : a = m := by omega
    have hbEq : b = n := by omega
    exact Nat.mul_le_mul (hx.2.1 x (by simpa only [haEq] using ha))
      (hy.2.1 y (by simpa only [hbEq] using hb))
  · obtain ⟨x, hxm, hxk⟩ := hx.2.2
    obtain ⟨y, hyn, hyl⟩ := hy.2.2
    exact ⟨(x, y), by rw [hp, hxm, hyn, Nat.cast_add], by simp only [hxk, hyl]⟩

/-- If [every assigned ordinal order is at most the natural number m](hyp:horder) and
[natural-valued weights are unbounded among points of order m](hyp:hunbounded), then
[the supremum of ω times each point's order plus its weight is ω times (m + 1)](goal). -/
lemma rank_iSup_eq_of_unbounded_last_finite_order
    {X : Type u} (o : X → Ordinal.{u}) (w : X → ℕ) (m : ℕ)
    (horder : ∀ x, o x ≤ (m : Ordinal.{u}))
    (hunbounded : ∀ N : ℕ, ∃ x, o x = (m : Ordinal.{u}) ∧ N ≤ w x) :
    (⨆ x, omega0 * o x + (w x : Ordinal.{u})) =
      omega0 * ((m + 1 : ℕ) : Ordinal.{u}) := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro x
    calc
      omega0 * o x + (w x : Ordinal.{u}) ≤ omega0 * (o x + 1) := by
        rw [mul_add_one]
        exact ((add_lt_add_iff_left _).2 (natCast_lt_omega0 (w x))).le
      _ ≤ omega0 * ((m : Ordinal.{u}) + 1) :=
        mul_le_mul_right (add_le_add_left (horder x) 1) _
      _ = _ := by rw [Nat.cast_add, Nat.cast_one]
  · rw [Nat.cast_add, Nat.cast_one, mul_add_one, ← Ordinal.iSup_add_natCast]
    apply Ordinal.iSup_le
    intro N
    obtain ⟨x, hx, hN⟩ := hunbounded N
    have hweight : (N : Ordinal.{u}) ≤ (w x : Ordinal.{u}) := by exact_mod_cast hN
    calc
      omega0 * (m : Ordinal.{u}) + (N : Ordinal.{u}) ≤
          omega0 * o x + (w x : Ordinal.{u}) := by
        rw [hx]
        exact add_le_add_right hweight _
      _ ≤ _ := Ordinal.le_iSup (fun y ↦ omega0 * o y + (w y : Ordinal.{u})) x


/-- For [a natural-valued weight w](hyp:w) and [a natural-number order bound m](hyp:m),
an [unbounded natural rank profile](goal) means that [every point has order at most m](step:1)
and [for every natural-number threshold there is a point of order m whose weight reaches
that threshold](step:2). -/
def UnboundedNaturalRankProfile (w : X → ℕ) (m : ℕ) : Prop :=
  (∀ x, pointOrder w x ≤ (m : Ordinal.{u})) ∧
  ∀ N : ℕ, ∃ x, pointOrder w x = (m : Ordinal.{u}) ∧ N ≤ w x

/-- If [all point orders are at most m and weights are unbounded among points of order m](hyp:h),
then [the space rank is ω times (m + 1)](goal). -/
lemma unboundedNaturalRankProfile_spaceRank (w : X → ℕ) (m : ℕ)
    (h : UnboundedNaturalRankProfile w m) :
    spaceRank w = omega0 * ((m + 1 : ℕ) : Ordinal.{u}) :=
  rank_iSup_eq_of_unbounded_last_finite_order (pointOrder w) w m h.1 h.2

/-- If [X is a preliminary weighted space](hyp:hX) and [Y is a preliminary weighted
space](hyp:hY), [k is positive](hyp:hk), [X has maximal order m with maximal weight k
at that order, attained together](hyp:hx), and [Y has orders at most n with unbounded weights
at order n](hyp:hy), then [the product weight has orders at most m + n and unbounded weights
at order m + n](goal). -/
lemma finite_unbounded_naturalRankProfile_product (wX : X → ℕ) (wY : Y → ℕ)
    (hX : PreliminarySpace X wX) (hY : PreliminarySpace Y wY)
    (m n k : ℕ) (hk : 0 < k) (hx : FiniteNaturalRankProfile wX m k)
    (hy : UnboundedNaturalRankProfile wY n) :
    UnboundedNaturalRankProfile (fun p : X × Y ↦ wX p.1 * wY p.2) (m + n) := by
  have hp := pointOrder_product_of_nat_bounds wX wY hX hY m n hx.1 hy.1
  refine ⟨?_, ?_⟩
  · rintro ⟨x,y⟩
    rw [hp, Nat.cast_add]
    exact add_le_add (hx.1 x) (hy.1 y)
  · intro N
    obtain ⟨x, hxm, hxk⟩ := hx.2.2
    obtain ⟨y, hyn, hyN⟩ := hy.2 N
    refine ⟨(x, y), by rw [hp, hxm, hyn, Nat.cast_add], ?_⟩
    change N ≤ wX x * wY y
    rw [hxk]
    exact hyN.trans (by nlinarith)

end Papers.PedersenFellMooreRanks
