module
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyMergerSequences
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyOriginGeometry

/-! # FirstFamilySectionDerivatives

Paper-owned proof helpers for the first-family Fell rank; no new literature axioms.
-/

@[expose] public section

universe u


namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "GG" => firstFamilyGroup m k h p hp hpk r hr
local notation "rc" => firstFamilyCodimension m k h p hp hpk r hr
local notation "q" => firstFamilyCoordinateIrreducible m k h p hp hpk r hr
local notation "rankA" => firstFamilyOperatorFinrank m k h p hp hpk r hr
set_option backward.isDefEq.respectTransparency false in
-- @node: helper:firstFamily-coordinate-mem-derivative
/-- With positive dimension smaller than the cycle length, a prime modulus
congruent to one modulo the cycle length, and a root of that exact order,
suppose [U is open in the unitary dual](hyp:hU), [W is open in the complex coordinate
space](hyp:hW), [every coordinate representation at a nonzero vector in W has its class in
U](hyp:hmodel), [the weight on these classes equals the rank of the operator defined by
a](hyp:hweight), and [all these operator ranks are positive](hyp:hpos). Then [for every
nonnegative integer n and every nonzero vector x in W whose stabilizer codimension plus n
is at most m, every coordinate class at x belongs to the n-th weight derivative in U](goal). -/
lemma firstFamily_coordinate_mem_derivative
    (a : GroupAlgebra GG) (U : Set (UnitaryDual GG)) (hU : IsOpen U)
    (w : U → ℕ) (W : Set (Fin k → ℂ)) (hW : IsOpen W)
    (hmodel : ∀ x : {x : Fin k → ℂ // x ≠ 0}, x.1 ∈ W →
      ∀ j : Fin k, (Quotient.mk _ (q x j) : UnitaryDual GG) ∈ U)
    (hweight : ∀ (x : {x : Fin k → ℂ // x ≠ 0}) (hx : x.1 ∈ W) (j : Fin k),
      w ⟨Quotient.mk _ (q x j), hmodel x hx j⟩ = rankA a (q x j).1)
    (hpos : ∀ (x : {x : Fin k → ℂ // x ≠ 0}), x.1 ∈ W →
      ∀ j : Fin k, 0 < rankA a (q x j).1) :
    ∀ (n : ℕ) (x : {x : Fin k → ℂ // x ≠ 0}) (hx : x.1 ∈ W),
      rc x + n ≤ m → ∀ j : Fin k,
      (⟨Quotient.mk _ (q x j), hmodel x hx j⟩ : U) ∈
        weightDerivative w (n : Ordinal.{1}) := by
  intro n
  induction n with
  | zero =>
    intro x hx hrc j
    simp [weightDerivative, OrdinalApprox.gfpApprox_zero]
  | succ n ih =>
    intro x hx hrc j
    have hxm : rc x < m := by omega
    obtain ⟨l, j', z, hz, hzc, hqt, hbound⟩ :=
      firstFamily_coordinate_merger_sequence m k h p hp hpk r hr x hxm j a
    let target : U := ⟨Quotient.mk _ (q x j), hmodel x hx j⟩
    obtain ⟨zU, hzU, heq⟩ := exists_subtype_sequence_eventually_eq U target
      (fun i ↦ Quotient.mk _ (q (z i) j')) hqt (hqt (hU.mem_nhds (hmodel x hx j)))
    have hzW : ∀ᶠ i in atTop, (z i).1 ∈ W :=
      ((continuous_subtype_val.tendsto x).comp hz) (hW.mem_nhds hx)
    have hmem : ∀ᶠ i in atTop, zU i ∈ weightDerivative w (n : Ordinal.{1}) := by
      filter_upwards [hzW, heq] with i hi hei
      have hn : rc (z i) + n ≤ m := by rw [hzc]; omega
      have him := ih (z i) hi hn j'
      have he : zU i =
          (⟨Quotient.mk _ (q (z i) j'), hmodel (z i) hi j'⟩ : U) :=
        Subtype.ext hei
      rw [he]
      exact him
    have hneq : ∀ᶠ i in atTop, w (zU i) ≠ w target := by
      filter_upwards [hzW, heq, hbound] with i hi hei hbi
      have he : zU i =
          (⟨Quotient.mk _ (q (z i) j'), hmodel (z i) hi j'⟩ : U) :=
        Subtype.ext hei
      rw [he, hweight (z i) hi j']
      have htar : w target = rankA a (q x j).1 := hweight x hx j
      rw [htar]
      have hpositive := hpos x hx l
      omega
    exact mem_weightDerivative_nat_succ_of_tendsto w zU target hzU hneq n hmem
end Papers.PedersenFellMooreRanks



namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "FF" => FirstFamilyFiniteGroup m k h p hp hpk r hr
local notation "GG" => firstFamilyGroup m k h p hp hpk r hr
local notation "stK" => firstFamilyStabilizerKernel m k h p hp hpk r hr
local notation "lam" => firstFamilyLambda m k h p hp hpk r hr
local notation "q" => firstFamilyCoordinateIrreducible m k h p hp hpk r hr
local notation "next" => cycleIndex k (Nat.zero_lt_of_lt (And.right h))

-- @node: helper:firstFamily-active-piece-card-ge-two
/-- Fix [a nonzero complex coordinate vector x](hyp:x). With positive dimension smaller than the cycle length, a prime modulus
congruent to one modulo the cycle length, and a root of that exact order,
if [the j-th coordinate of x is nonzero](hyp:hxj), then [the kernel piece of j for the
stabilizer kernel of x contains at least two positions](goal). -/
lemma firstFamily_active_piece_card_ge_two
    (x : {x : Fin k → ℂ // x ≠ 0}) (j : Fin k) (hxj : x.1 j ≠ 0) :
    2 ≤ (firstFamilyKernelPiece m k h p hp hpk r hr (stK x) j).card := by
  have hjmem := firstFamilyKernelPiece_self m k h p hp hpk r hr (stK x) j
  have hnmem : next j ∈ firstFamilyKernelPiece m k h p hp hpk r hr (stK x) j := by
    rw [firstFamilyKernelPiece_mem]
    intro n hn
    have hzero : lam j.val n = 0 := by
      simp only [firstFamilyStabilizerKernel, Submodule.mem_iInf, LinearMap.mem_ker] at hn
      exact hn j hxj
    rw [firstFamilyLambda_cycleIndex] at hzero
    exact (sub_eq_zero.mp hzero).symm
  have hjne : j ≠ next j := by
    intro heq
    have hv := congrArg Fin.val heq
    change j.val = (j.val + 1) % k at hv
    have hm := h.1
    have hmk := h.2
    have hjlt := j.isLt
    by_cases he : j.val + 1 < k
    · rw [Nat.mod_eq_of_lt he] at hv
      omega
    · have he' : j.val + 1 = k := by omega
      rw [he', Nat.mod_self] at hv
      omega
  exact Finset.one_lt_card.mpr ⟨j, hjmem, next j, hnmem, hjne⟩

set_option backward.isDefEq.respectTransparency false in
-- @node: helper:firstFamily-varying-coordinate-classes-tendsto-tau
/-- Fix [a sequence z of nonzero complex coordinate vectors](hyp:z). With positive dimension smaller than the cycle length, a prime modulus
congruent to one modulo the cycle length, and a root of that exact order,
if [a sequence of nonzero complex vectors converges to zero](hyp:hz), then [the classes of
their coordinate representations converge to the class of the inflated distinguished
representation, for any choice of a coordinate at each term](goal). -/
lemma firstFamily_varying_coordinate_classes_tendsto_tau
    (z : ℕ → {x : Fin k → ℂ // x ≠ 0})
    (hz : Tendsto (fun n ↦ (z n).1) atTop (𝓝 (0 : Fin k → ℂ)))
    (j : ℕ → Fin k) :
    Tendsto (fun n ↦ Quotient.mk _ (q (z n) (j n))) atTop
      (𝓝 (Quotient.mk _ (firstFamilyInflatedTau m k h p hp hpk r hr) :
        UnitaryDual GG)) := by
  apply tendsto_nhds.mpr
  intro U hU htU
  obtain ⟨W, hW, h0W, hall⟩ :=
    firstFamily_uniform_piece_neighborhood m k h p hp hpk r hr U hU htU 0
  have hzw : ∀ᶠ n in atTop, (z n).1 ∈ W := hz (hW.mem_nhds h0W)
  exact hzw.mono (fun n hn ↦ (hall (z n) (j n) hn).1)
end Papers.PedersenFellMooreRanks



namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "GG" => firstFamilyGroup m k h p hp hpk r hr
local notation "q" => firstFamilyCoordinateIrreducible m k h p hp hpk r hr
local notation "tau" => firstFamilyInflatedTau m k h p hp hpk r hr
local notation "rankA" => firstFamilyOperatorFinrank m k h p hp hpk r hr
set_option backward.isDefEq.respectTransparency false in
-- @node: helper:firstFamily-tau-mem-derivative
/-- With positive dimension smaller than the cycle length, a prime modulus
congruent to one modulo the cycle length, and a root of that exact order,
suppose [U is open in the unitary dual](hyp:hU), [the inflated distinguished class belongs to
U](hyp:htU), [the weight of every irreducible class in U equals the rank of the operator
defined by a](hyp:hweight), and [the weight at the inflated distinguished class is
positive](hyp:hpos). Then [that class belongs to the m-th weight derivative in U](goal). -/
lemma firstFamily_tau_mem_derivative
    (a : GroupAlgebra GG) (U : Set (UnitaryDual GG)) (hU : IsOpen U)
    (htU : (Quotient.mk _ tau : UnitaryDual GG) ∈ U) (w : U → ℕ)
    (hweight : ∀ (π : GroupIrreducibleRepresentation GG)
      (hπ : (Quotient.mk _ π : UnitaryDual GG) ∈ U),
      w ⟨Quotient.mk _ π, hπ⟩ = rankA a π.1)
    (hpos : 0 < w ⟨Quotient.mk _ tau, htU⟩) :
    (⟨Quotient.mk _ tau, htU⟩ : U) ∈ weightDerivative w (m : Ordinal.{1}) := by
  classical
  obtain ⟨W, hW, h0W, hall⟩ :=
    firstFamily_uniform_piece_neighborhood m k h p hp hpk r hr U hU htU a
  have htpos : 0 < rankA a tau.1 := by
    rw [← hweight tau htU]
    exact hpos
  have hmodel (x : {x : Fin k → ℂ // x ≠ 0}) (hx : x.1 ∈ W) (j : Fin k) :
      (Quotient.mk _ (q x j) : UnitaryDual GG) ∈ U := (hall x j hx).1
  have hmodelpos (x : {x : Fin k → ℂ // x ≠ 0}) (hx : x.1 ∈ W) (j : Fin k) :
      0 < rankA a (q x j).1 := by
    have hc : 0 < (firstFamilyKernelPiece m k h p hp hpk r hr
        (firstFamilyStabilizerKernel m k h p hp hpk r hr x) j).card :=
      Finset.card_pos.mpr ⟨j, firstFamilyKernelPiece_self m k h p hp hpk r hr _ j⟩
    exact (Nat.mul_pos hc htpos).trans_le (hall x j hx).2
  have hind := firstFamily_coordinate_mem_derivative m k h p hp hpk r hr
    a U hU w W hW hmodel (fun x hx j ↦ hweight (q x j) (hmodel x hx j)) hmodelpos
  obtain ⟨z, hz, hzc⟩ := firstFamily_exists_rank_one_sequence m k h p hp hpk r hr
  have hj (n : ℕ) : ∃ j : Fin k, (z n).1 j ≠ 0 := by
    by_contra hn
    push Not at hn
    apply (z n).2
    funext j
    exact hn j
  let j : ℕ → Fin k := fun n ↦ Classical.choose (hj n)
  have hjne (n : ℕ) : (z n).1 (j n) ≠ 0 := Classical.choose_spec (hj n)
  have hqt := firstFamily_varying_coordinate_classes_tendsto_tau
    m k h p hp hpk r hr z hz j
  let target : U := ⟨Quotient.mk _ tau, htU⟩
  obtain ⟨zU, hzU, heq⟩ := exists_subtype_sequence_eventually_eq U target
    (fun n ↦ Quotient.mk _ (q (z n) (j n))) hqt (hqt (hU.mem_nhds htU))
  have hzW : ∀ᶠ n in atTop, (z n).1 ∈ W := hz (hW.mem_nhds h0W)
  have hmem : ∀ᶠ n in atTop,
      zU n ∈ weightDerivative w ((m-1 : ℕ) : Ordinal.{1}) := by
    filter_upwards [hzW, heq] with n hn hne
    have he : zU n = (⟨Quotient.mk _ (q (z n) (j n)), hmodel (z n) hn (j n)⟩ : U) :=
      Subtype.ext hne
    rw [he]
    apply hind (m-1) (z n) hn
    rw [hzc]
    have hm := h.1
    omega
  have hneq : ∀ᶠ n in atTop, w (zU n) ≠ w target := by
    filter_upwards [hzW, heq] with n hn hne
    have he : zU n = (⟨Quotient.mk _ (q (z n) (j n)), hmodel (z n) hn (j n)⟩ : U) :=
      Subtype.ext hne
    rw [he, hweight (q (z n) (j n)) (hmodel (z n) hn (j n))]
    have ht : w target = rankA a tau.1 := hweight tau htU
    rw [ht]
    have hbound := (hall (z n) (j n) hn).2
    have hcard := firstFamily_active_piece_card_ge_two m k h p hp hpk r hr (z n) (j n) (hjne n)
    nlinarith
  have ht := mem_weightDerivative_nat_succ_of_tendsto w zU target hzU hneq (m-1) hmem
  have hm : m - 1 + 1 = m := by have hp := h.1; omega
  simpa only [hm] using ht
end Papers.PedersenFellMooreRanks

