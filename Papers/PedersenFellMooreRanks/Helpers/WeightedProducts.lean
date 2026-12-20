module
public import Papers.PedersenFellMooreRanks.Helpers.RankTransport
public import Mathlib.Topology.Constructions.SumProd

/-!
# Products of finite-order weighted spaces
-/

@[expose] public section

universe u
namespace Papers.PedersenFellMooreRanks
open Set Ordinal Order
open scoped Topology
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- In [a preliminary weighted space](hyp:hX), if [the point orders are given by a
natural-number-valued function](hyp:ho), then [each point has an open neighborhood on which
orders never exceed its order and points of equal order have the same weight as it](goal). -/
lemma finiteOrder_neighborhood (w : X → ℕ) (hX : PreliminarySpace X w)
    (o : X → ℕ) (ho : ∀ x, pointOrder w x = (o x : Ordinal.{u})) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, o y ≤ o x ∧ (o y = o x → w y = w x) := by
  have hx := mem_weightStratum_pointOrder w hX x
  rw [ho x, weightStratum_eq_localConstancyLocus] at hx
  obtain ⟨hxD, U, hU, hxU, hconst⟩ := hx
  refine ⟨U, hU, hxU, ?_⟩
  intro y hyU
  have hle : o y ≤ o x := by
    by_contra hn
    have hnext : (o x : Ordinal.{u}) + 1 ≤ pointOrder w y := by
      rw [ho y]
      exact_mod_cast (show o x + 1 ≤ o y by omega)
    have hyNext := (mem_weightDerivative_iff_le_pointOrder w hX y _).mpr hnext
    have hyD : y ∈ weightDerivative w (o x : Ordinal.{u}) :=
      (mem_weightDerivative_iff_le_pointOrder w hX y _).mpr
        (le_trans (le_self_add : (o x : Ordinal.{u}) ≤ (o x : Ordinal.{u}) + 1) hnext)
    have hyLC : y ∈ localConstancyLocus w (weightDerivative w (o x : Ordinal.{u})) :=
      ⟨hyD, U, hU, hyU, fun z hz ↦ (hconst z hz).trans (hconst y ⟨hyU, hyD⟩).symm⟩
    rw [← weightStratum_eq_localConstancyLocus] at hyLC
    exact hyLC.2 hyNext
  refine ⟨hle, ?_⟩
  intro heq
  apply hconst y
  refine ⟨hyU, ?_⟩
  rw [mem_weightDerivative_iff_le_pointOrder w hX, ho y, heq]

/-- For [a preliminary weighted first factor](hyp:hX) and [a preliminary weighted second
factor](hyp:hY), suppose [the first factor's orders are given by its specified natural-number
function](hyp:hoX) and [the second factor's orders by its specified natural-number
function](hyp:hoY). Then [a pair belongs to the derivative at a natural-number stage for the
product weight exactly when that stage is at most the sum of the two factor orders](goal). -/
lemma weightDerivative_nat_product (wX : X → ℕ) (wY : Y → ℕ)
    (hX : PreliminarySpace X wX) (hY : PreliminarySpace Y wY)
    (oX : X → ℕ) (oY : Y → ℕ)
    (hoX : ∀ x, pointOrder wX x = (oX x : Ordinal.{u}))
    (hoY : ∀ y, pointOrder wY y = (oY y : Ordinal.{u})) :
    ∀ (k : ℕ) (p : X × Y),
      p ∈ weightDerivative (fun p : X × Y ↦ wX p.1 * wY p.2) (k : Ordinal.{u}) ↔
        k ≤ oX p.1 + oY p.2 := by
  have hxpos : ∀ x, 0 < wX x := hX.qualification.choose_spec.2
  have hypos : ∀ y, 0 < wY y := hY.qualification.choose_spec.2
  have hxD (x : X) (i : ℕ) :
      x ∈ weightDerivative wX (i : Ordinal.{u}) ↔ i ≤ oX x := by
    rw [mem_weightDerivative_iff_le_pointOrder wX hX, hoX x]
    exact_mod_cast (Iff.rfl : i ≤ oX x ↔ i ≤ oX x)
  have hyD (y : Y) (i : ℕ) :
      y ∈ weightDerivative wY (i : Ordinal.{u}) ↔ i ≤ oY y := by
    rw [mem_weightDerivative_iff_le_pointOrder wY hY, hoY y]
    exact_mod_cast (Iff.rfl : i ≤ oY y ↔ i ≤ oY y)
  intro k
  induction k with
  | zero =>
    intro p
    simp [weightDerivative, OrdinalApprox.gfpApprox_zero]
  | succ k ih =>
    intro p
    have hsucc : ((k + 1 : ℕ) : Ordinal.{u}) = (k : Ordinal.{u}) + 1 := by simp
    rw [hsucc]
    have hDsucc :
        weightDerivative (fun p : X × Y ↦ wX p.1 * wY p.2) ((k : Ordinal.{u}) + 1) =
          weightDerivative (fun p : X × Y ↦ wX p.1 * wY p.2) (k : Ordinal.{u}) \
            localConstancyLocus (fun p : X × Y ↦ wX p.1 * wY p.2)
              (weightDerivative (fun p : X × Y ↦ wX p.1 * wY p.2) (k : Ordinal.{u})) := by
      unfold weightDerivative
      rw [OrdinalApprox.gfpApprox_add_one _ (subset_univ _) (k : Ordinal.{u})]
      rfl
    rw [hDsucc]
    constructor
    · rintro ⟨hp, hnot⟩
      have hle := (ih p).mp hp
      by_contra hn
      have heq : k = oX p.1 + oY p.2 := by omega
      obtain ⟨U, hU, hpU, hUorder⟩ := finiteOrder_neighborhood wX hX oX hoX p.1
      obtain ⟨V, hV, hpV, hVorder⟩ := finiteOrder_neighborhood wY hY oY hoY p.2
      apply hnot
      refine ⟨hp, U ×ˢ V, hU.prod hV, ⟨hpU, hpV⟩, ?_⟩
      intro q hq
      obtain ⟨hxle, hxw⟩ := hUorder q.1 hq.1.1
      obtain ⟨hyle, hyw⟩ := hVorder q.2 hq.1.2
      have hqle := (ih q).mp hq.2
      have hxEq : oX q.1 = oX p.1 := by omega
      have hyEq : oY q.2 = oY p.2 := by omega
      exact congrArg₂ (· * ·) (hxw hxEq) (hyw hyEq)
    · intro hle
      have hp : p ∈ weightDerivative (fun p : X × Y ↦ wX p.1 * wY p.2)
          (k : Ordinal.{u}) := (ih p).mpr (by omega)
      refine ⟨hp, ?_⟩
      rintro ⟨_, W, hW, hpW, hconst⟩
      obtain ⟨U, V, hU, hpU, hV, hpV, hUV⟩ :=
        mem_nhds_prod_iff'.mp (hW.mem_nhds hpW)
      let i := min k (oX p.1)
      let j := k - i
      have hi : i ≤ oX p.1 := by simp [i]
      have hj : j ≤ oY p.2 := by dsimp [i, j]; omega
      have hij : i + j = k := by dsimp [i, j]; omega
      by_cases hiLt : i < oX p.1
      · have hxLC : p.1 ∈ localConstancyLocus wX (weightDerivative wX (i : Ordinal.{u})) := by
          refine ⟨(hxD p.1 i).mpr hi, U, hU, hpU, ?_⟩
          intro x hx
          have hix := (hxD x i).mp hx.2
          have hq := (ih (x, p.2)).mpr (show k ≤ oX x + oY p.2 by omega)
          have hh := hconst (x, p.2) ⟨hUV ⟨hx.1, hpV⟩, hq⟩
          exact mul_right_cancel₀ (Nat.ne_of_gt (hypos p.2)) hh
        rw [← weightStratum_eq_localConstancyLocus] at hxLC
        apply hxLC.2
        have hix : i + 1 ≤ oX p.1 := by omega
        simpa using (hxD p.1 (i + 1)).mpr hix
      · have hjLt : j < oY p.2 := by omega
        have hyLC : p.2 ∈ localConstancyLocus wY (weightDerivative wY (j : Ordinal.{u})) := by
          refine ⟨(hyD p.2 j).mpr hj, V, hV, hpV, ?_⟩
          intro y hy
          have hjy := (hyD y j).mp hy.2
          have hq := (ih (p.1, y)).mpr (show k ≤ oX p.1 + oY y by omega)
          have hh := hconst (p.1, y) ⟨hUV ⟨hpU, hy.1⟩, hq⟩
          exact mul_left_cancel₀ (Nat.ne_of_gt (hxpos p.1)) hh
        rw [← weightStratum_eq_localConstancyLocus] at hyLC
        apply hyLC.2
        have hjy : j + 1 ≤ oY p.2 := by omega
        simpa using (hyD p.2 (j + 1)).mpr hjy

/-- If [a point belongs to the weighted stratum with a given ordinal index](hyp:hx), then
[its point order equals that index](goal). -/
lemma pointOrder_eq_of_mem_stratum (w : X → ℕ) (x : X)
    (α : Ordinal.{u}) (hx : x ∈ weightStratum w α) : pointOrder w x = α := by
  have huniq (β : Ordinal.{u}) (hβ : x ∈ weightStratum w β) : β = α := by
    apply le_antisymm
    · by_contra hn
      exact hx.2 (weightDerivative_antitone w (add_one_le_of_lt (lt_of_not_ge hn)) hβ.1)
    · by_contra hn
      exact hβ.2 (weightDerivative_antitone w (add_one_le_of_lt (lt_of_not_ge hn)) hx.1)
  have hs : {β | x ∈ weightStratum w β} = {α} := by
    ext β
    exact ⟨fun h ↦ huniq β h, fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hx⟩
  simp only [pointOrder, hs, csInf_singleton]

/-- For [a preliminary weighted first factor](hyp:hX) and [a preliminary weighted second
factor](hyp:hY), if [all point orders in the first factor are finite](hyp:hfinX) and
[all point orders in the second factor are finite](hyp:hfinY), then
[the order of a pair for the product weight equals the ordinal sum of its two factor
orders](goal). -/
lemma pointOrder_product_finite (wX : X → ℕ) (wY : Y → ℕ)
    (hX : PreliminarySpace X wX) (hY : PreliminarySpace Y wY)
    (hfinX : ∀ x, pointOrder wX x < omega0)
    (hfinY : ∀ y, pointOrder wY y < omega0) (p : X × Y) :
    pointOrder (fun p : X × Y ↦ wX p.1 * wY p.2) p =
      pointOrder wX p.1 + pointOrder wY p.2 := by
  classical
  have hnatX : ∀ x, ∃ n : ℕ, pointOrder wX x = (n : Ordinal.{u}) :=
    fun x ↦ Ordinal.lt_omega0.mp (hfinX x)
  have hnatY : ∀ y, ∃ n : ℕ, pointOrder wY y = (n : Ordinal.{u}) :=
    fun y ↦ Ordinal.lt_omega0.mp (hfinY y)
  choose oX hoX using hnatX
  choose oY hoY using hnatY
  have hD := weightDerivative_nat_product wX wY hX hY oX oY hoX hoY
  have hx : p ∈ weightStratum (fun p : X × Y ↦ wX p.1 * wY p.2)
      ((oX p.1 + oY p.2 : ℕ) : Ordinal.{u}) := by
    refine ⟨(hD _ p).mpr le_rfl, ?_⟩
    intro hn
    have hnext : p ∈ weightDerivative (fun p : X × Y ↦ wX p.1 * wY p.2)
        ((oX p.1 + oY p.2 + 1 : ℕ) : Ordinal.{u}) := by simpa using hn
    have hbad := (hD _ p).mp hnext
    omega
  rw [hoX, hoY]
  simpa using pointOrder_eq_of_mem_stratum _ p _ hx

end Papers.PedersenFellMooreRanks
