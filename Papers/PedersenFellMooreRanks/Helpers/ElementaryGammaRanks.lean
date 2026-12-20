module

public import Papers.PedersenFellMooreRanks.Helpers.ElementaryFiniteGroups
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.Ring
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryRepresentationTools
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryCompactRanks

/-!
# Finite signed-cyclic rank factors

The natural k-dimensional action of Gamma_k on complex-valued functions on C_k multiplies
coordinates by the independent signs from (C_2)^k and shifts them by the cyclic quotient.
The resulting irreducible attains the universal dimension bound k. Compact dual discreteness
then gives the finite rank pair (1,k), including the endpoint k=1.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks

/-- The [complex sign character of the cyclic group of order two](goal) sends zero to one
and one to minus one. -/
noncomputable def gammaSign : AddChar (ZMod 2) ℂ :=
  AddChar.zmodChar 2 (ζ := -1) (by norm_num)

/-- For [a cycle length k](hyp:k), [a cyclic shift s](hyp:s), [a binary coordinate
vector n](hyp:n), and [a position i](hyp:i), [the i-th entry of the shifted vector equals
the entry of n at i plus s](goal). -/
lemma gammaAction_apply (k : ℕ) (s : Multiplicative (ZMod k))
    (n : Multiplicative (ZMod k → ZMod 2)) (i : ZMod k) :
    (gammaAction k s n).toAdd i = n.toAdd (i + s.toAdd) :=
  Classical.choose_spec (gammaAction_exists k) s n i

/-- For [a cycle length k](hyp:k) with [k at least one](hyp:hk) and [an element g of the
signed cyclic group](hyp:g), the [signed-shift linear operator on complex coordinate
vectors](goal) multiplies each coordinate by the sign specified by g and shifts the
argument by the cyclic component of g. -/
noncomputable def gammaNaturalAction (k : ℕ) (hk : 1 ≤ k) (g : gammaGroup k hk) :
    (ZMod k → ℂ) →ₗ[ℂ] (ZMod k → ℂ) where
  toFun v i := gammaSign (g.left.toAdd i) * v (i + g.right.toAdd)
  map_add' v w := by ext i; simp [mul_add]
  map_smul' c v := by ext i; simp [mul_left_comm]

/-- For [a cycle length k](hyp:k) with [k at least one](hyp:hk), the [natural representation
of the signed cyclic group on k complex coordinates](goal) acts by coordinate signs and
cyclic shifts. -/
noncomputable def gammaNaturalRepresentation (k : ℕ) (hk : 1 ≤ k) :
    Representation ℂ (gammaGroup k hk) (ZMod k → ℂ) where
  toFun := gammaNaturalAction k hk
  map_one' := by
    ext v i
    change gammaSign 0 * v (i + 0) = v i
    simp [gammaSign]
  map_mul' g h := by
    ext v i
    change gammaSign (g.left.toAdd i + (gammaAction k g.right h.left).toAdd i) *
        v (i + (g.right.toAdd + h.right.toAdd)) =
      gammaSign (g.left.toAdd i) *
        (gammaSign (h.left.toAdd (i + g.right.toAdd)) *
          v ((i + g.right.toAdd) + h.right.toAdd))
    rw [gammaAction_apply, AddChar.map_add_eq_mul, add_assoc, mul_assoc]

end Papers.PedersenFellMooreRanks




namespace Papers.PedersenFellMooreRanks

/-- [The complex sign character takes the value one at zero](goal). -/
@[simp] lemma gammaSign_zero : gammaSign 0 = 1 := AddChar.map_zero_eq_one _
/-- [The complex sign character takes the value minus one at one modulo two](goal). -/
@[simp] lemma gammaSign_one : gammaSign (1 : ZMod 2) = (-1 : ℂ) := by
  rw [gammaSign, AddChar.zmodChar_apply, ZMod.val_one_eq_one_mod]
  norm_num

/-- For [a cycle length k](hyp:k) with [k at least one](hyp:hk) and [a position i](hyp:i),
the [coordinate-flip element of the signed cyclic group](goal) reverses the sign of the
i-th coordinate and fixes all other coordinates. -/
noncomputable def gammaCoordinateFlip (k : ℕ) (hk : 1 ≤ k) (i : ZMod k) :
    gammaGroup k hk :=
  SemidirectProduct.inl (Multiplicative.ofAdd (Pi.single i 1))

/-- For [a cycle length k](hyp:k) with [k at least one](hyp:hk) and [a residue s modulo k](hyp:s),
the [pure cyclic-shift element](goal) shifts coordinate arguments by s without changing signs. -/
noncomputable def gammaShift (k : ℕ) (hk : 1 ≤ k) (s : ZMod k) : gammaGroup k hk :=
  SemidirectProduct.inr (Multiplicative.ofAdd s)

/-- For [a cycle length k](hyp:k) with [k at least one](hyp:hk), [a position i](hyp:i), and
[a complex coordinate vector v](hyp:v), [subtracting the result of flipping coordinate i
from v gives the vector supported at i with value twice the i-th entry of v](goal). -/
lemma gammaNaturalRepresentation_coordinate (k : ℕ) (hk : 1 ≤ k)
    (i : ZMod k) (v : ZMod k → ℂ) :
    v - gammaNaturalRepresentation k hk (gammaCoordinateFlip k hk i) v =
      (2 * v i) • Pi.single i (1 : ℂ) := by
  classical
  ext j
  change v j - gammaSign ((Pi.single i (1 : ZMod 2) : ZMod k → ZMod 2) j) * v (j + 0) =
    (2 * v i) * ((Pi.single i (1 : ℂ) : ZMod k → ℂ) j)
  by_cases h : j = i
  · subst j
    simp
    ring
  · simp [h]

/-- For [a cycle length k](hyp:k) with [k at least one](hyp:hk), [a cyclic shift s](hyp:s),
and [a position i](hyp:i), [the natural representation of the shift sends the unit vector
at i to the unit vector at i minus s](goal). -/
lemma gammaNaturalRepresentation_shift_single (k : ℕ) (hk : 1 ≤ k)
    (s i : ZMod k) :
    gammaNaturalRepresentation k hk (gammaShift k hk s) (Pi.single i (1 : ℂ)) =
      Pi.single (i - s) 1 := by
  classical
  ext j
  change gammaSign 0 * (Pi.single i (1 : ℂ) : ZMod k → ℂ) (j + s) =
    (Pi.single (i - s) (1 : ℂ) : ZMod k → ℂ) j
  by_cases h : j = i - s
  · subst j
    simp
  · have h' : j + s ≠ i := fun he ↦ h (eq_sub_iff_add_eq.mpr he)
    simp [h, h']

end Papers.PedersenFellMooreRanks




namespace Papers.PedersenFellMooreRanks

/-- For [a cycle length k](hyp:k) with [k at least one](hyp:hk), [the natural signed-shift
representation is irreducible: its only invariant complex linear subspaces are zero and
the whole space](goal). -/
theorem gammaNaturalRepresentation_isIrreducible (k : ℕ) (hk : 1 ≤ k) :
    (gammaNaturalRepresentation k hk).IsIrreducible := by
  classical
  have : NeZero k := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hk)⟩
  apply IsSimpleOrder.of_forall_eq_top
  intro W hW
  have hW' : W.toSubmodule ≠ ⊥ := by
    intro he
    apply hW
    apply Subrepresentation.toSubmodule_injective
    simpa only [Subrepresentation.toSubmodule_bot] using he
  obtain ⟨v, hv, hvne⟩ := W.toSubmodule.ne_bot_iff.mp hW'
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hvne
  change v i ≠ 0 at hi
  have hp : (2 * v i) • Pi.single i (1 : ℂ) ∈ W.toSubmodule := by
    rw [← gammaNaturalRepresentation_coordinate k hk i v]
    exact W.toSubmodule.sub_mem hv
      (W.apply_mem_toSubmodule (gammaCoordinateFlip k hk i) hv)
  have hei : Pi.single i (1 : ℂ) ∈ W.toSubmodule := by
    have hc : (2 * v i : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hi
    have hm := W.toSubmodule.smul_mem (2 * v i)⁻¹ hp
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hm
  have hj (j : ZMod k) : Pi.single j (1 : ℂ) ∈ W.toSubmodule := by
    have hm := W.apply_mem_toSubmodule (gammaShift k hk (i - j)) hei
    rw [gammaNaturalRepresentation_shift_single] at hm
    have he : i - (i - j) = j := by ring
    simpa only [he] using hm
  apply Subrepresentation.toSubmodule_injective
  change W.toSubmodule = (⊤ : Submodule ℂ (ZMod k → ℂ))
  apply (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun ℂ (ZMod k))).mpr
  intro j
  simpa only [Pi.basisFun_apply] using hj j

end Papers.PedersenFellMooreRanks




namespace Papers.PedersenFellMooreRanks

-- keep: Preserve gammaNaturalRepresentation_finrank as an independent law or endpoint of the draft's concrete GammaRanks model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- For [a cycle length k](hyp:k) with [k at least one](hyp:hk), [the space of complex-valued
functions on the residues modulo k has complex dimension k](goal). -/
lemma gammaNaturalRepresentation_finrank (k : ℕ) (hk : 1 ≤ k) :
    Module.finrank ℂ (ZMod k → ℂ) = k := by
  have : NeZero k := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hk)⟩
  simp [ZMod.card]

/-- For [a cycle length k](hyp:k) with [k at least one](hyp:hk), the [natural irreducible
unitary representation of the signed cyclic group](goal) realizes the signed-shift action
on a complex Hilbert space of dimension k. -/
noncomputable def gammaIrreducibleRepresentation (k : ℕ) (hk : 1 ≤ k) :
    GroupIrreducibleRepresentation (gammaGroup k hk) := by
  have : NeZero k := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hk)⟩
  exact finiteAlgebraicIrrepToPaper (gammaNaturalRepresentation k hk)
    (Pi.basisFun ℂ (ZMod k)) (gammaNaturalRepresentation_isIrreducible k hk)

/-- For [a cycle length k](hyp:k) with [k at least one](hyp:hk), [the Hilbert space of the
natural irreducible unitary representation has complex dimension k](goal). -/
lemma gammaIrreducibleRepresentation_finrank (k : ℕ) (hk : 1 ≤ k) :
    Module.finrank ℂ (gammaIrreducibleRepresentation k hk).1.H = k := by
  have : NeZero k := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hk)⟩
  change Module.finrank ℂ (EuclideanSpace ℂ (ZMod k)) = k
  simp [ZMod.card]

end Papers.PedersenFellMooreRanks



namespace Papers.PedersenFellMooreRanks

open Ordinal

/-- For [a cycle length k](hyp:k) with [k at least one](hyp:hk) and [an irreducible unitary
representation of the signed cyclic group](hyp:π), [its complex dimension is at most k](goal). -/
lemma gamma_irreducible_finrank_le (k : ℕ) (hk : 1 ≤ k)
    (π : GroupIrreducibleRepresentation (gammaGroup k hk)) :
    Module.finrank ℂ π.1.H ≤ k := by
  have : NeZero k := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hk)⟩
  have := finiteGroup_irreducible_finiteDimensional π
  have hi := toAlgebraicRepresentation_isIrreducible π.1 π.2
  have hd := finiteAbelianSemidirect_finrank_le (gammaAction k)
    π.1.toAlgebraicRepresentation hi
  have hc : Nat.card (Multiplicative (ZMod k)) = k := by
    rw [Nat.card_congr Multiplicative.toAdd]
    simp [Nat.card_eq_fintype_card, ZMod.card]
  exact hd.trans_eq hc

/-- For [a cycle length k](hyp:k) with [k at least one](hyp:hk) and [a unitary equivalence
class q of irreducible representations of the signed cyclic group](hyp:q), [the natural
weight of q is at most k](goal). -/
lemma gammaNaturalWeight_le (k : ℕ) (hk : 1 ≤ k)
    (q : UnitaryDual (gammaGroup k hk)) :
    groupNaturalWeight (gammaGroup k hk) q ≤ k := by
  induction q using Quotient.inductionOn with
  | h π =>
    have := finiteGroup_irreducible_finiteDimensional π
    rw [groupNaturalWeight_mk]
    exact gamma_irreducible_finrank_le k hk π

/-- For [a cycle length k](hyp:k) with [k at least one](hyp:hk), the [second-countability
structure of the signed cyclic group](goal) ensures that its topology has a countable base. -/
instance gammaGroupSecondCountable (k : ℕ) (hk : 1 ≤ k) :
    SecondCountableTopology (gammaGroup k hk) :=
  DiscreteTopology.secondCountableTopology_of_countable

/-- For [a cycle length k](hyp:k) with [k at least one](hyp:hk), [the full group C*-algebra
of the signed cyclic group satisfies the assumptions required for the rank domain](goal). -/
theorem gamma_rankDomain (k : ℕ) (hk : 1 ≤ k) :
    Assumptions.pin_26 (GroupAlgebra (gammaGroup k hk)) :=
  groupPin26_of_moore (gammaGroup k hk) inferInstance
    (finiteGroup_isMoore (G := gammaGroup k hk))

/-- For [a cycle length k](hyp:k) with [k at least one](hyp:hk), [the Pedersen rank of the
signed cyclic group equals the finite ordinal k](goal). -/
theorem gamma_pedersenRank (k : ℕ) (hk : 1 ≤ k) :
    groupPedersenRank (gammaGroup k hk) = (k : Ordinal.{1}) := by
  have : DiscreteTopology (UnitaryDual (gammaGroup k hk)) :=
    compactDual_discrete (gammaGroup k hk)
  change spaceRank (groupNaturalWeight (gammaGroup k hk)) = _
  rw [discrete_spaceRank_eq_iSup_weight]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro q
    exact_mod_cast gammaNaturalWeight_le k hk q
  · let π := gammaIrreducibleRepresentation k hk
    have := finiteGroup_irreducible_finiteDimensional π
    have hw : groupNaturalWeight (gammaGroup k hk) (Quotient.mk _ π) = k := by
      rw [groupNaturalWeight_mk, gammaIrreducibleRepresentation_finrank]
    calc (k : Ordinal.{1}) =
        (groupNaturalWeight (gammaGroup k hk) (Quotient.mk _ π) : Ordinal.{1}) := by rw [hw]
      _ ≤ ⨆ q : UnitaryDual (gammaGroup k hk),
          (groupNaturalWeight (gammaGroup k hk) q : Ordinal.{1}) :=
        Ordinal.le_iSup (fun q : UnitaryDual (gammaGroup k hk) ↦
          (groupNaturalWeight (gammaGroup k hk) q : Ordinal.{1})) (Quotient.mk _ π)

/-- For [a cycle length k](hyp:k) with [k at least one](hyp:hk), [the Fell rank of the signed
cyclic group equals one](goal). -/
theorem gamma_fellRank (k : ℕ) (hk : 1 ≤ k) :
    groupFellRank (gammaGroup k hk) (gamma_rankDomain k hk) = 1 :=
  groupFellRank_eq_one_of_discreteDual (gammaGroup k hk) (gamma_rankDomain k hk)
    (finiteGroup_isMoore (G := gammaGroup k hk)) (compactDual_discrete (gammaGroup k hk))
    (unitaryDual_nonempty (gammaGroup k hk))

/-- For [a cycle length k](hyp:k) with [k at least one](hyp:hk), [the signed cyclic group
has Fell rank one and Pedersen rank equal to the finite ordinal k](goal). -/
theorem gamma_rankPair (k : ℕ) (hk : 1 ≤ k) :
    groupFellRank (gammaGroup k hk) (gamma_rankDomain k hk) = 1 ∧
      groupPedersenRank (gammaGroup k hk) = (k : Ordinal.{1}) :=
  ⟨gamma_fellRank k hk, gamma_pedersenRank k hk⟩

end Papers.PedersenFellMooreRanks

