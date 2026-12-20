module
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilySectionDerivatives
public import Papers.PedersenFellMooreRanks.Helpers.RankTransport
public import Papers.PedersenFellMooreRanks.Helpers.SectionComparison
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyFellUpper
public import Papers.PedersenFellMooreRanks.Helpers.ProductSectionRanks

/-! # FirstFamilyFellRank

Paper-owned proof helpers for the first-family Fell rank; no new literature axioms.
-/

@[expose] public section

universe u


namespace Papers.PedersenFellMooreRanks
open Set Ordinal
open scoped Topology
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "GG" => firstFamilyGroup m k h p hp hpk r hr
local notation "tau" => firstFamilyInflatedTau m k h p hp hpk r hr
local notation "rankA" => firstFamilyOperatorFinrank m k h p hp hpk r hr
set_option backward.isDefEq.respectTransparency false in
-- @node: helper:firstFamily-positiveSection-rank-lower
/-- Suppose m is positive and less than k, p is prime,
p is congruent to one modulo k, and r has order k.
If [the homeomorphism between the group dual and the group-algebra dual sends each
irreducible representation to its integrated representation](hyp:he), then [every positive
local section at the image of the distinguished inflated representation has weight-space
rank at least the ordinal ω times m plus one](goal). -/
lemma firstFamily_positiveSection_rank_lower
    (e : UnitaryDual GG ≃ₜ AlgebraDual (GroupAlgebra GG))
    (he : ∀ π : GroupIrreducibleRepresentation GG,
      ∃ hπ : (groupIntegratedRepresentation GG π.1).IsIrreducible,
        e (Quotient.mk _ π) = Quotient.mk _ ⟨groupIntegratedRepresentation GG π.1, hπ⟩)
    (s : PositiveLocalSection (GroupAlgebra GG) (e (Quotient.mk _ tau))) :
    omega0 * (m : Ordinal.{1}) + 1 ≤ spaceRank s.weight := by
  classical
  let V : Set (UnitaryDual GG) := e ⁻¹' s.U
  have hV : IsOpen V := s.data.2.1.preimage e.continuous
  have htV : (Quotient.mk _ tau : UnitaryDual GG) ∈ V := s.data.2.2.1
  let eV : V ≃ₜ s.U := {
    toFun x := ⟨e x.1, x.2⟩
    invFun y := ⟨e.symm y.1, by
      simpa only [V, mem_preimage, Function.comp_apply, e.apply_symm_apply] using y.2⟩
    left_inv x := Subtype.ext (e.symm_apply_apply x.1)
    right_inv y := Subtype.ext (e.apply_symm_apply y.1)
    continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk
      (fun x ↦ x.2)
    continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk
      (fun y ↦ by simpa only [V, mem_preimage, Function.comp_apply, e.apply_symm_apply] using y.2) }
  let w : V → ℕ := s.weight ∘ eV
  have hweight (π : GroupIrreducibleRepresentation GG)
      (hπV : (Quotient.mk _ π : UnitaryDual GG) ∈ V) :
      w ⟨Quotient.mk _ π, hπV⟩ = rankA s.element π.1 := by
    obtain ⟨hπ, hπe⟩ := he π
    change (positiveElementWeight (GroupAlgebra GG) s.algebra_domain
      s.element s.data.1.2.2 (e (Quotient.mk _ π))).toNat = _
    rw [hπe, positiveElementWeight_eq]
    let hfd : FiniteDimensional ℂ π.1.H :=
      semidirectGroup_moore _ _ (firstFamilyGroupAction m k h p hp hpk r hr) π
    let : FiniteDimensional ℂ (groupIntegratedRepresentation GG π.1).H := hfd
    have hclosed := (LinearMap.range
      ((groupIntegratedRepresentation GG π.1).ρ s.element).toLinearMap).closed_of_finiteDimensional
    rw [HilbertRepresentation.closedRangeDimension, hclosed.submodule_topologicalClosure_eq,
      HilbertRepresentation.hilbertDimension, if_pos
        (inferInstance : FiniteDimensional ℂ _), ENat.toNat_natCast]
    rfl
  have hpos : 0 < w ⟨Quotient.mk _ tau, htV⟩ :=
    ENat.toNat_pos (ne_of_gt (s.data.2.2.2.1 _ s.data.2.2.1).1)
      (ne_of_lt (s.data.2.2.2.1 _ s.data.2.2.1).2)
  have ht := firstFamily_tau_mem_derivative m k h p hp hpk r hr
    s.element V hV htV w hweight hpos
  have hts : (⟨e (Quotient.mk _ tau), s.data.2.2.1⟩ : s.U) ∈
      weightDerivative s.weight (m : Ordinal.{1}) := by
    change (⟨Quotient.mk _ tau, htV⟩ : V) ∈
      weightDerivative (s.weight ∘ eV) (m : Ordinal.{1}) at ht
    rw [weightDerivative_homeomorph_preimage] at ht
    exact ht
  have hpre := positiveLocalSection_preliminary_of_fellSpace (GroupAlgebra GG)
    (separableTypeIDual_is_fellSpace (GroupAlgebra GG) s.algebra_domain) s
  have ho : (m : Ordinal.{1}) ≤ pointOrder s.weight ⟨e (Quotient.mk _ tau), s.data.2.2.1⟩ :=
    (mem_weightDerivative_iff_le_pointOrder s.weight hpre _ _).mp hts
  calc
    omega0 * (m : Ordinal.{1}) + 1 ≤
        pointRank s.weight ⟨e (Quotient.mk _ tau), s.data.2.2.1⟩ := by
      apply add_le_add (mul_le_mul_right ho _)
      exact_mod_cast hpos
    _ ≤ spaceRank s.weight := Ordinal.le_iSup _ _
end Papers.PedersenFellMooreRanks



namespace Papers.PedersenFellMooreRanks
open Ordinal
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "GG" => firstFamilyGroup m k h p hp hpk r hr
local notation "tau" => firstFamilyInflatedTau m k h p hp hpk r hr

-- @node: helper:firstFamilyFellRank-ge
/-- If m is positive and less than k, p is prime,
p is congruent to one modulo k, r has order k, and
[the first-family group algebra is separable and of type I](hyp:hA), then
[the group's Fell rank is at least the ordinal ω times m plus one](goal). -/
lemma firstFamilyFellRank_ge (hA : Assumptions.pin_26 (GroupAlgebra GG)) :
    (((omega0 * m + 1 : Ordinal.{1}) : WithTop Ordinal.{1})) ≤ groupFellRank GG hA := by
  classical
  obtain ⟨e, he⟩ := groupAlgebraDualEquivalence_exists GG
  let t := e (Quotient.mk _ tau)
  have hpoint : (((omega0 * m + 1 : Ordinal.{1}) : WithTop Ordinal.{1})) ≤
      pointFellRank (GroupAlgebra GG) hA t := by
    apply product_le_pointFellRank (GroupAlgebra GG) hA
    intro s
    apply WithTop.coe_le_coe.mpr
    exact firstFamily_positiveSection_rank_lower m k h p hp hpk r hr e he s
  exact hpoint.trans (product_pointFellRank_le_global (GroupAlgebra GG) hA t)

-- @node: helper:firstFamilyFellRank
/-- If m is positive and less than k, p is prime,
p is congruent to one modulo k, r has order k, and
[the first-family group algebra is separable and of type I](hyp:hA), then
[the group's Fell rank equals the ordinal ω times m plus one](goal). -/
theorem firstFamilyFellRank (hA : Assumptions.pin_26 (GroupAlgebra GG)) :
    groupFellRank GG hA = (((omega0 * m + 1 : Ordinal.{1}) : WithTop Ordinal.{1})) :=
  le_antisymm (firstFamilyFellRank_le m k h p hp hpk r hr hA)
    (firstFamilyFellRank_ge m k h p hp hpk r hr hA)
end Papers.PedersenFellMooreRanks

