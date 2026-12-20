module
public import Papers.PedersenFellMooreRanks.T8
public import Papers.PedersenFellMooreRanks.Helpers.SectionComparison

/-!
# The rank bound from finite upper multiplicity
-/

public section

universe u

namespace Papers.PedersenFellMooreRanks


open Ordinal
-- @env: S2
variable (A : Type u) [NonUnitalCStarAlgebra A]
-- @node: helper:mu-rank-bound-from-inequality
/-- If [A is separable and of type I and t is the class of π](hyp:hA),
[M is at least one](hyp:hMpos), [π has upper multiplicity at most M](hyp:hmul), and
[A has the separability and type I data defining Fell rank](hyp:hpin26), then
[the Fell rank at t is at most ω · (M − 1) + 1](goal). -/
theorem fellRank_bound_of_upperMultiplicity_le (t : AlgebraDual.{u, u} A)
    (π : IrreducibleHilbertRepresentation.{u, u} A)
    (hA : Assumptions.mu_rank_objects A t π) (M : ℕ)
    (hMpos : 1 ≤ M) (hmul : upperMultiplicity π ≤ (M : ℕ∞))
    (hpin26 : Assumptions.pin_26 A) :
    pointFellRank A hpin26 t ≤ ((omega0 * (M - 1 : ℕ) + 1 : Ordinal.{u + 1}) :
      WithTop Ordinal.{u + 1}) := by
  change IsSeparableTypeIAlgebra A ∧ t = Quotient.mk _ π at hA
  rcases hA with ⟨hsepTypeI, rfl⟩
  have hobjects : Assumptions.mu_char_objects A M (Quotient.mk _ π) := by
    change 0 < M ∧ _
    exact ⟨by omega, by simp⟩
  rcases (upperMultiplicityCharacterization_proved (A := A) M π hobjects).1 hmul with
    ⟨a, ha, V, hV, hπV, hupper⟩
  let U : Set (AlgebraDual.{u, u} A) := V
  have hU : IsOpen U := hV
  have htU : Quotient.mk _ π ∈ U := hπV
  have hweight (x : AlgebraDual.{u, u} A) (hx : x ∈ U) :
      0 < positiveElementWeight A hpin26 a ha x ∧
        positiveElementWeight A hpin26 a ha x < ⊤ := by
    have hranks := hupper x hx
    constructor
    · simpa [positiveElementWeight] using
        (lt_of_lt_of_le (by norm_num : (0 : ℕ∞) < 1) hranks.1)
    · simpa [positiveElementWeight] using
        (lt_of_le_of_lt hranks.2 (ENat.coe_lt_top M))
  have hF : FellSpace (AlgebraDual.{u, u} A) :=
    separableTypeIDual_is_fellSpace A hsepTypeI
  have hUsecond : SecondCountableTopology U :=
    (fellSpace_open hF U hU).secondCountable
  let s : PositiveLocalSection A (Quotient.mk _ π) :=
    ⟨hpin26,
      ⟨(U, ⟨a, ha⟩), hU, htU, hweight,
        ⟨hUsecond,
          ⟨weight_inequality_subtype _
            (positiveElementWeight_weight_inequality A hpin26 a ha) U⟩⟩⟩⟩
  have hpre : PreliminarySpace s.U s.weight :=
    positiveLocalSection_preliminary_of_fellSpace A hF s
  let v : Fin M → ℕ := fun j ↦ j.val + 1
  have hRange : Assumptions.finite_weight_range s.weight M v := by
    constructor
    · intro i j hij
      change i.val < j.val at hij
      dsimp [v]
      omega
    · intro x
      have hxpos : 1 ≤ s.weight x := by
        have hp : 0 < (positiveElementWeight A hpin26 a ha x.1).toNat :=
          ENat.toNat_pos (ne_of_gt (hweight x.1 x.2).1)
            (ne_of_lt (hweight x.1 x.2).2)
        change 1 ≤ (positiveElementWeight A hpin26 a ha x.1).toNat
        omega
      have hxle : s.weight x ≤ M := by
        have hxV : x.1 ∈ V := by
          simpa [s, PositiveLocalSection.U, U] using x.2
        change (positiveElementWeight A hpin26 a ha x.1).toNat ≤ M
        exact ENat.toNat_le_of_le_natCast (by
          simpa [positiveElementWeight] using (hupper x.1 hxV).2)
      refine ⟨⟨s.weight x - 1, by omega⟩, ?_⟩
      dsimp [v]
      omega
  have hbk : Assumptions.bk_1 M := by
    change 1 ≤ M
    exact hMpos
  have hrank : spaceRank s.weight ≤ omega0 * (M - 1 : ℕ) + 1 := by
    have hb := finiteWeight_rank_bounds (w := s.weight) hpre M v hRange hbk
    simpa [v] using hb.2
  have hsec : Nonempty (PositiveLocalSection A (Quotient.mk _ π)) := ⟨s⟩
  have hfell : pointFellRank A hpin26 (Quotient.mk _ π) ≤
      ((spaceRank s.weight : Ordinal.{u + 1}) : WithTop Ordinal.{u + 1}) := by
    simp only [pointFellRank, ordinalInfimum, if_pos hsec]
    exact WithTop.coe_le_coe.mpr (csInf_le' (Set.mem_range_self s))
  calc
    pointFellRank A hpin26 (Quotient.mk _ π) ≤
        ((spaceRank s.weight : Ordinal.{u + 1}) : WithTop Ordinal.{u + 1}) := hfell
    _ ≤ ((omega0 * (M - 1 : ℕ) + 1 : Ordinal.{u + 1}) : WithTop Ordinal.{u + 1}) :=
      WithTop.coe_le_coe.mpr hrank

-- @node: prop:mu-rank
/-- If [A is separable and of type I and t is the class of π](hyp:hA),
[π has finite upper multiplicity M](hyp:hM), and [A has the separability and type I
data defining Fell rank](hyp:hpin26), then [the Fell rank at t is at most
ω · (M − 1) + 1](goal). -/
theorem fellRank_bound_of_upperMultiplicity (t : AlgebraDual.{u, u} A)
    (π : IrreducibleHilbertRepresentation.{u, u} A)
    (hA : Assumptions.mu_rank_objects A t π) (M : ℕ)
    (hM : Assumptions.mu_rank_finite_multiplicity A π M)
    (hpin26 : Assumptions.pin_26 A) :
    pointFellRank A hpin26 t ≤ ((omega0 * (M - 1 : ℕ) + 1 : Ordinal.{u + 1}) :
      WithTop Ordinal.{u + 1}) := by
  change upperMultiplicity π = (M : ℕ∞) at hM
  have hMpos : 1 ≤ M := by
    have h : (1 : ℕ∞) ≤ (M : ℕ∞) := by
      simpa [hM] using one_le_upperMultiplicity π
    exact_mod_cast h
  have hmul : upperMultiplicity π ≤ (M : ℕ∞) := by
    rw [hM]
  exact fellRank_bound_of_upperMultiplicity_le A t π hA M hMpos hmul hpin26


end Papers.PedersenFellMooreRanks
