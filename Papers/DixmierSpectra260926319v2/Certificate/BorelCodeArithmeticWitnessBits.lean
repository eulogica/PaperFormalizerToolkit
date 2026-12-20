module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeArithmeticGenerators
public import Papers.DixmierSpectra260926319v2.Certificate.BaireRawQuotientWitness

/-!
# Arithmetic formulas for the bits in quotient-witness tests

A truth real supplies the local truth assignment and the specified
root value. Carrier and relation tests use the fixed coordinate
generators and their rectangles.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

universe u

variable {ρ : Type u}

/-- Check the prescribed root bit of the truth real. -/
def rootValueFormula (truth : ρ) (bit : ℕ) : Formula ρ 0 :=
  .equal (read truth (number (Encodable.encode ([] : Address)))) (number bit)

theorem holds_rootValueFormula (reals : ρ → ℕ → ℕ) (truth : ρ) (bit : ℕ) :
    Holds reals (rootValueFormula truth bit) Fin.elim0 ↔
      labelsOfReal (reals truth) [] = bit := by
  simp only [rootValueFormula, holds_equal, eval_read, eval_number, labelsOfReal]

/-- Test the supplied truth real and its root bit at a Baire point. -/
def pointBitFormula (code truth point : ρ) (bit : ℕ) : Formula ρ 0 :=
  truthAssignmentFormula code truth (coordinateMembershipFormula point (level (Fin.last 1))) ⊓
    rootValueFormula truth bit

theorem holds_pointBitFormula (reals : ρ → ℕ → ℕ) (code truth point : ρ) (bit : ℕ) :
    Holds reals (pointBitFormula code truth point bit) Fin.elim0 ↔
      TruthValueAt baireGenerator (reals code) (reals point) (reals truth) bit := by
  simp only [pointBitFormula, holds_inf, holds_baireTruthAssignmentFormula,
    holds_rootValueFormula, TruthValueAt]

/-- The point formula also tests a code over the generators restricted
to the carrier of its representative. -/
theorem holds_carrierPointBitFormula (reals : ρ → ℕ → ℕ) (code truth point : ρ) (bit : ℕ)
    {S : Set (ℕ → ℕ)} (x : S) (hx : reals point = x.val) :
    Holds reals (pointBitFormula code truth point bit) Fin.elim0 ↔
      TruthValueAt (baireCarrierGenerator S) (reals code) x (reals truth) bit := by
  rw [holds_pointBitFormula, hx] <;> rfl

/-- Test a supplied truth real for a relation code at a pair of points. -/
def pairBitFormula (code truth left right : ρ) (bit : ℕ) : Formula ρ 0 :=
  truthAssignmentFormula code truth (pairMembershipFormula left right (level (Fin.last 1))) ⊓
    rootValueFormula truth bit

theorem holds_pairBitFormula (reals : ρ → ℕ → ℕ) (code truth left right : ρ) (bit : ℕ) :
    Holds reals (pairBitFormula code truth left right bit) Fin.elim0 ↔
      TruthValueAt bairePairGenerator (reals code) (reals left, reals right) (reals truth) bit := by
  simp only [pairBitFormula, holds_inf, holds_bairePairTruthAssignmentFormula,
    holds_rootValueFormula, TruthValueAt]

theorem holds_carrierPairBitFormula (reals : ρ → ℕ → ℕ) (code truth left right : ρ) (bit : ℕ)
    {S T : Set (ℕ → ℕ)} (x : S) (y : T) (hx : reals left = x.val) (hy : reals right = y.val) :
    Holds reals (pairBitFormula code truth left right bit) Fin.elim0 ↔
      TruthValueAt (baireCarrierPairGenerator S T) (reals code) (x, y) (reals truth) bit := by
  rw [holds_pairBitFormula, hx, hy] <;> rfl

/-- A true carrier bit lets an ambient point replace a subtype witness. -/
theorem exists_carrier_iff_exists_trueBit {S : Set (ℕ → ℕ)} {code : ℕ → ℕ}
    (hS : Represents baireGenerator code S) (test : (ℕ → ℕ) → Prop) :
    (∃ x : S, test x.val) ↔
      ∃ point truth : ℕ → ℕ, TruthValueAt baireGenerator code point truth 1 ∧ test point := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨truth, hTruth⟩ := (hasCodeBit_one_iff hS x.val).mpr x.property
    exact ⟨x.val, truth, hTruth, hx⟩
  · rintro ⟨point, truth, hTruth, hTest⟩
    have hMem := (hasCodeBit_one_iff hS point).mp ⟨truth, hTruth⟩
    exact ⟨⟨point, hMem⟩, hTest⟩

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
