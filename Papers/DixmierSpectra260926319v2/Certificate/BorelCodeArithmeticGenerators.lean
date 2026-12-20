module

public import Papers.DixmierSpectra260926319v2.Certificate.BaireCoordinateGenerators
public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeArithmeticTruth

/-!
# Realization of arithmetic generator tests

For the fixed Baire generators, the leaf formula is a coordinate
equality. For a relation code it is the conjunction of the two
coordinate equalities in the product generator.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

universe u

variable {ρ : Type u} {n : ℕ}

theorem primrec_unpair_first : Primrec (fun k : ℕ => (Nat.unpair k).1) :=
  Primrec.fst.comp Primrec.unpair

theorem primrec_unpair_second : Primrec (fun k : ℕ => (Nat.unpair k).2) :=
  Primrec.snd.comp Primrec.unpair

/-- Test membership of a named point in the numbered Baire generator. -/
def coordinateMembershipFormula (point : ρ) (index : Term ρ n) : Formula ρ n :=
  .equal (read point (unary (fun k => (Nat.unpair k).1) primrec_unpair_first index))
    (unary (fun k => (Nat.unpair k).2) primrec_unpair_second index)

theorem holds_coordinateMembershipFormula (reals : ρ → ℕ → ℕ)
    (point : ρ) (index : Term ρ n) (xs : Fin n → ℕ) :
    Holds reals (coordinateMembershipFormula point index) xs ↔
      reals point ∈ baireGenerator (eval reals index xs) := by
  simp only [coordinateMembershipFormula, holds_equal, eval_read, eval_unary] <;> rfl

/-- Test membership of the named pair in the numbered product generator. -/
def pairMembershipFormula (left right : ρ) (index : Term ρ n) : Formula ρ n :=
  coordinateMembershipFormula left
      (unary (fun k => (Nat.unpair k).1) primrec_unpair_first index) ⊓
    coordinateMembershipFormula right
      (unary (fun k => (Nat.unpair k).2) primrec_unpair_second index)

theorem holds_pairMembershipFormula (reals : ρ → ℕ → ℕ)
    (left right : ρ) (index : Term ρ n) (xs : Fin n → ℕ) :
    Holds reals (pairMembershipFormula left right index) xs ↔
      (reals left, reals right) ∈ bairePairGenerator (eval reals index xs) := by
  simp only [pairMembershipFormula, holds_inf, holds_coordinateMembershipFormula, eval_unary] <;> rfl

/-- A closed number formula checks the given truth real at a named
point using the fixed Baire generators. -/
theorem holds_baireTruthAssignmentFormula (reals : ρ → ℕ → ℕ) (code truth point : ρ) :
    Holds reals (truthAssignmentFormula code truth
      (coordinateMembershipFormula point (level (Fin.last 1)))) Fin.elim0 ↔
      TruthAssignment (labelsOfReal (reals code)) (fun k => reals point ∈ baireGenerator k)
        [] (reals truth) := by
  apply holds_truthAssignmentFormula
  intro p k
  simp only [holds_coordinateMembershipFormula, eval_level, Fin.snoc_last]

/-- A closed number formula checks the given truth real at a named
pair using the fixed product generators. -/
theorem holds_bairePairTruthAssignmentFormula (reals : ρ → ℕ → ℕ)
    (code truth left right : ρ) :
    Holds reals (truthAssignmentFormula code truth
      (pairMembershipFormula left right (level (Fin.last 1)))) Fin.elim0 ↔
      TruthAssignment (labelsOfReal (reals code))
        (fun k => (reals left, reals right) ∈ bairePairGenerator k) [] (reals truth) := by
  apply holds_truthAssignmentFormula
  intro p k
  simp only [holds_pairMembershipFormula, eval_level, Fin.snoc_last]

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
