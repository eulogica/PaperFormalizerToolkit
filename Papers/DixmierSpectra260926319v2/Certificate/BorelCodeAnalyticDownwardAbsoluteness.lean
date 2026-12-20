module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeArithmeticCoordinateTable
public import Papers.DixmierSpectra260926319v2.Certificate.PublishedSetTheoryResults

/-!
# Downward absoluteness for an existential real with an arithmetic matrix

The negation is a universally quantified arithmetic matrix. The proof applies
the existing named Kanamori axiom to that negation.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Papers.DixmierSpectra260926319v2.ModelTheory

universe u v

/-- An ambient real satisfying the matrix gives a real contained in the
transitive model satisfying the same matrix with the same parameters. -/
theorem exists_containedBaire_of_exists_arithmetic
    {carrier : Set ZFSet.{u}} (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier)
    (hZFC : (setMembershipModel carrier).SatisfiesZFC)
    {ρ : Type v} [Finite ρ] (matrix : Formula (ρ ⊕ Unit) 0)
    (parameters : ρ → ℕ → ℕ)
    (hParameters : ∀ r, unarySetGraph (parameters r) ∈ carrier)
    (hAmbient : ∃ b : ℕ → ℕ,
      Holds (Sum.elim parameters (fun _ : Unit => b)) matrix Fin.elim0) :
    ∃ b : ContainedBaire carrier,
      Holds (Sum.elim parameters (fun _ : Unit => b.val)) matrix Fin.elim0 := by
  classical
  by_contra hNone
  have hInternalNeg (b : ContainedBaire carrier) :
      Holds (Sum.elim parameters (fun _ : Unit => b.val)) matrix.not Fin.elim0 := by
    apply (holds_not _ _ _).mpr
    intro h
    exact hNone ⟨b, h⟩
  obtain ⟨b, hb⟩ := hAmbient
  have hAmbientNeg := kanamori_theorem_13_15_upward_pi11 hTrans hOmega hZFC
    matrix.not parameters hParameters hInternalNeg b
  exact ((holds_not _ _ _).mp hAmbientNeg) hb

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

end
