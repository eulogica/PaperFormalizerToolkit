module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeTransitiveReals
public import Papers.DixmierSpectra260926319v2.Helpers.ModelTheoryZF

/-!
# Published set-theoretic results for the paper certificate

The arithmetical matrices use the actual natural numbers, primitive
recursive operations and the evaluations of finitely many real parameters.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Papers.DixmierSpectra260926319v2.ModelTheory

universe u v

/-- The fixed-witness upward part of Shoenfield absoluteness used in
`cor:zf-endpoints`. Kanamori, *The Higher Infinite*, 2nd ed., Springer,
Theorem 13.15, p. 175, upward part of the proof, and p. 182. The upward
argument does not use the full theorem's countable-ordinal hypothesis.

The inner transitive model is assumed to satisfy ZFC, as in the
application to the intended constructible model. Its reals are read
by graph containment. The arithmetic matrix quantifies over numbers
and may read its finite parameter tuple and the one bound real.
-/
axiom kanamori_theorem_13_15_upward_pi11
    {carrier : Set ZFSet.{u}} (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier)
    (hZFC : (setMembershipModel carrier).SatisfiesZFC)
    {ρ : Type v} [Finite ρ] (matrix : Formula (ρ ⊕ Unit) 0)
    (parameters : ρ → ℕ → ℕ)
    (hParameters : ∀ r, unarySetGraph (parameters r) ∈ carrier)
    (hInternal : ∀ b : ContainedBaire carrier,
      Holds (Sum.elim parameters (fun _ : Unit => b.val)) matrix Fin.elim0) :
    ∀ b : ℕ → ℕ, Holds (Sum.elim parameters (fun _ : Unit => b)) matrix Fin.elim0

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
