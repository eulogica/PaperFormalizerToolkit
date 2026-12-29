module

public import Papers.DixmierSpectra260926319v2.Certificate.OmegaModelAbsoluteness

/-!
# Published set-theoretic results for the paper certificate

The arithmetical matrices use the actual natural numbers, primitive
recursive operations and the evaluations of finitely many real parameters.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Papers.DixmierSpectra260926319v2.ModelTheory

universe u v

/-- **Upward absoluteness of Π¹₁ statements**, the upward part of Shoenfield's absoluteness theorem
used in `cor:zf-endpoints`: Kanamori, *The Higher Infinite*, 2nd ed., Springer, Theorem 13.15,
p. 175, upward part of the proof, and p. 182. The upward argument does not use the hypothesis on
countable ordinals of the full theorem.

Let M be [a transitive set or class of sets](hyp:hTrans) which [contains ω](hyp:hOmega) and
[satisfies ZFC](hyp:hZFC), and let φ be a formula of arithmetic with [parameters in
M](hyp:hParameters). If [φ(b) holds for each real b in M](hyp:hInternal), then [φ(b) holds for each
real b](goal). The reals of M are the functions whose graphs belong to M. The proof uses only ZF in
M. -/
theorem kanamori_theorem_13_15_upward_pi11
    {carrier : Set ZFSet.{u}} (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier)
    (hZFC : (setMembershipModel carrier).SatisfiesZFC)
    {ρ : Type v} (matrix : Formula (ρ ⊕ Unit) 0) (parameters : ρ → ℕ → ℕ)
    (hParameters : ∀ r, unarySetGraph (parameters r) ∈ carrier)
    (hInternal : ∀ b : ContainedBaire carrier,
      Holds (Sum.elim parameters (fun _ : Unit => b.val)) matrix Fin.elim0) :
    ∀ b : ℕ → ℕ, Holds (Sum.elim parameters (fun _ : Unit => b)) matrix Fin.elim0 :=
  holds_of_forall_containedBaire hTrans hOmega
    (Toolkit.Foundations.SetTheory.ModelZF.satisfiesZF_of_satisfiesZFC hZFC) matrix parameters
    hParameters hInternal

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
