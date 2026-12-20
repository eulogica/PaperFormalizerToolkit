module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalBorelFamilySyntax
public import Toolkit.Foundations.SetTheory.InternalOmega

/-!
# Induction over a model's internally represented natural numbers

Separation forms the set of model naturals satisfying a first-order formula
with parameters. The least-inductive-set property then proves the formula
throughout the model's omega.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

/-- Definable induction uses the model's own least inductive set. -/
theorem zfcModel_internalOmega_induction {n : ℕ} (Z : ZFCModel)
    {omega : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (formula : MembershipLanguage.Formula (Fin (n + 1))) (params : Fin n → Z.1.Carrier)
    (hBase : ∀ e : Z.1.Carrier, Z.1.IsEmptySet e →
      formula.Realize (Fin.snoc params e))
    (hStep : ∀ x s : Z.1.Carrier, Z.1.mem x omega → Z.1.IsSuccessor x s →
      formula.Realize (Fin.snoc params x) → formula.Realize (Fin.snoc params s)) :
    ∀ x : Z.1.Carrier, Z.1.mem x omega → formula.Realize (Fin.snoc params x) :=
  Toolkit.Foundations.SetTheory.InternalOmega.induction_of_leastInductive
    Z.1.mem Z.1.IsEmptySet Z.1.IsSuccessor omega
    (P := fun x => formula.Realize (Fin.snoc params x)) hOmega.1 hOmega.2
    (zfcModel_separateMembershipFormula Z formula params omega) hBase hStep

end Papers.DixmierSpectra260926319v2.Certificate
