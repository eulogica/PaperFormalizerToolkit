module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFPackedRangeTests

/-! The membership-language realization of the fixed packed equal-range test. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion

private noncomputable def packedReadAt {α : Type*} (pairing code i bit : α) :
    MembershipLanguage.Formula α :=
  exOne fun a entry => exOne fun b index =>
    pairAt (b (a i)) (b (a bit)) (b entry) ⊓
      (valueAt (b (a pairing)) (b entry) index ⊓ memAt index (b (a code)))

private theorem realize_packedReadAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (pairing code i bit : α) :
    (packedReadAt pairing code i bit).Realize valuation ↔
      InternalPackedRead M (valuation pairing) (valuation code) (valuation i) (valuation bit) := by
  simp only [packedReadAt, InternalPackedRead, realize_exOne M, Formula.realize_inf,
    realize_pairAt M, realize_valueAt M, realize_memAt M, Sum.elim_inl, Sum.elim_inr]

private noncomputable def packedRangeInclusionAt {α : Type*}
    (omega pairing first second : α) : MembershipLanguage.Formula α :=
  allOne fun a i => (memAt i (a omega)).imp
    (exOne fun b j => memAt j (b (a omega)) ⊓
      (allOne fun c bit => (memAt bit (c (b (a omega)))).imp
        ((packedReadAt (c (b (a pairing))) (c (b (a first))) (c (b i)) bit).iff
          (packedReadAt (c (b (a pairing))) (c (b (a second))) (c j) bit))))

private theorem realize_packedRangeInclusionAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (omega pairing first second : α) :
    (packedRangeInclusionAt omega pairing first second).Realize valuation ↔
      InternalPackedRangeInclusion M (valuation omega) (valuation pairing)
        (valuation first) (valuation second) := by
  simp only [packedRangeInclusionAt, InternalPackedRangeInclusion, realize_allOne M,
    realize_exOne M, Formula.realize_imp, Formula.realize_inf, Formula.realize_iff,
    realize_memAt M, realize_packedReadAt M, Sum.elim_inl, Sum.elim_inr]

/-- The fixed depth test of mutual inclusion of the decoded ranges. -/
@[no_expose] noncomputable def internalPackedRangeFormula {α : Type*}
    (omega pairing first second : α) : MembershipLanguage.Formula α :=
  packedRangeInclusionAt omega pairing first second ⊓
    packedRangeInclusionAt omega pairing second first

theorem internalPackedRangeFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (omega pairing first second : α) :
    (internalPackedRangeFormula omega pairing first second).Realize valuation ↔
      InternalPackedRangeInclusion M (valuation omega) (valuation pairing)
        (valuation first) (valuation second) ∧
      InternalPackedRangeInclusion M (valuation omega) (valuation pairing)
        (valuation second) (valuation first) := by
  simp only [internalPackedRangeFormula, Formula.realize_inf, realize_packedRangeInclusionAt M]

end Papers.DixmierSpectra260926319v2.Certificate
