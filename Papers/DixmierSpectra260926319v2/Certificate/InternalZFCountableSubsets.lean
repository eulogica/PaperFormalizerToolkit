module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalBorelFamilySyntax
public import Toolkit.Foundations.SetTheory.ModelZFCollection

/-!
# The family of represented countable subsets in ZF

Countability here means that a represented subset admits an injection
graph into the supplied omega. Power Set and Separation collect these
subsets into one represented set. The empty set itself gives the
injection graph for an empty subset.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF separateMembershipFormula)

private noncomputable def countableSubsetInjectionAt {α : Type*} (a b graph : α) :
    MembershipLanguage.Formula α :=
  functionAt a graph ⊓
    ((allOne fun i x => allOne fun j y =>
      (valueAt (j (i graph)) (j x) y).imp (memAt y (j (i b)))) ⊓
    allOne fun i x => allOne fun j x' => allOne fun k y =>
      (valueAt (k (j (i graph))) (k (j x)) y).imp
        ((valueAt (k (j (i graph))) (k x') y).imp ((Term.var (k (j x))).equal (Term.var (k x')))))

private theorem countableSubsetInjectionAt_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (a b graph : α) :
    (countableSubsetInjectionAt a b graph).Realize valuation ↔
      IsInternalInjection M (valuation a) (valuation b) (valuation graph) := by
  simp only [countableSubsetInjectionAt, Formula.realize_inf, realize_functionAt M,
    realize_allOne M, realize_valueAt M, Formula.realize_imp, realize_memAt M,
    Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr, IsInternalInjection]

private noncomputable def countableSubsetAt {α : Type*} (omega subset : α) :
    MembershipLanguage.Formula α :=
  exOne fun i graph => countableSubsetInjectionAt (i subset) (i omega) graph

private theorem countableSubsetAt_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (omega subset : α) :
    (countableSubsetAt omega subset).Realize valuation ↔
      ∃ graph, IsInternalInjection M (valuation subset) (valuation omega) graph := by
  simp only [countableSubsetAt, realize_exOne M, countableSubsetInjectionAt_realizes M,
    Sum.elim_inl, Sum.elim_inr]

/-- The represented family of subsets admitting a represented injection into omega. -/
def IsInternalCountableSubsetFamily (M : MembershipModel)
    (omega carrier family : M.Carrier) : Prop :=
  ∀ subset : M.Carrier, M.mem subset family ↔
    InternalSubset M subset carrier ∧ ∃ graph, IsInternalInjection M subset omega graph

/-- The membership language defines this family by Separation from the power set. -/
@[no_expose] noncomputable def internalCountableSubsetFamilyFormula {α : Type*}
    (omega carrier family : α) : MembershipLanguage.Formula α :=
  exOne fun i powers =>
    internalPowerSetFormula (i carrier) powers ⊓
      allOne fun j subset => (memAt subset (j (i family))).iff
        (memAt subset (j powers) ⊓ countableSubsetAt (j (i omega)) subset)

/-- Exact semantics in any membership structure, including the power-set witness. -/
theorem internalCountableSubsetFamilyFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (omega carrier family : α) :
    (internalCountableSubsetFamilyFormula omega carrier family).Realize valuation ↔
      (∃ powers, M.IsPowerSet (valuation carrier) powers) ∧
        IsInternalCountableSubsetFamily M (valuation omega) (valuation carrier) (valuation family) := by
  simp only [internalCountableSubsetFamilyFormula, realize_exOne M, Formula.realize_inf,
    internalPowerSetFormula_realizes M, realize_allOne M, Formula.realize_iff, realize_memAt M,
    countableSubsetAt_realizes M, Sum.elim_inl, Sum.elim_inr, IsInternalCountableSubsetFamily]
  constructor
  · rintro ⟨powers, hPower, hFamily⟩
    exact ⟨⟨powers, hPower⟩, fun subset => (hFamily subset).trans
      (and_congr (hPower subset) Iff.rfl)⟩
  · rintro ⟨⟨powers, hPower⟩, hFamily⟩
    exact ⟨powers, hPower, fun subset => (hFamily subset).trans
      (and_congr (hPower subset).symm Iff.rfl)⟩

/-- In ZF, the formula realizes exactly the asserted family membership condition. -/
theorem internalCountableSubsetFamilyFormula_realizes_of_ZF {α : Type*} (M : MembershipModel)
    (hZF : SatisfiesZF M) (valuation : α → M.Carrier) (omega carrier family : α) :
    (internalCountableSubsetFamilyFormula omega carrier family).Realize valuation ↔
      IsInternalCountableSubsetFamily M (valuation omega) (valuation carrier) (valuation family) :=
  (internalCountableSubsetFamilyFormula_realizes M valuation omega carrier family).trans
    ⟨And.right, fun hFamily => ⟨hZF.power_set (valuation carrier), hFamily⟩⟩

/-- Power Set and Separation produce the represented family. -/
theorem zfModel_internalCountableSubsetFamily_exists (M : MembershipModel) (hZF : SatisfiesZF M)
    (omega carrier : M.Carrier) :
    ∃ family, IsInternalCountableSubsetFamily M omega carrier family := by
  obtain ⟨powers, hPower⟩ := hZF.power_set carrier
  let formula : MembershipLanguage.Formula (Fin 2) := countableSubsetAt 0 1
  let params : Fin 1 → M.Carrier := ![omega]
  obtain ⟨family, hFamily⟩ := separateMembershipFormula M hZF formula params powers
  refine ⟨family, fun subset => (hFamily subset).trans (and_congr (hPower subset) ?_)⟩
  exact countableSubsetAt_realizes M (Fin.snoc params subset) 0 1

/-- An empty subset belongs to the family, witnessed by the empty injection graph. -/
theorem internalEmptySet_mem_countableSubsetFamily (M : MembershipModel)
    {omega carrier family empty : M.Carrier}
    (hFamily : IsInternalCountableSubsetFamily M omega carrier family)
    (hEmpty : M.IsEmptySet empty) : M.mem empty family := by
  have hNoValue (x y : M.Carrier) : ¬ InternalFunctionValue M empty x y := by
    rintro ⟨entry, he, _⟩
    exact hEmpty entry he
  have hInjection : IsInternalInjection M empty omega empty := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro entry he
      exact (hEmpty entry he).elim
    · intro x hx
      exact (hEmpty x hx).elim
    · intro _ _ _ entry _ he _ _ _
      exact (hEmpty entry he).elim
    · intro x y hy
      exact (hNoValue x y hy).elim
    · intro x _ y hy _
      exact (hNoValue x y hy).elim
  exact (hFamily empty).mpr ⟨fun x hx => (hEmpty x hx).elim, ⟨empty, hInjection⟩⟩

end Papers.DixmierSpectra260926319v2.Certificate
