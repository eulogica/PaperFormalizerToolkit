module

public import Papers.DixmierSpectra260926319v2.Certificate.ZFCountableSubsetObstruction
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFSequenceRangeQuotient
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFRealCodeSparePoint

/-!
# The empty subset and the countable-subset obstruction

The represented real codes admit a shift into themselves omitting one
represented point. Given an injection of the nonempty countable subsets,
compose it with the shift and send the empty subset to that point.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)

private def IsInternalInjectionExtensionValue (M : MembershipModel)
    (subset composed spare x y : M.Carrier) : Prop :=
  (M.mem x subset ∧ InternalFunctionValue M composed x y) ∨
    (¬ M.mem x subset ∧ y = spare)

private noncomputable def injectionExtensionValueAt {α : Type*}
    (subset composed spare x y : α) : MembershipLanguage.Formula α :=
  (memAt x subset ⊓ valueAt composed x y) ⊔
    ((memAt x subset).not ⊓ (Term.var y).equal (Term.var spare))

private theorem realize_injectionExtensionValueAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (subset composed spare x y : α) :
    (injectionExtensionValueAt subset composed spare x y).Realize valuation ↔
      IsInternalInjectionExtensionValue M (valuation subset) (valuation composed)
        (valuation spare) (valuation x) (valuation y) := by
  simp only [injectionExtensionValueAt, IsInternalInjectionExtensionValue, Formula.realize_sup,
    Formula.realize_inf, Formula.realize_not, Formula.realize_equal, Term.realize_var,
    realize_memAt M, realize_valueAt M]

/-- An omitted target value allows the extension of a represented injection
over at most one additional input. -/
theorem zfModel_internalInjection_extendOne (M : MembershipModel) (hZF : SatisfiesZF M)
    {domain subset target code shift spare : M.Carrier}
    (hCode : IsInternalInjection M subset target code)
    (hShift : IsInternalInjection M target target shift) (hSpare : M.mem spare target)
    (hOmitted : ∀ x, ¬ InternalFunctionValue M shift x spare)
    (hExceptional : ∀ x y, M.mem x domain → M.mem y domain →
      ¬ M.mem x subset → ¬ M.mem y subset → x = y) :
    ∃ graph, IsInternalInjection M domain target graph := by
  obtain ⟨composed, hComposed, hComposition⟩ := zfModel_internalSequenceComposition M hZF
    (domain := subset) (middle := target) (codomain := target) (left := code) (right := shift)
    ⟨hCode.1, hCode.2.1⟩ ⟨hShift.1, hShift.2.1⟩
  let formula : MembershipLanguage.Formula (Fin 5) := injectionExtensionValueAt 0 1 2 3 4
  let params : Fin 3 → M.Carrier := ![subset, composed, spare]
  have hAt (x y : M.Carrier) : formula.Realize (Fin.snoc (Fin.snoc params x) y) ↔
      IsInternalInjectionExtensionValue M subset composed spare x y :=
    realize_injectionExtensionValueAt M (Fin.snoc (Fin.snoc params x) y) 0 1 2 3 4
  have hTotal (x : M.Carrier) (_ : M.mem x domain) :
      ∃! y, IsInternalInjectionExtensionValue M subset composed spare x y := by
    by_cases hx : M.mem x subset
    · obtain ⟨value, hValue⟩ : ∃ value, InternalFunctionValue M composed x value :=
        hComposed.1.2.1 x hx
      refine ⟨value, Or.inl ⟨hx, hValue⟩, ?_⟩
      rintro other (⟨_, hOther⟩ | ⟨hOutside, _⟩)
      · exact graphValue_unique M hComposed.1 hOther hValue
      · exact (hOutside hx).elim
    · refine ⟨spare, Or.inr ⟨hx, rfl⟩, ?_⟩
      rintro other (⟨hInside, _⟩ | ⟨_, hEq⟩)
      · exact (hx hInside).elim
      · exact hEq
  obtain ⟨graph, hGraph, hLookup⟩ := zfModel_graphOfRealizedFunction M hZF
    domain formula params (IsInternalInjectionExtensionValue M subset composed spare) hAt hTotal
  have hComposedOmitted (x : M.Carrier) : ¬ InternalFunctionValue M composed x spare := by
    intro hx
    obtain ⟨middle, _, hShiftValue⟩ := (hComposition x spare).mp hx
    exact hOmitted middle hShiftValue
  refine ⟨graph, hGraph, ?_, ?_⟩
  · intro x y hValue
    rcases ((hLookup x y).mp hValue).2 with ⟨_, hComposedValue⟩ | ⟨_, hEq⟩
    · exact hComposed.2 x y hComposedValue
    · exact hEq.symm ▸ hSpare
  · intro x y output hx hy
    obtain ⟨hxDomain, hxValue⟩ := (hLookup x output).mp hx
    obtain ⟨hyDomain, hyValue⟩ := (hLookup y output).mp hy
    rcases hxValue with ⟨_, hxComp⟩ | ⟨hxOutside, hxSpare⟩
    · rcases hyValue with ⟨_, hyComp⟩ | ⟨_, hySpare⟩
      · obtain ⟨u, hXu, hu⟩ := (hComposition x output).mp hxComp
        obtain ⟨v, hYv, hv⟩ := (hComposition y output).mp hyComp
        have huv : u = v := hShift.2.2 u v output hu hv
        subst v
        exact hCode.2.2 x y u hXu hYv
      · exact (hComposedOmitted x (hySpare ▸ hxComp)).elim
    · rcases hyValue with ⟨_, hyComp⟩ | ⟨hyOutside, _⟩
      · exact (hComposedOmitted y (hxSpare ▸ hyComp)).elim
      · exact hExceptional x y hxDomain hyDomain hxOutside hyOutside

/-- The nonempty represented countable subsets still cannot inject into the real codes. -/
theorem zfModel_nonemptyCountableSubsets_noInjection_of_countableCover
    (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega omegaOne reals sequence nonemptyFamily : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hOmegaOne : IsInternalOmegaOne M omega omegaOne)
    (hReals : M.IsPowerSet omega reals) (hCover : IsInternalCountableCover M omega reals sequence)
    (hNonemptyFamily : IsInternalNonemptyCountableSubsetFamily M omega reals nonemptyFamily) :
    ¬ ∃ code, IsInternalInjection M nonemptyFamily reals code := by
  rintro ⟨code, hCode⟩
  obtain ⟨allFamily, hAllFamily⟩ := zfModel_internalCountableSubsetFamily_exists M hZF omega reals
  obtain ⟨shift, spare, hShift, hSpare, hOmitted, _⟩ :=
    zfModel_internalRealCodeInjectionWithSparePoint M hZF hOmega hReals
  have hEmpty (x : M.Carrier) (hx : M.mem x allFamily) (hxOutside : ¬ M.mem x nonemptyFamily) :
      M.IsEmptySet x := by
    intro a ha
    obtain ⟨hSubset, hCount⟩ := (hAllFamily x).mp hx
    exact hxOutside ((hNonemptyFamily x).mpr ⟨hSubset, hCount, a, ha⟩)
  have hExceptional (x y : M.Carrier) (hx : M.mem x allFamily) (hy : M.mem y allFamily)
      (hxOutside : ¬ M.mem x nonemptyFamily) (hyOutside : ¬ M.mem y nonemptyFamily) : x = y := by
    have hxEmpty := hEmpty x hx hxOutside
    have hyEmpty := hEmpty y hy hyOutside
    exact hZF.extensionality x y fun a =>
      ⟨fun ha ↦ (hxEmpty a ha).elim, fun ha ↦ (hyEmpty a ha).elim⟩
  exact (zfModel_countableSubsets_noInjection_of_countableCover
    M hZF hOmega hOmegaOne hReals hCover hAllFamily)
    (zfModel_internalInjection_extendOne M hZF hCode hShift hSpare hOmitted hExceptional)

end Papers.DixmierSpectra260926319v2.Certificate
