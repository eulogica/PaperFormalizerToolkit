module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalBorelFamilySyntax
public import Toolkit.Foundations.SetTheory.MembershipRank

/-!
# Set-valued ordinal recursion in a semantic ZF model

Jech's ordinal sequence recursion takes a function on the shorter
sequences in a fixed set to a sequence of the given ordinal length.
The operation here is specified by a membership-language formula with
a finite tuple of parameters. The proof applies the recursion theorem
of `Toolkit.Foundations.SetTheory.MembershipRecursion` to the membership
relation on the ordinal.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory ForcingSemantics
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)

def IsInternalSequenceRestriction (M : MembershipModel)
    (target index graph restriction : M.Carrier) : Prop :=
  IsInternalSequenceIn M index target restriction ∧
    ∀ x y, InternalFunctionValue M restriction x y ↔
      M.mem x index ∧ InternalFunctionValue M graph x y

section Proof

open Toolkit.Foundations.SetTheory.MembershipDefinability
open Toolkit.Foundations.SetTheory.MembershipRecursion
open Toolkit.Foundations.SetTheory.MembershipRank (exists_membershipRelation)
open Helpers.JechModelRelativeRecursion (isFunctionGraphOn_iff)

/-- **Recursion on an ordinal** (T. Jech, *Set Theory*, Third Millennium Edition, Springer, 2003,
Corollary 2.16, p. 22) inside a model of ZF: let G be [an operation](hyp:hTotal) which assigns to
each sequence in the set `target` whose length is an element of [the ordinal](hyp:hOrdinal)
`ordinal` an element of `target`, given by a formula with parameters. [There is a sequence F of
length `ordinal` in `target` such that F(i) = G(F restricted to i) for all i](goal). -/
theorem jech2003_corollary_2_16_ordinal_sequence_recursion {n : ℕ}
    (M : MembershipModel) (hZF : SatisfiesZF M) (ordinal target : M.Carrier)
    (hOrdinal : IsMembershipOrdinal M ordinal)
    (operation : MembershipLanguage.Formula (Fin (n + 2)))
    (params : Fin n → M.Carrier)
    (hTotal : ∀ index initialSequence, M.mem index ordinal →
      IsInternalSequenceIn M index target initialSequence →
      ∃! output, M.mem output target ∧
        operation.Realize (Fin.snoc (Fin.snoc params initialSequence) output)) :
    ∃ graph, IsInternalSequenceIn M ordinal target graph ∧
      ∀ index output, M.mem index ordinal → InternalFunctionValue M graph index output →
        ∃ initialSequence, IsInternalSequenceRestriction M target index graph initialSequence ∧
          operation.Realize (Fin.snoc (Fin.snoc params initialSequence) output) := by
  let g (S y : M.Carrier) : Prop :=
    M.mem y target ∧ operation.Realize (Fin.snoc (Fin.snoc params S) y)
  have hg : Definable₂ M g := by
    refine Definable.and (Definable.mem (isTerm_var _) (isTerm_const _)) ?_
    exact Definable.realize operation (isTerm_snoc (isTerm_snoc (fun _ ↦ isTerm_const _)
      (isTerm_var 0)) (isTerm_var 1))
  -- The operation has the value S if G is not defined at S.
  let G (_ S y : M.Carrier) : Prop := ((∃! z, g S z) ∧ g S y) ∨ (¬ (∃! z, g S z) ∧ y = S)
  have hG : Definable₃ M G := by unfold G; clear_value g; membership_definable
  have hG' (x S : M.Carrier) : ∃! y, G x S y := by
    by_cases h : ∃! z, g S z
    · obtain ⟨z, hz, hz'⟩ := h
      refine ⟨z, Or.inl ⟨⟨z, hz, hz'⟩, hz⟩, ?_⟩
      rintro y (⟨-, hy⟩ | ⟨h, -⟩)
      · exact hz' y hy
      · exact (h ⟨z, hz, hz'⟩).elim
    · refine ⟨S, Or.inr ⟨h, rfl⟩, ?_⟩
      rintro y (⟨h', -⟩ | ⟨-, hy⟩)
      · exact (h h').elim
      · exact hy
  obtain ⟨R, hR, hwf⟩ := exists_membershipRelation hZF ordinal
  obtain ⟨F, hF, -, -, hFu, hFG⟩ := exists_recursion hZF hwf hG hG'
  have hpred {x y : M.Carrier} (hx : M.mem x ordinal) :
      M.mem y ordinal ∧ Related M R y x ↔ M.mem y x := by
    rw [hR]
    exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨hOrdinal.1 x hx y h, hOrdinal.1 x hx y h, hx, h⟩⟩
  have hS {x S : M.Carrier} (hx : M.mem x ordinal)
      (h : IsPredecessorGraph M ordinal R (Related M F) x S) (y z : M.Carrier) :
      Related M S y z ↔ M.mem y x ∧ Related M F y z := by
    constructor
    · rintro ⟨e, he, hyz⟩
      obtain ⟨y', z', hy, hyx, hF, h'⟩ := (h e).mp he
      obtain ⟨rfl, rfl⟩ := pair_injective hZF hyz h'
      exact ⟨(hpred hx).mp ⟨hy, hyx⟩, hF⟩
    · rintro ⟨hy, hF⟩
      obtain ⟨e, he⟩ := exists_pair hZF y z
      obtain ⟨hyo, hyx⟩ := (hpred hx).mpr hy
      exact ⟨e, (h e).mpr ⟨y, z, hyo, hyx, hF, he⟩, he⟩
  -- If the values at the elements of x lie in the target, then the restriction to x is a sequence.
  have hseq {x S : M.Carrier} (hx : M.mem x ordinal)
      (h : IsPredecessorGraph M ordinal R (Related M F) x S)
      (ih : ∀ y, M.mem y x → ∀ z, Related M F y z → M.mem z target) :
      IsInternalSequenceIn M x target S := by
    refine ⟨(isFunctionGraphOn_iff hZF).mpr ⟨fun e he ↦ ?_, fun y hy ↦ ?_⟩, fun y z hyz ↦ ?_⟩
    · obtain ⟨y, z, hy, hyx, -, h'⟩ := (h e).mp he
      exact ⟨y, z, (hpred hx).mp ⟨hy, hyx⟩, h'⟩
    · obtain ⟨z, hz, hz'⟩ := hFu y (hOrdinal.1 x hx y hy)
      exact ⟨z, (hS hx h y z).mpr ⟨hy, hz⟩, fun z' h' ↦ hz' z' ((hS hx h y z').mp h').2⟩
    · obtain ⟨hy, hyz⟩ := (hS hx h y z).mp hyz
      exact ih y hy z hyz
  have hS' (x : M.Carrier) : ∃ S, IsPredecessorGraph M ordinal R (Related M F) x S :=
    exists_isPredecessorGraph hZF x (by membership_definable) fun y hy _ ↦ hFu y hy
  have hvalue {x y S : M.Carrier} (hx : M.mem x ordinal) (hxy : Related M F x y)
      (h : IsPredecessorGraph M ordinal R (Related M F) x S)
      (h' : IsInternalSequenceIn M x target S) : g S y := by
    obtain ⟨-, h1⟩ | ⟨h1, -⟩ := hFG x hx S h y hxy
    · exact h1
    · exact (h1 (hTotal x S hx h')).elim
  have key : ∀ x, M.mem x ordinal → ∀ y, Related M F x y → M.mem y target := by
    refine wellFounded_induction hZF hwf (p := fun x ↦ ∀ y, Related M F x y → M.mem y target)
      (by membership_definable) fun x hx ih y hxy ↦ ?_
    obtain ⟨S, h⟩ := hS' x
    refine (hvalue hx hxy h (hseq hx h fun z hz ↦ ?_)).1
    obtain ⟨hzo, hzx⟩ := (hpred hx).mpr hz
    exact ih z hzo hzx
  refine ⟨F, ⟨(isFunctionGraphOn_iff hZF).mpr ⟨hF, hFu⟩, fun x y hxy ↦ ?_⟩, fun x y hx hxy ↦ ?_⟩
  · obtain ⟨e, he, h⟩ := hxy
    obtain ⟨x', y', hx, h'⟩ := hF e he
    obtain ⟨rfl, rfl⟩ := pair_injective hZF h h'
    exact key x hx y ⟨e, he, h⟩
  · obtain ⟨S, h⟩ := hS' x
    have h' := hseq hx h fun z hz ↦ key z (hOrdinal.1 x hx z hz)
    exact ⟨S, ⟨h', hS hx h⟩, (hvalue hx hxy h h').2⟩

end Proof

end Papers.DixmierSpectra260926319v2.Certificate
