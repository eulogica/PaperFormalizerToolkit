module

public import Papers.DixmierSpectra260926319v2.Helpers.ForcingSemantics
public import Papers.DixmierSpectra260926319v2.Helpers.ModelTheoryZF
public import Toolkit.Foundations.SetTheory.JechRecursion
public import Toolkit.Foundations.SetTheory.ModelInternalRecursion

/-!
# Model-relative interface for Jech's recursion theorem

This paper-layer source gate gives a first-order, model-relative interface to Jech, *Set Theory: The
Third Millennium Edition*, Chapter 6, Theorem 6.11. It is kept in `Papers` because the semantic
`MembershipModel` and formula interfaces used here currently depend on paper-specific helpers.
The generic external theorem remains separately available in `Toolkit.Foundations.SetTheory.JechRecursion`.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
/-- Reindex a bounded membership formula into an arbitrary finite free-variable context. This
allows the Boolean order formula to be inserted at chosen coordinates of a composite step formula. -/
def boundedFormulaAt {α : Type*} (φ : MembershipLanguage.BoundedFormula Empty 2)
    (indices : Fin 2 → α) : MembershipLanguage.Formula α :=
  φ.toFormula.relabel (Sum.elim (fun e => nomatch e) indices)

/-- Reindexing `A.orderFormula` preserves satisfaction at the selected coordinates. -/
theorem boundedFormulaAt_realizes {α : Type*} (M : MembershipModel)
    (φ : MembershipLanguage.BoundedFormula Empty 2) (indices : Fin 2 → α)
    (xs : α → M.Carrier) :
    (boundedFormulaAt φ indices).Realize xs ↔
      φ.Realize (fun e => nomatch e) (fun i => xs (indices i)) := by
  simp only [boundedFormulaAt, FirstOrder.Language.Formula.realize_relabel,
    FirstOrder.Language.BoundedFormula.realize_toFormula]
  have hEmpty :
      (xs ∘ Sum.elim (fun e : Empty => nomatch e) indices) ∘
        (Sum.inl : Empty → Empty ⊕ Fin 2) = fun e : Empty => nomatch e := by
    funext e
    cases e
  have hFinite :
      (xs ∘ Sum.elim (fun e : Empty => nomatch e) indices) ∘
        (Sum.inr : Fin 2 → Empty ⊕ Fin 2) =
          fun i => xs (indices i) := by
    funext i
    rfl
  rw [hEmpty, hFinite]

/-- Every finite-context formula has an operation-formula encoding accepted by the
model-relative Jech interface. This syntax bridge does not prove that a particular composite
formula defines Corazza's atomic Boolean step or that its relation is total and functional. -/
def asOperationFormula {n : ℕ}
    (φ : MembershipLanguage.Formula (Fin (n + 3))) :
    MembershipLanguage.BoundedFormula Empty (n + 3) :=
  NameRankFormula.asBounded φ


/-- Realization of a parameterized operation formula at a node, predecessor-restriction code,
and output code. The finite parameter assignment is followed by the three operational variables. -/
def OperationFormulaRealizes {n : ℕ} (M : MembershipModel)
    (params : Fin n → M.Carrier)
    (operation : MembershipLanguage.BoundedFormula Empty (n + 3))
    (node predecessors value : M.Carrier) : Prop :=
  M.realizesBounded operation
    (Fin.snoc (Fin.snoc (Fin.snoc params node) predecessors) value)
theorem OperationFormulaRealizes_asOperationFormula {n : ℕ} (M : MembershipModel)
    (params : Fin n → M.Carrier)
    (φ : MembershipLanguage.Formula (Fin (n + 3)))
    (node predecessors value : M.Carrier) :
    OperationFormulaRealizes M params (asOperationFormula φ) node predecessors value ↔
      φ.Realize (Fin.snoc (Fin.snoc (Fin.snoc params node) predecessors) value) := by
  change (NameRankFormula.asBounded φ).Realize (fun e => nomatch e)
    (Fin.snoc (Fin.snoc (Fin.snoc params node) predecessors) value) ↔ _
  exact NameRankFormula.realize_asBounded φ M
    (Fin.snoc (Fin.snoc (Fin.snoc params node) predecessors) value)


/-- A first-order formula represents a total functional operation on pairs of sets in M. Its
parameters can include the model-coded Boolean carrier, Boolean operation graphs, name-domain
codes, or any other data. Totality and functionality are interpreted in M. -/
def IsTotalFunctionalOperationFormula {n : ℕ} (M : MembershipModel)
    (params : Fin n → M.Carrier)
    (operation : MembershipLanguage.BoundedFormula Empty (n + 3)) : Prop :=
  (forall x S, exists y, OperationFormulaRealizes M params operation x S y) /\
  (forall x S y z, OperationFormulaRealizes M params operation x S y ->
    OperationFormulaRealizes M params operation x S z -> y = z)

/-- A carrier element coding a total single-valued function with exact domain P. -/
def IsFunctionGraphOn (M : MembershipModel) (P graph : M.Carrier) : Prop :=
  (forall entry, M.mem entry graph ->
    exists x y, M.mem x P /\ IsKuratowskiPair M x y entry) /\
  (forall x, M.mem x P ->
    exists y entry, M.mem entry graph /\ IsKuratowskiPair M x y entry) /\
  (forall x y z entry₁ entry₂, M.mem entry₁ graph -> M.mem entry₂ graph ->
    IsKuratowskiPair M x y entry₁ -> IsKuratowskiPair M x z entry₂ -> y = z)

/-- The recursion equation interpreted inside M. For each x in P, the value coded by F at x is
obtained by applying the formula-defined operation to x and to F restricted to the M-coded set of
E-predecessors of x. The operation formula uses the same explicit parameters as its totality and
functionality hypotheses. -/
def IsModelRelativeRecursionSolution {n : ℕ} (M : ZFCModel)
    (P R graph : M.1.Carrier) (params : Fin n → M.1.Carrier)
    (operation : MembershipLanguage.BoundedFormula Empty (n + 3)) : Prop :=
  IsFunctionGraphOn M.1 P graph /\
  forall x, M.1.mem x P ->
    exists predecessors restricted value entry,
      (forall y, M.1.mem y predecessors <->
        M.1.mem y P /\ InternalRelation M.1 R y x) /\
      IsGraphRestriction M.1 graph predecessors restricted /\
      M.1.mem entry graph /\
      IsKuratowskiPair M.1 x value entry /\
      OperationFormulaRealizes M.1 params operation x restricted value

/-- Source axiom: Jech, *Set Theory: The Third Millennium Edition*, Chapter 6, Theorem 6.11,
interpreted in a semantic model of ZFC.

The operation is supplied by a first-order formula with explicit parameters; M satisfies totality
and functionality for every pair of input sets. The relation is a set-coded relation on P and is
well-founded internally, meaning every nonempty M-coded subset of P has an E-minimal member. The
conclusion is a function graph that belongs to M and satisfies the recursion equation using the
exact M-coded predecessor restriction. Thus no external well-foundedness of M's carrier is
assumed.

This and `jech_ch6_theorem6_11` are two typed interfaces to the same published Jech §6.11 result,
not two distinct literature results. A paper application inside M should consume only this
model-relative interface; the external gate does not provide membership of the recursion graph in M.

This is the source schema, not a proved bridge. It does not supply Corazza's operation formula or
prove that it is total and functional. A future atomic Boolean instance must encode all Boolean
operations and internal completeness in the membership language; any default behavior on malformed
inputs must be explicit and the recursive equation applies to the exact predecessor restriction.

This interface is placed in the Papers layer because its semantic model and formula definitions
currently depend on paper-specific helpers. The generic external theorem remains in Toolkit.
-/
axiom jech_ch6_theorem6_11_model_relative {n : ℕ} (M : ZFCModel)
    (P R : M.1.Carrier) (params : Fin n → M.1.Carrier)
    (operation : MembershipLanguage.BoundedFormula Empty (n + 3))
    (hRelation : IsRelationCodeOn M.1 P R)
    (hWellFounded : IsInternallyWellFounded M.1 P R)
    (hOperation : IsTotalFunctionalOperationFormula M.1 params operation) :
    ∃! graph, IsModelRelativeRecursionSolution M P R graph params operation

end Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion

end