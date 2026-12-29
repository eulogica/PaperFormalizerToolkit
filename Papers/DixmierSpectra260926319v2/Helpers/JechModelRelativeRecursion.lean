module

public import Papers.DixmierSpectra260926319v2.Helpers.ForcingSemantics
public import Papers.DixmierSpectra260926319v2.Helpers.ModelTheoryZF
public import Toolkit.Foundations.SetTheory.JechRecursion
public import Toolkit.Foundations.SetTheory.MembershipRecursion
public import Toolkit.Foundations.SetTheory.ModelInternalRecursion

/-!
# Jech's recursion theorem inside a model

This file states Theorem 6.11 of T. Jech, *Set Theory* (Third Millennium Edition, Springer, 2003),
inside a model of set theory, for an operation given by a first-order formula with parameters. The
theorem follows from the recursion theorem in `Toolkit.Foundations.SetTheory.MembershipRecursion`.
The theorem for well-founded relations on types is in `Toolkit.Foundations.SetTheory.JechRecursion`.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
/-- Reindex a bounded membership formula into an arbitrary finite free-variable context. This allows
the Boolean order formula to be inserted at chosen coordinates of a composite step formula. -/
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

/-- Every finite-context formula has an encoding as an operation formula for the recursion theorem.
This syntax bridge does not prove that a particular composite formula defines Corazza's atomic
Boolean step or that its relation is total and functional. -/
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

section Proof

open Toolkit.Foundations.SetTheory.MembershipDefinability
open Toolkit.Foundations.SetTheory.MembershipRecursion
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF satisfiesZF_of_satisfiesZFC)

variable {M : MembershipModel}

/-- An operation formula with fixed parameters defines a relation between three sets. -/
theorem definable_operationFormulaRealizes {n : ℕ} (params : Fin n → M.Carrier)
    (operation : MembershipLanguage.BoundedFormula Empty (n + 3)) :
    Definable₃ M (OperationFormulaRealizes M params operation) :=
  Definable.realizesBounded operation (isTerm_snoc (isTerm_snoc (isTerm_snoc
    (fun _ ↦ isTerm_const _) (isTerm_var 0)) (isTerm_var 1)) (isTerm_var 2))

/-- A set of pairs with first coordinates in P is a function on P if and only if it has a unique
value at each point of P. -/
theorem isFunctionGraphOn_iff (hM : SatisfiesZF M) {P graph : M.Carrier} :
    IsFunctionGraphOn M P graph ↔
      (∀ e, M.mem e graph → ∃ x y, M.mem x P ∧ M.IsKuratowskiPair x y e) ∧
        ∀ x, M.mem x P → ∃! y, Related M graph x y := by
  refine and_congr_right fun h ↦ ⟨fun ⟨h1, h2⟩ x hx ↦ ?_, fun h' ↦ ⟨fun x hx ↦ ?_, ?_⟩⟩
  · obtain ⟨y, hy⟩ := h1 x hx
    refine ⟨y, hy, ?_⟩
    rintro y' ⟨e', he', hxy'⟩
    obtain ⟨e, he, hxy⟩ := hy
    exact h2 x y' y e' e he' he hxy' hxy
  · exact (h' x hx).exists
  · intro x y z e e' he he' hy hz
    obtain ⟨x', y', hx', hxy'⟩ := h e he
    obtain ⟨rfl, -⟩ := pair_injective hM hy hxy'
    exact (h' x hx').unique ⟨e, he, hy⟩ ⟨e', he', hz⟩

/-- The restriction of a graph to the set of predecessors of x is the set of all pairs (y, F(y)) for
the predecessors y of x. -/
theorem isPredecessorGraph_iff (hM : SatisfiesZF M) {P R F x D S : M.Carrier}
    (hD : ∀ y, M.mem y D ↔ M.mem y P ∧ InternalRelation M R y x) :
    IsPredecessorGraph M P R (Related M F) x S ↔ IsGraphRestriction M F D S := by
  refine forall_congr' fun e ↦ iff_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨y, z, hy, hyx, ⟨e', he', h'⟩, h⟩
    rw [pair_unique hM h h']
    exact ⟨he', y, z, h', (hD y).mpr ⟨hy, hyx⟩⟩
  · rintro ⟨he, y, z, h, hy⟩
    exact ⟨y, z, ((hD y).mp hy).1, ((hD y).mp hy).2, ⟨e, he, h⟩, h⟩

/-- **Recursion inside a model of set theory** (T. Jech, *Set Theory*, Third Millennium Edition,
Theorem 6.11): let R be [a relation on P](hyp:hRelation) in the model M such that [each nonempty
subset of P in M has an R-minimal element](hyp:hWellFounded), and let G be [an operation given by a
formula with parameters](hyp:hOperation). [There is exactly one function F on P in M such that F(x)
= G(x, F restricted to the predecessors of x) for all x](goal). The model may be ill-founded from
outside. -/
theorem jech_ch6_theorem6_11_model_relative {n : ℕ} (M : ZFCModel)
    (P R : M.1.Carrier) (params : Fin n → M.1.Carrier)
    (operation : MembershipLanguage.BoundedFormula Empty (n + 3))
    (_hRelation : IsRelationCodeOn M.1 P R)
    (hWellFounded : IsInternallyWellFounded M.1 P R)
    (hOperation : IsTotalFunctionalOperationFormula M.1 params operation) :
    ∃! graph, IsModelRelativeRecursionSolution M P R graph params operation := by
  have hM := satisfiesZF_of_satisfiesZFC M.2
  have hG := definable_operationFormulaRealizes params operation
  have hG' (x S : M.1.Carrier) :
      ∃! y, OperationFormulaRealizes M.1 params operation x S y := by
    obtain ⟨y, hy⟩ := hOperation.1 x S
    exact ⟨y, hy, fun z hz ↦ hOperation.2 x S z y hz hy⟩
  have hGu (x S y y' : M.1.Carrier) (h : OperationFormulaRealizes M.1 params operation x S y)
      (h' : OperationFormulaRealizes M.1 params operation x S y') : y = y' :=
    hOperation.2 x S y y' h h'
  obtain ⟨F, hF, hFs⟩ := exists_recursion hM hWellFounded hG hG'
  refine ⟨F, ⟨(isFunctionGraphOn_iff hM).mpr ⟨hF, hFs.2.2.1⟩, fun x hx ↦ ?_⟩, fun F' hF' ↦ ?_⟩
  · obtain ⟨D, hD⟩ := exists_separation hM (p := fun y ↦ Related M.1 R y x)
      (by membership_definable) P
    obtain ⟨S, hS⟩ := exists_isPredecessorGraph hM (P := P) (R := R) x (f := Related M.1 F)
      (by membership_definable) fun y hy _ ↦ hFs.2.2.1 y hy
    obtain ⟨y, hy, -⟩ := hFs.2.2.1 x hx
    have hy' := hFs.2.2.2 x hx S hS y hy
    obtain ⟨e, he, hxy⟩ := hy
    exact ⟨D, S, y, e, hD, (isPredecessorGraph_iff hM hD).mp hS, he, hxy, hy'⟩
  · obtain ⟨hF1, hF2⟩ := hF'
    obtain ⟨hF0, hF1⟩ := (isFunctionGraphOn_iff hM).mp hF1
    have hF's : IsPartialSolution M.1 P R (OperationFormulaRealizes M.1 params operation) P F' := by
      refine ⟨fun _ h ↦ h, fun _ _ y hy _ ↦ hy, hF1, fun x hx S hS y hy ↦ ?_⟩
      obtain ⟨D, S', y', e, hD, hS', he, hxy', h⟩ := hF2 x hx
      rwa [isPredecessorGraph_unique hM hS ((isPredecessorGraph_iff hM hD).mpr hS'),
        (hF1 x hx).unique hy ⟨e, he, hxy'⟩]
    refine graph_ext hM (fun e he ↦ ?_) (fun e he ↦ ?_) fun x y ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨x, y, -, h⟩ := hF0 e he
      exact ⟨x, y, h⟩
    · obtain ⟨x, y, -, h⟩ := hF e he
      exact ⟨x, y, h⟩
    · obtain ⟨e, he, hxy⟩ := h
      obtain ⟨x', y', hx, hxy'⟩ := hF0 e he
      obtain ⟨rfl, rfl⟩ := pair_injective hM hxy hxy'
      exact hF's.agree hM hWellFounded hGu hFs hx hx ⟨e, he, hxy⟩
    · obtain ⟨e, he, hxy⟩ := h
      obtain ⟨x', y', hx, hxy'⟩ := hF e he
      obtain ⟨rfl, rfl⟩ := pair_injective hM hxy hxy'
      exact hFs.agree hM hWellFounded hGu hF's hx hx ⟨e, he, hxy⟩

end Proof

end Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion

end
