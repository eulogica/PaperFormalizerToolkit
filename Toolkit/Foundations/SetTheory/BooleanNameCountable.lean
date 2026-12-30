module

public import Mathlib.ModelTheory.Encoding
public import Mathlib.Order.PrimeSeparator
public import Toolkit.Foundations.SetTheory.BooleanNameZFC

/-!
# Countable models with standard natural numbers

Let B be a complete Boolean algebra. This file constructs a countable set N of names and an
ultrafilter U on B such that the names in N modulo U form a model of ZFC with standard natural
numbers. The set N contains the witnesses of its formulas, and it is closed under given operations.
The ultrafilter contains a given element of B, and it respects given countably many suprema
(H. Rasiowa and R. Sikorski). This is a form of the method of generic extensions of countable models
in which the operations and the suprema can be chosen freely: they don't have to be definable in a
ground model. -/

@[expose] public section

open Set Cardinal
open Papers.DixmierSpectra260926319v2.ModelTheory

namespace Toolkit.Foundations.SetTheory

universe u

open BooleanValuedTruth (BooleanUltrafilter)
open BooleanUltrafilterLemmas

/-! ### Generic ultrafilters -/

section Generic

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- [A filter that doesn't contain ⊥](hyp:hF) [extends to an ultrafilter](goal). -/
theorem exists_booleanUltrafilter {F : Set B} (hne : F.Nonempty)
    (hdir : ∀ a ∈ F, ∀ b ∈ F, ∃ c ∈ F, c ≤ a ∧ c ≤ b) (hup : ∀ a b, a ≤ b → a ∈ F → b ∈ F)
    (hF : ⊥ ∉ F) : ∃ U : BooleanUltrafilter B, F ⊆ U.carrier := by
  have hP : Order.IsPFilter F := .of_def hne (fun a ha b hb ↦ hdir a ha b hb) fun {a b} h ha ↦
    hup a b h ha
  obtain ⟨J, hJ, -, hd⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal
    (F := hP.toPFilter) (I := Order.Ideal.principal ⊥) (Set.disjoint_left.2 fun a ha ha' ↦
      hF (bot_unique (Order.Ideal.mem_principal.1 ha') ▸ ha))
  have hFJ (a : B) (ha : a ∈ F) : a ∉ J := fun h ↦ Set.disjoint_left.1 hd ha h
  have hcompl (a : B) (h : a ∈ J) : aᶜ ∉ J := fun h' ↦ by
    have h1 : a ⊔ aᶜ ∈ J := Order.Ideal.sup_mem h h'
    rw [sup_compl_eq_top] at h1
    obtain ⟨b, hb⟩ := hne
    exact hFJ b hb (J.lower le_top h1)
  refine ⟨{
    carrier := {a | a ∉ J}
    top_mem := fun h ↦ hcompl ⊤ h (by rw [compl_top]; exact J.bot_mem)
    bot_not_mem := fun h ↦ h J.bot_mem
    upward := fun h ha hb ↦ ha (J.lower h hb)
    inf_mem := fun ha hb h ↦ (hJ.mem_or_mem h).elim ha hb
    sup_mem_iff := fun a b ↦ ?_
    compl_mem_iff := fun a ↦ ⟨fun h h' ↦ h' (hJ.mem_or_compl_mem.resolve_right h), fun h ↦
      hcompl a (not_not.1 h)⟩ }, hFJ⟩
  change a ⊔ b ∉ J ↔ a ∉ J ∨ b ∉ J
  rw [Order.Ideal.sup_mem_iff, not_and_or]

/-- **Generic ultrafilters**: [a nonzero element of B](hyp:hb) [belongs to an ultrafilter that
respects countably many given suprema](goal). -/
theorem exists_generic_ultrafilter (S : ℕ → Set B) {b : B} (hb : b ≠ ⊥) :
    ∃ U : BooleanUltrafilter B, b ∈ U.carrier ∧
      ∀ n, sSup (S n) ∈ U.carrier → ∃ s ∈ S n, s ∈ U.carrier := by
  have hstep (n : ℕ) (c : {c : B // c ≠ ⊥}) : ∃ d : {c : B // c ≠ ⊥}, d ≤ c ∧
      ((∃ s ∈ S n, d.1 ≤ s) ∨ d.1 ≤ (sSup (S n))ᶜ) := by
    by_cases h : ∃ s ∈ S n, c.1 ⊓ s ≠ ⊥
    · obtain ⟨s, hs, hcs⟩ := h
      exact ⟨⟨c.1 ⊓ s, hcs⟩, inf_le_left, .inl ⟨s, hs, inf_le_right⟩⟩
    · push Not at h
      refine ⟨c, le_rfl, .inr ?_⟩
      rw [le_compl_iff_disjoint_right, disjoint_sSup_iff]
      exact fun s hs ↦ disjoint_iff.2 (h s hs)
  choose f hf hf' using hstep
  let c (n : ℕ) : {c : B // c ≠ ⊥} := Nat.rec ⟨b, hb⟩ (fun n c ↦ f n c) n
  have hc : Antitone c := antitone_nat_of_succ_le fun n ↦ hf n (c n)
  obtain ⟨U, hU⟩ := exists_booleanUltrafilter (F := {a | ∃ n, (c n).1 ≤ a}) ⟨b, 0, le_rfl⟩
    (fun a ⟨n, hn⟩ a' ⟨m, hm⟩ ↦ ⟨(c (max n m)).1, ⟨_, le_rfl⟩,
      le_trans (Subtype.coe_le_coe.2 (hc (le_max_left n m))) hn,
      le_trans (Subtype.coe_le_coe.2 (hc (le_max_right n m))) hm⟩)
    (fun a a' h ⟨n, hn⟩ ↦ ⟨n, hn.trans h⟩) (fun ⟨n, hn⟩ ↦ (c n).2 (bot_unique hn))
  refine ⟨U, hU ⟨0, le_rfl⟩, fun n hn ↦ ?_⟩
  obtain ⟨s, hs, h⟩ | h := hf' n (c n)
  · exact ⟨s, hs, hU ⟨n + 1, h⟩⟩
  · exact absurd hn ((U.compl_mem_iff _).1 (hU ⟨n + 1, h⟩))

end Generic

/-! ### Countable sets of names -/

/-- [There are only countably many formulas of set theory](goal). -/
theorem countable_boundedFormula :
    Countable (Σ n, MembershipLanguage.BoundedFormula Empty n) := by
  have hL : MembershipLanguage.card ≤ ℵ₀ := by
    have : Countable MembershipLanguage.Symbols := by
      have h1 (n : ℕ) : Countable (MembershipLanguage.Functions n) :=
        inferInstanceAs (Countable Empty)
      have h2 (n : ℕ) : Countable (MembershipLanguage.Relations n) := by
        match n with
        | 0 | 1 | n + 3 => exact inferInstanceAs (Countable Empty)
        | 2 => exact inferInstanceAs (Countable Unit)
      exact inferInstanceAs (Countable ((Σ n, MembershipLanguage.Functions n) ⊕
        Σ n, MembershipLanguage.Relations n))
    exact Cardinal.mk_le_aleph0
  refine Cardinal.mk_le_aleph0_iff.1 (FirstOrder.Language.BoundedFormula.card_le.trans ?_)
  simpa using hL

/-- For [a countable set A](hyp:hA) and countably many operations on finite sequences: [there is a
countable set that contains A and is closed under the operations](goal). -/
theorem exists_countable_closed {X : Type*} {ι : Type*} [Countable ι] (op : ι → List X → X)
    {A : Set X} (hA : A.Countable) :
    ∃ N : Set X, A ⊆ N ∧ N.Countable ∧ ∀ i l, (∀ x ∈ l, x ∈ N) → op i l ∈ N := by
  have hlist {C : Set X} (hC : C.Countable) : {l : List X | ∀ x ∈ l, x ∈ C}.Countable := by
    have : Countable C := hC.to_subtype
    refine (countable_range fun l : List C ↦ l.map Subtype.val).mono fun l hl ↦ ?_
    exact ⟨l.pmap Subtype.mk hl, by simp [List.map_pmap]⟩
  let next (C : Set X) : Set X := C ∪ ⋃ i, op i '' {l | ∀ x ∈ l, x ∈ C}
  let C (n : ℕ) : Set X := Nat.rec A (fun _ C ↦ next C) n
  have hC (n : ℕ) : (C n).Countable := by
    induction n with
    | zero => exact hA
    | succ n ih => exact ih.union (countable_iUnion fun i ↦ (hlist ih).image _)
  have hmono : Monotone C := monotone_nat_of_le_succ fun n ↦ subset_union_left
  refine ⟨⋃ n, C n, subset_iUnion C 0, countable_iUnion hC, fun i l hl ↦ ?_⟩
  have h1 : ∃ n, ∀ x ∈ l, x ∈ C n := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons x l ih =>
      obtain ⟨n, hn⟩ := ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
      obtain ⟨m, hm⟩ := mem_iUnion.1 (hl x List.mem_cons_self)
      refine ⟨max n m, fun y hy ↦ ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hmono (le_max_right n m) hm
      · exact hmono (le_max_left n m) (hn y hy)
  obtain ⟨n, hn⟩ := h1
  exact mem_iUnion.2 ⟨n + 1, .inr (mem_iUnion.2 ⟨i, l, hn, rfl⟩)⟩

namespace BooleanName

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- **Generic countable models**: let [b be a nonzero element of B](hyp:hb), and let countably many
operations on names and countably many sets of elements of B with names as parameters be given.
[There are a countable set N of names, closed under the operations, and an ultrafilter that contains
b and respects the suprema of the given sets with parameters in N](goal). -/
theorem exists_countable_generic (op : ℕ → List (BooleanName B) → BooleanName B)
    (S : ℕ → List (BooleanName B) → Set B) {b : B} (hb : b ≠ ⊥) :
    ∃ (N : Set (BooleanName B)) (U : BooleanUltrafilter B), N.Countable ∧ Witnessed N ∧
      (∀ i l, (∀ x ∈ l, x ∈ N) → op i l ∈ N) ∧ b ∈ U.carrier ∧
      ∀ i l, (∀ x ∈ l, x ∈ N) → sSup (S i l) ∈ U.carrier → ∃ s ∈ S i l, s ∈ U.carrier := by
  have := countable_boundedFormula
  choose w hw using fun (φ : Σ n, MembershipLanguage.BoundedFormula Empty (n + 1))
    (v : Fin φ.1 → BooleanName B) ↦ (extensional_formulaV φ.2 v).exists_eq_iSup
  have hφ : Countable (Σ n, MembershipLanguage.BoundedFormula Empty (n + 1)) :=
    Function.Injective.countable (f := fun φ ↦
      (⟨φ.1 + 1, φ.2⟩ : Σ n, MembershipLanguage.BoundedFormula Empty n)) fun φ ψ h ↦ by
        obtain ⟨n, φ⟩ := φ
        obtain ⟨m, ψ⟩ := ψ
        obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
        obtain rfl : n = m := Nat.succ_injective h1
        exact congrArg (Sigma.mk n) (eq_of_heq h2)
  obtain ⟨N, -, hN, hop⟩ := exists_countable_closed
    (ι := ℕ ⊕ Σ n, MembershipLanguage.BoundedFormula Empty (n + 1))
    (fun i l ↦ Sum.elim (fun i ↦ op i l) (fun φ ↦ w φ fun j ↦ l.getD j emptyN) i)
    (countable_singleton (emptyN : BooleanName B))
  have hlist : {l : List (BooleanName B) | ∀ x ∈ l, x ∈ N}.Countable := by
    have : Countable N := hN.to_subtype
    refine (countable_range fun l : List N ↦ l.map Subtype.val).mono fun l hl ↦ ?_
    exact ⟨l.pmap Subtype.mk hl, by simp [List.map_pmap]⟩
  have : Countable {l : List (BooleanName B) | ∀ x ∈ l, x ∈ N} := hlist.to_subtype
  have : Nonempty {l : List (BooleanName B) | ∀ x ∈ l, x ∈ N} := ⟨⟨[], by simp⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × {l : List (BooleanName B) | ∀ x ∈ l, x ∈ N})
  obtain ⟨U, hbU, hU⟩ := exists_generic_ultrafilter (fun n ↦ S (e n).1 (e n).2.1) hb
  refine ⟨N, U, hN, fun {n} φ v hv ↦ ?_, fun i l hl ↦ hop (.inl i) l hl, hbU, fun i l hl ↦ ?_⟩
  · refine ⟨w ⟨n, φ⟩ v, ?_, hw ⟨n, φ⟩ v⟩
    have h1 := hop (.inr ⟨n, φ⟩) (List.ofFn v) (by simpa [List.mem_ofFn] using hv)
    simpa [List.getD_eq_getElem?_getD] using h1
  · obtain ⟨n, hn⟩ := he (i, ⟨l, hl⟩)
    have h1 := hU n
    rwa [hn] at h1

end BooleanName

end Toolkit.Foundations.SetTheory
