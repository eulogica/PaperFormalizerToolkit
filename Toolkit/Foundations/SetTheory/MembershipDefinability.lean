module

public import Mathlib.ModelTheory.Definability
public import Toolkit.Foundations.SetTheory.ModelZF

/-!
# Definable properties in models of set theory

Separation and Replacement in a model M of ZF are stated for formulas. To apply them to a property
of elements of M one has to write the property as a formula. This file does it once and for all.

A property of assignments is *definable* in M if it is given by a formula with parameters in M. The
definable properties are closed under the connectives, the quantifiers and the substitution of
variables and parameters. The tactic `membership_definable` applies these rules. A property of all
models is *uniformly definable* if one formula without parameters gives it in every model; the
tactic `uniformly_definable` is the analogue for this notion.

For definable properties the schemes take their usual form: {x ∈ a : p(x)} is a set, and the image
of a set under a definable function is a set. -/

@[expose] public section

namespace Toolkit.Foundations.SetTheory.MembershipDefinability

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)

universe u

/-! ### Definability with parameters in one model -/

/-- A property of assignments in M is definable if it is given by a formula with parameters in M.
The parameters enter the formula as additional variables. -/
def Definable (M : MembershipModel.{u}) {α : Type} (p : (α → M.Carrier) → Prop) : Prop :=
  ∃ φ : MembershipLanguage.Formula (α ⊕ M.Carrier), ∀ v, φ.Realize (Sum.elim v id) ↔ p v

/-- A term is a variable or a parameter. -/
def IsTerm (M : MembershipModel.{u}) {α : Type} (f : (α → M.Carrier) → M.Carrier) : Prop :=
  ∃ i : α ⊕ M.Carrier, ∀ v, Sum.elim v id i = f v

section Rules

variable {M : MembershipModel.{u}} {α β : Type}

lemma isTerm_var (i : α) : IsTerm M (fun v : α → M.Carrier ↦ v i) := ⟨Sum.inl i, fun _ ↦ rfl⟩

lemma isTerm_const (c : M.Carrier) : IsTerm M (fun _ : α → M.Carrier ↦ c) :=
  ⟨Sum.inr c, fun _ ↦ rfl⟩

namespace Definable

lemma congr {p q : (α → M.Carrier) → Prop} (hp : Definable M p) (h : ∀ v, p v ↔ q v) :
    Definable M q := by
  obtain ⟨φ, hφ⟩ := hp
  exact ⟨φ, fun v ↦ (hφ v).trans (h v)⟩

lemma mem {f g : (α → M.Carrier) → M.Carrier} (hf : IsTerm M f) (hg : IsTerm M g) :
    Definable M fun v ↦ M.mem (f v) (g v) := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  refine ⟨membershipSymbol.formula₂ (Term.var i) (Term.var j), fun v ↦ ?_⟩
  rw [Formula.realize_rel₂, MembershipModel.relMap_membership, Term.realize_var, Term.realize_var,
    hi, hj]

lemma eq {f g : (α → M.Carrier) → M.Carrier} (hf : IsTerm M f) (hg : IsTerm M g) :
    Definable M fun v ↦ f v = g v := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  refine ⟨Term.equal (Term.var i) (Term.var j), fun v ↦ ?_⟩
  rw [Formula.realize_equal, Term.realize_var, Term.realize_var, hi, hj]

lemma const (P : Prop) : Definable M fun _ : α → M.Carrier ↦ P := by
  by_cases h : P
  · exact ⟨⊤, fun v ↦ by simp [h]⟩
  · exact ⟨⊥, fun v ↦ by simp [h, Formula.Realize]⟩

lemma not {p : (α → M.Carrier) → Prop} (hp : Definable M p) : Definable M fun v ↦ ¬ p v := by
  obtain ⟨φ, hφ⟩ := hp
  exact ⟨φ.not, fun v ↦ by rw [Formula.realize_not, hφ]⟩

lemma and {p q : (α → M.Carrier) → Prop} (hp : Definable M p) (hq : Definable M q) :
    Definable M fun v ↦ p v ∧ q v := by
  obtain ⟨φ, hφ⟩ := hp
  obtain ⟨ψ, hψ⟩ := hq
  exact ⟨φ ⊓ ψ, fun v ↦ by rw [Formula.realize_inf, hφ, hψ]⟩

lemma or {p q : (α → M.Carrier) → Prop} (hp : Definable M p) (hq : Definable M q) :
    Definable M fun v ↦ p v ∨ q v := by
  obtain ⟨φ, hφ⟩ := hp
  obtain ⟨ψ, hψ⟩ := hq
  exact ⟨φ ⊔ ψ, fun v ↦ by rw [Formula.realize_sup, hφ, hψ]⟩

lemma imp {p q : (α → M.Carrier) → Prop} (hp : Definable M p) (hq : Definable M q) :
    Definable M fun v ↦ p v → q v := by
  obtain ⟨φ, hφ⟩ := hp
  obtain ⟨ψ, hψ⟩ := hq
  exact ⟨φ.imp ψ, fun v ↦ by rw [Formula.realize_imp, hφ, hψ]⟩

lemma iff {p q : (α → M.Carrier) → Prop} (hp : Definable M p) (hq : Definable M q) :
    Definable M fun v ↦ (p v ↔ q v) :=
  ((hp.imp hq).and (hq.imp hp)).congr fun _ ↦ iff_iff_implies_and_implies.symm

/-- A quantifier adds one variable. -/
lemma ex {p : (α → M.Carrier) → M.Carrier → Prop}
    (hp : Definable M fun v : Option α → M.Carrier ↦ p (fun a ↦ v (some a)) (v none)) :
    Definable M fun v ↦ ∃ x, p v x := by
  obtain ⟨φ, hφ⟩ := hp
  let g : Option α ⊕ M.Carrier → (α ⊕ M.Carrier) ⊕ Fin 1 :=
    Sum.elim (fun o ↦ o.elim (Sum.inr 0) fun a ↦ Sum.inl (Sum.inl a)) fun c ↦ Sum.inl (Sum.inr c)
  refine ⟨Formula.iExs (Fin 1) (φ.relabel g), fun v ↦ ?_⟩
  rw [Formula.realize_iExs]
  have h1 (i : Fin 1 → M.Carrier) : (φ.relabel g).Realize (Sum.elim (Sum.elim v id) i) ↔
      p v (i 0) := by
    refine Formula.realize_relabel.trans (Iff.trans ?_ (hφ fun o ↦ o.elim (i 0) v))
    refine iff_of_eq (congrArg φ.Realize (funext ?_))
    rintro ((_ | a) | c) <;> rfl
  simp only [h1]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i 0, hi⟩, fun ⟨x, hx⟩ ↦ ⟨fun _ ↦ x, hx⟩⟩

lemma all {p : (α → M.Carrier) → M.Carrier → Prop}
    (hp : Definable M fun v : Option α → M.Carrier ↦ p (fun a ↦ v (some a)) (v none)) :
    Definable M fun v ↦ ∀ x, p v x :=
  (Definable.ex (p := fun v x ↦ ¬ p v x) hp.not).not.congr fun _ ↦ not_exists_not

/-- The substitution of terms in a definable property. -/
lemma comp {p : (β → M.Carrier) → Prop} (hp : Definable M p) {f : β → (α → M.Carrier) → M.Carrier}
    (hf : ∀ i, IsTerm M (f i)) : Definable M fun v ↦ p fun i ↦ f i v := by
  obtain ⟨φ, hφ⟩ := hp
  choose g hg using hf
  refine ⟨φ.relabel (Sum.elim g Sum.inr), fun v ↦ ?_⟩
  refine Formula.realize_relabel.trans (Iff.trans ?_ (hφ fun i ↦ f i v))
  refine iff_of_eq (congrArg φ.Realize (funext ?_))
  rintro (i | c)
  · exact hg i v
  · rfl

/-- The satisfaction of a formula without parameters. -/
lemma realize (φ : MembershipLanguage.Formula β) {f : β → (α → M.Carrier) → M.Carrier}
    (hf : ∀ i, IsTerm M (f i)) : Definable M fun v ↦ φ.Realize fun i ↦ f i v :=
  Definable.comp (p := fun w ↦ φ.Realize w)
    ⟨φ.relabel Sum.inl, fun _ ↦ Formula.realize_relabel.trans Iff.rfl⟩ hf

/-- The satisfaction of a bounded formula without parameters. -/
lemma realizesBounded {n : ℕ} (φ : MembershipLanguage.BoundedFormula Empty n)
    {f : Fin n → (α → M.Carrier) → M.Carrier} (hf : ∀ i, IsTerm M (f i)) :
    Definable M fun v ↦ M.realizesBounded φ fun i ↦ f i v := by
  refine Definable.comp (p := fun w ↦ M.realizesBounded φ w)
    ⟨φ.toFormula.relabel (Sum.elim (fun e ↦ e.elim) Sum.inl), fun v ↦ ?_⟩ hf
  refine Formula.realize_relabel.trans (BoundedFormula.realize_toFormula φ _ |>.trans ?_)
  refine iff_of_eq (congrArg₂ φ.Realize (funext fun e ↦ e.elim) rfl)

lemma existsUnique {p : (α → M.Carrier) → M.Carrier → Prop}
    (hp : Definable M fun v : Option α → M.Carrier ↦ p (fun a ↦ v (some a)) (v none)) :
    Definable M fun v ↦ ∃! x, p v x := by
  refine Definable.ex (p := fun v x ↦ p v x ∧ ∀ y, p v y → y = x) (hp.and ?_)
  refine Definable.all (p := fun v y ↦ p (fun a ↦ v (some a)) y → y = v none) (Definable.imp ?_ ?_)
  · exact hp.comp (f := fun o v ↦ o.elim (v none) fun a ↦ v (some (some a)))
      fun o ↦ by cases o <;> exact isTerm_var _
  · exact Definable.eq (isTerm_var _) (isTerm_var _)

end Definable

/-- A definable property of one element. -/
abbrev Definable₁ (M : MembershipModel.{u}) (p : M.Carrier → Prop) : Prop :=
  Definable M fun v : Fin 1 → M.Carrier ↦ p (v 0)

/-- A definable relation between two elements. -/
abbrev Definable₂ (M : MembershipModel.{u}) (p : M.Carrier → M.Carrier → Prop) : Prop :=
  Definable M fun v : Fin 2 → M.Carrier ↦ p (v 0) (v 1)

/-- A definable relation between three elements. -/
abbrev Definable₃ (M : MembershipModel.{u}) (p : M.Carrier → M.Carrier → M.Carrier → Prop) : Prop :=
  Definable M fun v : Fin 3 → M.Carrier ↦ p (v 0) (v 1) (v 2)

lemma Definable₁.subst {p : M.Carrier → Prop} (hp : Definable₁ M p)
    {f : (α → M.Carrier) → M.Carrier} (hf : IsTerm M f) : Definable M fun v ↦ p (f v) :=
  Definable.comp hp (f := fun _ ↦ f) fun _ ↦ hf

lemma Definable₂.subst {p : M.Carrier → M.Carrier → Prop} (hp : Definable₂ M p)
    {f g : (α → M.Carrier) → M.Carrier} (hf : IsTerm M f) (hg : IsTerm M g) :
    Definable M fun v ↦ p (f v) (g v) :=
  Definable.comp hp (f := ![f, g]) (Fin.forall_fin_two.mpr ⟨hf, hg⟩)

lemma Definable₃.subst {p : M.Carrier → M.Carrier → M.Carrier → Prop} (hp : Definable₃ M p)
    {f g h : (α → M.Carrier) → M.Carrier} (hf : IsTerm M f) (hg : IsTerm M g) (hh : IsTerm M h) :
    Definable M fun v ↦ p (f v) (g v) (h v) :=
  Definable.comp hp (f := ![f, g, h])
    (Fin.forall_fin_succ.mpr ⟨hf, Fin.forall_fin_two.mpr ⟨hg, hh⟩⟩)

end Rules

/-- Rules for further definable relations are added to this tactic with `macro_rules`. -/
syntax "membership_definable_rule" : tactic

/-- Proves that a term is a variable or a parameter. -/
macro "membership_term" : tactic => `(tactic| first | exact isTerm_const _ | exact isTerm_var _)

macro_rules
  | `(tactic| membership_definable_rule) => `(tactic| assumption)

macro_rules
  | `(tactic| membership_definable_rule) => `(tactic| refine Definable₁.subst ‹Definable₁ _ _› ?_)

macro_rules
  | `(tactic| membership_definable_rule) =>
    `(tactic| refine Definable₂.subst ‹Definable₂ _ _› ?_ ?_)

macro_rules
  | `(tactic| membership_definable_rule) =>
    `(tactic| refine Definable₃.subst ‹Definable₃ _ _› ?_ ?_ ?_)

/-- Proves that a property is definable by applying the closure rules. -/
macro "membership_definable" : tactic => `(tactic| repeat' first
  | membership_term
  | exact Definable.const _
  | refine Definable.mem ?_ ?_
  | refine Definable.eq ?_ ?_
  | refine Definable.not ?_
  | refine Definable.and ?_ ?_
  | refine Definable.or ?_ ?_
  | refine Definable.iff ?_ ?_
  | refine Definable.ex ?_
  | refine Definable.existsUnique ?_
  | membership_definable_rule
  | refine Definable.imp ?_ ?_
  | refine Definable.all ?_)

/-- If all values of a finite sequence are terms and a further element is a term, then all values of
the extended sequence are terms. -/
lemma isTerm_snoc {M : MembershipModel.{u}} {α : Type} {n : ℕ}
    {f : (α → M.Carrier) → Fin n → M.Carrier} {g : (α → M.Carrier) → M.Carrier}
    (hf : ∀ i, IsTerm M fun v ↦ f v i) (hg : IsTerm M g) (i : Fin (n + 1)) :
    IsTerm M fun v ↦ (Fin.snoc (f v) (g v) : Fin (n + 1) → M.Carrier) i := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simpa only [Fin.snoc_last] using hg
  · simpa only [Fin.snoc_castSucc] using hf i

/-! ### The schemes of Separation and Replacement -/

section Schemes

variable {M : MembershipModel.{u}}

/-- A formula in finitely many free variables as a bounded formula. -/
def toBounded {n : ℕ} (φ : MembershipLanguage.Formula (Fin n)) :
    MembershipLanguage.BoundedFormula Empty n :=
  BoundedFormula.relabel Sum.inr φ

lemma realizesBounded_toBounded {n : ℕ} (φ : MembershipLanguage.Formula (Fin n))
    (v : Fin n → M.Carrier) : M.realizesBounded (toBounded φ) v ↔ φ.Realize v := by
  have h1 := Formula.realize_relabel_sumInr φ (v := (Empty.elim : Empty → M.Carrier)) (x := v)
  refine Iff.trans (iff_of_eq ?_) h1
  exact congrArg (fun e : Empty → M.Carrier ↦ (toBounded φ).Realize e v) (Subsingleton.elim _ _)

/-- A formula with parameters in M uses only finitely many of them. So it is equivalent to a bounded
formula with a finite tuple of parameters. -/
lemma exists_boundedFormula {k : ℕ} (φ : MembershipLanguage.Formula (Fin k ⊕ M.Carrier))
    (a : M.Carrier) :
    ∃ (n : ℕ) (ψ : MembershipLanguage.BoundedFormula Empty (n + k)) (params : Fin n → M.Carrier),
      ∀ v : Fin k → M.Carrier,
        M.realizesBounded ψ (Fin.append params v) ↔ φ.Realize (Sum.elim v id) := by
  classical
  let e := Fintype.equivFin φ.freeVarFinset
  let f (t : φ.freeVarFinset) : Fin (Fintype.card φ.freeVarFinset + k) :=
    match t.1 with
    | .inl i => Fin.natAdd _ i
    | .inr _ => Fin.castAdd k (e t)
  let params (i : Fin (Fintype.card φ.freeVarFinset)) : M.Carrier :=
    Sum.elim (fun _ ↦ a) id (e.symm i).1
  let ψ : MembershipLanguage.Formula (Fin (Fintype.card φ.freeVarFinset + k)) :=
    φ.restrictFreeVar f
  refine ⟨_, toBounded ψ, params, fun v ↦ (realizesBounded_toBounded ψ _).trans ?_⟩
  refine BoundedFormula.realize_restrictFreeVar (Sum.elim v id) fun t ↦ ?_
  obtain ⟨t, ht⟩ := t
  cases t with
  | inl i => exact Fin.append_right params v i
  | inr c =>
    refine (Fin.append_left params v _).trans ?_
    change Sum.elim (fun _ ↦ a) id (e.symm (e _)).1 = c
    rw [Equiv.symm_apply_apply]
    rfl

/-- **Separation**: in a model of ZF, [the elements of a set with a definable property form a
set](goal). -/
theorem exists_separation (hM : SatisfiesZF M) {p : M.Carrier → Prop} (hp : Definable₁ M p)
    (a : M.Carrier) : ∃ b, ∀ x, M.mem x b ↔ M.mem x a ∧ p x := by
  obtain ⟨φ, hφ⟩ := hp
  obtain ⟨n, ψ, params, hψ⟩ := exists_boundedFormula φ a
  obtain ⟨b, hb⟩ := hM.separation ψ params a
  refine ⟨b, fun x ↦ (hb x).trans (and_congr_right fun _ ↦ ?_)⟩
  refine Iff.trans ?_ (hφ fun _ ↦ x)
  rw [← hψ, Fin.append_right_eq_snoc]

/-- **Replacement**: in a model of ZF, [the values of a definable function on a set form a
set](goal). -/
theorem exists_replacement (hM : SatisfiesZF M) {r : M.Carrier → M.Carrier → Prop}
    (hr : Definable₂ M r) (a : M.Carrier) (ha : ∀ x, M.mem x a → ∃! y, r x y) :
    ∃ b, ∀ y, M.mem y b ↔ ∃ x, M.mem x a ∧ r x y := by
  obtain ⟨φ, hφ⟩ := hr
  obtain ⟨n, ψ, params, hψ⟩ := exists_boundedFormula φ a
  have key (x y : M.Carrier) :
      M.realizesBounded ψ (Fin.snoc (Fin.snoc params x) y) ↔ r x y := by
    have h1 : (Fin.snoc (Fin.snoc params x) y : Fin (n + 2) → M.Carrier) =
        Fin.append params ![x, y] := by
      funext i
      refine Fin.lastCases ?_ (fun i ↦ Fin.lastCases ?_ (fun i ↦ ?_) i) i
      · rw [Fin.snoc_last]
        exact (Fin.append_right params ![x, y] 1).symm
      · rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact (Fin.append_right params ![x, y] 0).symm
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact (Fin.append_left params ![x, y] i).symm
    rw [h1, hψ, hφ]
    exact Iff.rfl
  obtain ⟨b, hb⟩ := hM.replacement ψ params a fun x hx ↦ by simpa only [key] using ha x hx
  exact ⟨b, fun y ↦ by simpa only [key] using hb y⟩

end Schemes

/-! ### Uniform definability -/

/-- A property of assignments in all models is uniformly definable if it is given in every model by
the same formula without parameters. -/
def UniformlyDefinable {α : Type}
    (p : ∀ M : MembershipModel.{u}, (α → M.Carrier) → Prop) : Prop :=
  ∃ φ : MembershipLanguage.Formula α, ∀ (M : MembershipModel.{u}) v, φ.Realize v ↔ p M v

/-- A term is a variable. -/
def IsVariable {α : Type} (f : ∀ M : MembershipModel.{u}, (α → M.Carrier) → M.Carrier) : Prop :=
  ∃ i : α, ∀ M v, v i = f M v

section UniformRules

variable {α β : Type}

lemma isVariable_var (i : α) :
    IsVariable (fun (M : MembershipModel.{u}) (v : α → M.Carrier) ↦ v i) := ⟨i, fun _ _ ↦ rfl⟩

namespace UniformlyDefinable

/-- A uniformly definable property is definable in each model. -/
lemma definable {p : ∀ M : MembershipModel.{u}, (α → M.Carrier) → Prop}
    (hp : UniformlyDefinable p) (M : MembershipModel.{u}) : Definable M (p M) := by
  obtain ⟨φ, hφ⟩ := hp
  refine ⟨φ.relabel Sum.inl, fun v ↦ ?_⟩
  rw [Formula.realize_relabel, Sum.elim_comp_inl, hφ]

lemma congr {p q : ∀ M : MembershipModel.{u}, (α → M.Carrier) → Prop}
    (hp : UniformlyDefinable p) (h : ∀ M v, p M v ↔ q M v) : UniformlyDefinable q := by
  obtain ⟨φ, hφ⟩ := hp
  exact ⟨φ, fun M v ↦ (hφ M v).trans (h M v)⟩

lemma mem {f g : ∀ M : MembershipModel.{u}, (α → M.Carrier) → M.Carrier} (hf : IsVariable f)
    (hg : IsVariable g) : UniformlyDefinable fun M v ↦ M.mem (f M v) (g M v) := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  refine ⟨membershipSymbol.formula₂ (Term.var i) (Term.var j), fun M v ↦ ?_⟩
  rw [Formula.realize_rel₂, MembershipModel.relMap_membership, Term.realize_var, Term.realize_var,
    hi M v, hj M v]

lemma eq {f g : ∀ M : MembershipModel.{u}, (α → M.Carrier) → M.Carrier} (hf : IsVariable f)
    (hg : IsVariable g) : UniformlyDefinable fun M v ↦ f M v = g M v := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  refine ⟨Term.equal (Term.var i) (Term.var j), fun M v ↦ ?_⟩
  rw [Formula.realize_equal, Term.realize_var, Term.realize_var, hi M v, hj M v]

lemma not {p : ∀ M : MembershipModel.{u}, (α → M.Carrier) → Prop} (hp : UniformlyDefinable p) :
    UniformlyDefinable fun M v ↦ ¬ p M v := by
  obtain ⟨φ, hφ⟩ := hp
  exact ⟨φ.not, fun M v ↦ by rw [Formula.realize_not, hφ]⟩

lemma and {p q : ∀ M : MembershipModel.{u}, (α → M.Carrier) → Prop} (hp : UniformlyDefinable p)
    (hq : UniformlyDefinable q) : UniformlyDefinable fun M v ↦ p M v ∧ q M v := by
  obtain ⟨φ, hφ⟩ := hp
  obtain ⟨ψ, hψ⟩ := hq
  exact ⟨φ ⊓ ψ, fun M v ↦ by rw [Formula.realize_inf, hφ, hψ]⟩

lemma or {p q : ∀ M : MembershipModel.{u}, (α → M.Carrier) → Prop} (hp : UniformlyDefinable p)
    (hq : UniformlyDefinable q) : UniformlyDefinable fun M v ↦ p M v ∨ q M v := by
  obtain ⟨φ, hφ⟩ := hp
  obtain ⟨ψ, hψ⟩ := hq
  exact ⟨φ ⊔ ψ, fun M v ↦ by rw [Formula.realize_sup, hφ, hψ]⟩

lemma imp {p q : ∀ M : MembershipModel.{u}, (α → M.Carrier) → Prop} (hp : UniformlyDefinable p)
    (hq : UniformlyDefinable q) : UniformlyDefinable fun M v ↦ p M v → q M v := by
  obtain ⟨φ, hφ⟩ := hp
  obtain ⟨ψ, hψ⟩ := hq
  exact ⟨φ.imp ψ, fun M v ↦ by rw [Formula.realize_imp, hφ, hψ]⟩

lemma iff {p q : ∀ M : MembershipModel.{u}, (α → M.Carrier) → Prop} (hp : UniformlyDefinable p)
    (hq : UniformlyDefinable q) : UniformlyDefinable fun M v ↦ (p M v ↔ q M v) :=
  ((hp.imp hq).and (hq.imp hp)).congr fun _ _ ↦ iff_iff_implies_and_implies.symm

/-- A quantifier adds one variable. -/
lemma ex {p : ∀ M : MembershipModel.{u}, (α → M.Carrier) → M.Carrier → Prop}
    (hp : UniformlyDefinable fun M (v : Option α → M.Carrier) ↦
      p M (fun a ↦ v (some a)) (v none)) :
    UniformlyDefinable fun M v ↦ ∃ x, p M v x := by
  obtain ⟨φ, hφ⟩ := hp
  let g : Option α → α ⊕ Fin 1 := fun o ↦ o.elim (Sum.inr 0) Sum.inl
  refine ⟨Formula.iExs (Fin 1) (φ.relabel g), fun M v ↦ ?_⟩
  rw [Formula.realize_iExs]
  have h1 (i : Fin 1 → M.Carrier) : (φ.relabel g).Realize (Sum.elim v i) ↔ p M v (i 0) := by
    refine Formula.realize_relabel.trans (Iff.trans ?_ (hφ M fun o ↦ o.elim (i 0) v))
    refine iff_of_eq (congrArg φ.Realize (funext ?_))
    rintro (_ | a) <;> rfl
  simp only [h1]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i 0, hi⟩, fun ⟨x, hx⟩ ↦ ⟨fun _ ↦ x, hx⟩⟩

lemma all {p : ∀ M : MembershipModel.{u}, (α → M.Carrier) → M.Carrier → Prop}
    (hp : UniformlyDefinable fun M (v : Option α → M.Carrier) ↦
      p M (fun a ↦ v (some a)) (v none)) :
    UniformlyDefinable fun M v ↦ ∀ x, p M v x :=
  (UniformlyDefinable.ex (p := fun M v x ↦ ¬ p M v x) hp.not).not.congr fun _ _ ↦ not_exists_not

/-- The substitution of variables. -/
lemma comp {p : ∀ M : MembershipModel.{u}, (β → M.Carrier) → Prop} (hp : UniformlyDefinable p)
    {f : β → ∀ M : MembershipModel.{u}, (α → M.Carrier) → M.Carrier} (hf : ∀ i, IsVariable (f i)) :
    UniformlyDefinable fun M v ↦ p M fun i ↦ f i M v := by
  obtain ⟨φ, hφ⟩ := hp
  choose g hg using hf
  refine ⟨φ.relabel g, fun M v ↦ ?_⟩
  refine Formula.realize_relabel.trans (Iff.trans ?_ (hφ M fun i ↦ f i M v))
  exact iff_of_eq (congrArg φ.Realize (funext fun i ↦ hg i M v))

lemma existsUnique {p : ∀ M : MembershipModel.{u}, (α → M.Carrier) → M.Carrier → Prop}
    (hp : UniformlyDefinable fun M (v : Option α → M.Carrier) ↦
      p M (fun a ↦ v (some a)) (v none)) :
    UniformlyDefinable fun M v ↦ ∃! x, p M v x := by
  refine UniformlyDefinable.ex (p := fun M v x ↦ p M v x ∧ ∀ y, p M v y → y = x) (hp.and ?_)
  refine UniformlyDefinable.all (p := fun M v y ↦ p M (fun a ↦ v (some a)) y → y = v none)
    (UniformlyDefinable.imp ?_ ?_)
  · exact hp.comp (f := fun o M v ↦ o.elim (v none) fun a ↦ v (some (some a)))
      fun o ↦ by cases o <;> exact isVariable_var _
  · exact UniformlyDefinable.eq (isVariable_var _) (isVariable_var _)

lemma subst₁ {p : ∀ M : MembershipModel.{u}, M.Carrier → Prop}
    (hp : UniformlyDefinable fun M (v : Fin 1 → M.Carrier) ↦ p M (v 0))
    {f : ∀ M : MembershipModel.{u}, (α → M.Carrier) → M.Carrier} (hf : IsVariable f) :
    UniformlyDefinable fun M v ↦ p M (f M v) :=
  hp.comp (f := fun _ ↦ f) fun _ ↦ hf

lemma subst₂ {p : ∀ M : MembershipModel.{u}, M.Carrier → M.Carrier → Prop}
    (hp : UniformlyDefinable fun M (v : Fin 2 → M.Carrier) ↦ p M (v 0) (v 1))
    {f g : ∀ M : MembershipModel.{u}, (α → M.Carrier) → M.Carrier} (hf : IsVariable f)
    (hg : IsVariable g) : UniformlyDefinable fun M v ↦ p M (f M v) (g M v) :=
  hp.comp (f := ![f, g]) (Fin.forall_fin_two.mpr ⟨hf, hg⟩)

lemma subst₃ {p : ∀ M : MembershipModel.{u}, M.Carrier → M.Carrier → M.Carrier → Prop}
    (hp : UniformlyDefinable fun M (v : Fin 3 → M.Carrier) ↦ p M (v 0) (v 1) (v 2))
    {f g h : ∀ M : MembershipModel.{u}, (α → M.Carrier) → M.Carrier} (hf : IsVariable f)
    (hg : IsVariable g) (hh : IsVariable h) :
    UniformlyDefinable fun M v ↦ p M (f M v) (g M v) (h M v) :=
  hp.comp (f := ![f, g, h])
    (Fin.forall_fin_succ.mpr ⟨hf, Fin.forall_fin_two.mpr ⟨hg, hh⟩⟩)

end UniformlyDefinable

end UniformRules

/-- Rules for further uniformly definable relations are added to this tactic with `macro_rules`. -/
syntax "uniformly_definable_rule" : tactic

macro_rules
  | `(tactic| uniformly_definable_rule) => `(tactic| assumption)

/-- Proves that a property of all models is uniformly definable by applying the closure rules. -/
macro "uniformly_definable" : tactic => `(tactic| repeat' first
  | exact isVariable_var _
  | refine UniformlyDefinable.mem ?_ ?_
  | refine UniformlyDefinable.eq ?_ ?_
  | refine UniformlyDefinable.not ?_
  | refine UniformlyDefinable.and ?_ ?_
  | refine UniformlyDefinable.or ?_ ?_
  | refine UniformlyDefinable.iff ?_ ?_
  | refine UniformlyDefinable.ex ?_
  | refine UniformlyDefinable.existsUnique ?_
  | uniformly_definable_rule
  | refine UniformlyDefinable.imp ?_ ?_
  | refine UniformlyDefinable.all ?_)

/-! ### Kuratowski pairs -/

lemma uniformlyDefinable_isUnorderedPair :
    UniformlyDefinable fun (M : MembershipModel.{u}) (v : Fin 3 → M.Carrier) ↦
      M.IsUnorderedPair (v 0) (v 1) (v 2) := by
  unfold MembershipModel.IsUnorderedPair
  uniformly_definable

macro_rules
  | `(tactic| uniformly_definable_rule) =>
    `(tactic| refine uniformlyDefinable_isUnorderedPair.subst₃ ?_ ?_ ?_)

macro_rules
  | `(tactic| membership_definable_rule) =>
    `(tactic| refine Definable₃.subst (uniformlyDefinable_isUnorderedPair.definable _) ?_ ?_ ?_)

lemma uniformlyDefinable_isKuratowskiPair :
    UniformlyDefinable fun (M : MembershipModel.{u}) (v : Fin 3 → M.Carrier) ↦
      M.IsKuratowskiPair (v 0) (v 1) (v 2) := by
  unfold MembershipModel.IsKuratowskiPair
  uniformly_definable

macro_rules
  | `(tactic| uniformly_definable_rule) =>
    `(tactic| refine uniformlyDefinable_isKuratowskiPair.subst₃ ?_ ?_ ?_)

macro_rules
  | `(tactic| membership_definable_rule) =>
    `(tactic| refine Definable₃.subst (uniformlyDefinable_isKuratowskiPair.definable _) ?_ ?_ ?_)

example (M : MembershipModel.{u}) (a : M.Carrier) (r : M.Carrier → M.Carrier → Prop)
    (hr : Definable₂ M r) :
    Definable₁ M fun x ↦ ∃ y, M.mem y a ∧ ∀ z, M.IsKuratowskiPair a z y → r z x := by
  membership_definable

end Toolkit.Foundations.SetTheory.MembershipDefinability
