module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeTransitiveOmega
public import Toolkit.Foundations.SetTheory.MembershipRank
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Tactic.FinCases

/-!
# Predicates on the natural numbers defined in an ω-model

Let M be a model of ZF whose natural numbers are the standard ones. A predicate on natural numbers
is definable in M if some property with parameters in M defines it on the numerals. These predicates
are closed under the logical operations, under quantification over natural numbers and under
primitive recursion. So the graph of each primitive recursive function is definable in M. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.OmegaModel

open Papers.DixmierSpectra260926319v2.ModelTheory
open BorelRealCode.Arithmetic (StandardOmega)
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)
open Toolkit.Foundations.SetTheory.MembershipDefinability
open Toolkit.Foundations.SetTheory.MembershipRecursion
open Toolkit.Foundations.SetTheory.MembershipRank (exists_insert)

universe u

variable {M : MembershipModel.{u}}

/-! ### Relations between four elements -/

/-- A definable relation between four elements. -/
abbrev Definable₄ (M : MembershipModel.{u})
    (p : M.Carrier → M.Carrier → M.Carrier → M.Carrier → Prop) : Prop :=
  Definable M fun v : Fin 4 → M.Carrier ↦ p (v 0) (v 1) (v 2) (v 3)

lemma Definable₄.subst {α : Type} {p : M.Carrier → M.Carrier → M.Carrier → M.Carrier → Prop}
    (hp : Definable₄ M p) {f g h k : (α → M.Carrier) → M.Carrier} (hf : IsTerm M f)
    (hg : IsTerm M g) (hh : IsTerm M h) (hk : IsTerm M k) :
    Definable M fun v ↦ p (f v) (g v) (h v) (k v) :=
  Definable.comp hp (f := ![f, g, h, k])
    (Fin.forall_fin_succ.mpr ⟨hf, Fin.forall_fin_succ.mpr ⟨hg, Fin.forall_fin_two.mpr ⟨hh, hk⟩⟩⟩)

macro_rules
  | `(tactic| membership_definable_rule) =>
    `(tactic| refine Definable₄.subst ‹Definable₄ _ _› ?_ ?_ ?_ ?_)

/-! ### Definable predicates on natural numbers -/

variable (N : StandardOmega M)

/-- A predicate on tuples of natural numbers which is given in M by a definable property. -/
def NumDefinable {α : Type} (p : (α → ℕ) → Prop) : Prop :=
  ∃ q : (α → M.Carrier) → Prop, Definable M q ∧ ∀ v : α → ℕ, q (fun a ↦ N.numeral (v a)) ↔ p v

/-- A variable or a constant. -/
def IsNumTerm {α : Type} (f : (α → ℕ) → ℕ) : Prop :=
  (∃ a, f = fun v ↦ v a) ∨ ∃ n, f = fun _ ↦ n

lemma isNumTerm_var {α : Type} (a : α) : IsNumTerm fun v : α → ℕ ↦ v a := Or.inl ⟨a, rfl⟩

lemma isNumTerm_const {α : Type} (n : ℕ) : IsNumTerm fun _ : α → ℕ ↦ n := Or.inr ⟨n, rfl⟩

lemma IsNumTerm.exists_isTerm {α : Type} {f : (α → ℕ) → ℕ} (hf : IsNumTerm f) :
    ∃ g : (α → M.Carrier) → M.Carrier, IsTerm M g ∧
      ∀ v : α → ℕ, g (fun a ↦ N.numeral (v a)) = N.numeral (f v) := by
  obtain ⟨a, rfl⟩ | ⟨n, rfl⟩ := hf
  · exact ⟨_, isTerm_var a, fun _ ↦ rfl⟩
  · exact ⟨_, isTerm_const (N.numeral n), fun _ ↦ rfl⟩

namespace NumDefinable

variable {N} {α β : Type}

lemma congr {p q : (α → ℕ) → Prop} (hp : NumDefinable N p) (h : ∀ v, p v ↔ q v) :
    NumDefinable N q := by
  obtain ⟨r, hr, hr'⟩ := hp
  exact ⟨r, hr, fun v ↦ (hr' v).trans (h v)⟩

lemma eq {f g : (α → ℕ) → ℕ} (hf : IsNumTerm f) (hg : IsNumTerm g) :
    NumDefinable N fun v ↦ f v = g v := by
  obtain ⟨f', hf', hf⟩ := hf.exists_isTerm N
  obtain ⟨g', hg', hg⟩ := hg.exists_isTerm N
  exact ⟨fun v ↦ f' v = g' v, Definable.eq hf' hg', fun v ↦ by
    beta_reduce
    rw [hf, hg, N.numeral_injective.eq_iff]⟩

lemma lt {f g : (α → ℕ) → ℕ} (hf : IsNumTerm f) (hg : IsNumTerm g) :
    NumDefinable N fun v ↦ f v < g v := by
  obtain ⟨f', hf', hf⟩ := hf.exists_isTerm N
  obtain ⟨g', hg', hg⟩ := hg.exists_isTerm N
  exact ⟨fun v ↦ M.mem (f' v) (g' v), Definable.mem hf' hg', fun v ↦ by
    beta_reduce
    rw [hf, hg, N.numeral_mem_iff]⟩

lemma const (P : Prop) : NumDefinable N fun _ : α → ℕ ↦ P :=
  ⟨fun _ ↦ P, Definable.const P, fun _ ↦ Iff.rfl⟩

lemma not {p : (α → ℕ) → Prop} (hp : NumDefinable N p) : NumDefinable N fun v ↦ ¬ p v := by
  obtain ⟨r, hr, hr'⟩ := hp
  exact ⟨fun v ↦ ¬ r v, hr.not, fun v ↦ not_congr (hr' v)⟩

lemma and {p q : (α → ℕ) → Prop} (hp : NumDefinable N p) (hq : NumDefinable N q) :
    NumDefinable N fun v ↦ p v ∧ q v := by
  obtain ⟨r, hr, hr'⟩ := hp
  obtain ⟨s, hs, hs'⟩ := hq
  exact ⟨fun v ↦ r v ∧ s v, hr.and hs, fun v ↦ and_congr (hr' v) (hs' v)⟩

lemma or {p q : (α → ℕ) → Prop} (hp : NumDefinable N p) (hq : NumDefinable N q) :
    NumDefinable N fun v ↦ p v ∨ q v := by
  obtain ⟨r, hr, hr'⟩ := hp
  obtain ⟨s, hs, hs'⟩ := hq
  exact ⟨fun v ↦ r v ∨ s v, hr.or hs, fun v ↦ or_congr (hr' v) (hs' v)⟩

lemma imp {p q : (α → ℕ) → Prop} (hp : NumDefinable N p) (hq : NumDefinable N q) :
    NumDefinable N fun v ↦ p v → q v := by
  obtain ⟨r, hr, hr'⟩ := hp
  obtain ⟨s, hs, hs'⟩ := hq
  exact ⟨fun v ↦ r v → s v, hr.imp hs, fun v ↦ imp_congr (hr' v) (hs' v)⟩

lemma iff {p q : (α → ℕ) → Prop} (hp : NumDefinable N p) (hq : NumDefinable N q) :
    NumDefinable N fun v ↦ (p v ↔ q v) := by
  obtain ⟨r, hr, hr'⟩ := hp
  obtain ⟨s, hs, hs'⟩ := hq
  exact ⟨fun v ↦ (r v ↔ s v), hr.iff hs, fun v ↦ iff_congr (hr' v) (hs' v)⟩

/-- Quantification over natural numbers. -/
lemma ex {p : (α → ℕ) → ℕ → Prop}
    (hp : NumDefinable N fun v : Option α → ℕ ↦ p (fun a ↦ v (some a)) (v none)) :
    NumDefinable N fun v ↦ ∃ n, p v n := by
  obtain ⟨r, hr, hr'⟩ := hp
  refine ⟨fun v ↦ ∃ x, M.mem x N.omega ∧ r fun o ↦ o.elim x v, ?_, fun v ↦ ?_⟩
  · refine Definable.ex (Definable.and (Definable.mem (isTerm_var _) (isTerm_const _)) ?_)
    refine hr.congr fun v ↦ iff_of_eq (congrArg r (funext fun o ↦ ?_))
    cases o <;> rfl
  · have h (n : ℕ) : r (fun o ↦ o.elim (N.numeral n) fun a ↦ N.numeral (v a)) ↔ p v n := by
      refine Iff.trans (iff_of_eq (congrArg r (funext fun o ↦ ?_))) (hr' fun o ↦ o.elim n v)
      cases o <;> rfl
    constructor
    · rintro ⟨x, hx, hrx⟩
      obtain ⟨n, rfl⟩ := N.covers_omega x hx
      exact ⟨n, (h n).mp hrx⟩
    · rintro ⟨n, hn⟩
      exact ⟨N.numeral n, N.numeral_mem n, (h n).mpr hn⟩

lemma all {p : (α → ℕ) → ℕ → Prop}
    (hp : NumDefinable N fun v : Option α → ℕ ↦ p (fun a ↦ v (some a)) (v none)) :
    NumDefinable N fun v ↦ ∀ n, p v n :=
  (NumDefinable.ex (p := fun v n ↦ ¬ p v n) hp.not).not.congr fun _ ↦ not_exists_not

/-- Substitution of variables and constants. -/
lemma comp {p : (β → ℕ) → Prop} (hp : NumDefinable N p) {f : β → (α → ℕ) → ℕ}
    (hf : ∀ b, IsNumTerm (f b)) : NumDefinable N fun v ↦ p fun b ↦ f b v := by
  obtain ⟨r, hr, hr'⟩ := hp
  choose g hg hg' using fun b ↦ (hf b).exists_isTerm N
  exact ⟨fun v ↦ r fun b ↦ g b v, hr.comp hg, fun v ↦ by simp only [hg', hr']⟩

end NumDefinable

/-- A definable relation between two natural numbers. -/
abbrev NumDefinable₂ (r : ℕ → ℕ → Prop) : Prop :=
  NumDefinable N fun v : Fin 2 → ℕ ↦ r (v 0) (v 1)

/-- A definable relation between three natural numbers. -/
abbrev NumDefinable₃ (r : ℕ → ℕ → ℕ → Prop) : Prop :=
  NumDefinable N fun v : Fin 3 → ℕ ↦ r (v 0) (v 1) (v 2)

/-- A definable relation between four natural numbers. -/
abbrev NumDefinable₄ (r : ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  NumDefinable N fun v : Fin 4 → ℕ ↦ r (v 0) (v 1) (v 2) (v 3)

variable {N} {α : Type}

lemma NumDefinable₂.subst {r : ℕ → ℕ → Prop} (hr : NumDefinable₂ N r) {f g : (α → ℕ) → ℕ}
    (hf : IsNumTerm f) (hg : IsNumTerm g) : NumDefinable N fun v ↦ r (f v) (g v) :=
  NumDefinable.comp hr (f := ![f, g]) (Fin.forall_fin_two.mpr ⟨hf, hg⟩)

lemma NumDefinable₃.subst {r : ℕ → ℕ → ℕ → Prop} (hr : NumDefinable₃ N r) {f g h : (α → ℕ) → ℕ}
    (hf : IsNumTerm f) (hg : IsNumTerm g) (hh : IsNumTerm h) :
    NumDefinable N fun v ↦ r (f v) (g v) (h v) :=
  NumDefinable.comp hr (f := ![f, g, h])
    (Fin.forall_fin_succ.mpr ⟨hf, Fin.forall_fin_two.mpr ⟨hg, hh⟩⟩)

lemma NumDefinable₄.subst {r : ℕ → ℕ → ℕ → ℕ → Prop} (hr : NumDefinable₄ N r)
    {f g h k : (α → ℕ) → ℕ} (hf : IsNumTerm f) (hg : IsNumTerm g) (hh : IsNumTerm h)
    (hk : IsNumTerm k) : NumDefinable N fun v ↦ r (f v) (g v) (h v) (k v) :=
  NumDefinable.comp hr (f := ![f, g, h, k])
    (Fin.forall_fin_succ.mpr ⟨hf, Fin.forall_fin_succ.mpr ⟨hg, Fin.forall_fin_two.mpr ⟨hh, hk⟩⟩⟩)

/-- Rules for further definable relations between natural numbers. -/
syntax "num_definable_rule" : tactic

/-- Proves that a term is a variable or a constant. -/
macro "num_term" : tactic => `(tactic| first | exact isNumTerm_const _ | exact isNumTerm_var _)

macro_rules
  | `(tactic| num_definable_rule) => `(tactic| assumption)

macro_rules
  | `(tactic| num_definable_rule) => `(tactic| refine NumDefinable₂.subst ‹NumDefinable₂ _ _› ?_ ?_)

macro_rules
  | `(tactic| num_definable_rule) =>
    `(tactic| refine NumDefinable₃.subst ‹NumDefinable₃ _ _› ?_ ?_ ?_)

macro_rules
  | `(tactic| num_definable_rule) =>
    `(tactic| refine NumDefinable₄.subst ‹NumDefinable₄ _ _› ?_ ?_ ?_ ?_)

/-- Proves that a predicate on natural numbers is definable by applying the closure rules. -/
macro "num_definable" : tactic => `(tactic| repeat' first
  | num_term
  | exact NumDefinable.const _
  | refine NumDefinable.eq ?_ ?_
  | refine NumDefinable.lt ?_ ?_
  | refine NumDefinable.not ?_
  | refine NumDefinable.and ?_ ?_
  | refine NumDefinable.or ?_ ?_
  | refine NumDefinable.iff ?_ ?_
  | refine NumDefinable.ex ?_
  | num_definable_rule
  | refine NumDefinable.imp ?_ ?_
  | refine NumDefinable.all ?_)

lemma NumDefinable₂.exists_definable {r : ℕ → ℕ → Prop} (hr : NumDefinable₂ N r) :
    ∃ q, Definable₂ M q ∧ ∀ m n, q (N.numeral m) (N.numeral n) ↔ r m n := by
  obtain ⟨q, hq, h⟩ := hr
  refine ⟨fun x y ↦ q ![x, y], hq.congr fun v ↦ iff_of_eq (congrArg q (funext fun i ↦ ?_)),
    fun m n ↦ Iff.trans (iff_of_eq (congrArg q (funext fun i ↦ ?_))) (h ![m, n])⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl

lemma NumDefinable₄.exists_definable {r : ℕ → ℕ → ℕ → ℕ → Prop} (hr : NumDefinable₄ N r) :
    ∃ q, Definable₄ M q ∧ ∀ m n k l,
      q (N.numeral m) (N.numeral n) (N.numeral k) (N.numeral l) ↔ r m n k l := by
  obtain ⟨q, hq, h⟩ := hr
  refine ⟨fun x y z w ↦ q ![x, y, z, w],
    hq.congr fun v ↦ iff_of_eq (congrArg q (funext fun i ↦ ?_)),
    fun m n k l ↦ Iff.trans (iff_of_eq (congrArg q (funext fun i ↦ ?_))) (h ![m, n, k, l])⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl

/-! ### Finite sequences -/

variable (N) in
/-- [Each finite sequence of natural numbers belongs to the model](goal). -/
theorem exists_finite_graph (hM : SatisfiesZF M) (f : ℕ → ℕ) (n : ℕ) :
    ∃ s, (∀ e, M.mem e s → ∃ x y, M.IsKuratowskiPair x y e) ∧
      ∀ x y, Related M s x y ↔ ∃ k < n, x = N.numeral k ∧ y = N.numeral (f k) := by
  induction n with
  | zero =>
    obtain ⟨s, hs⟩ := hM.empty_set
    exact ⟨s, fun e he ↦ (hs e he).elim, fun x y ↦
      ⟨fun ⟨e, he, _⟩ ↦ (hs e he).elim, fun ⟨k, hk, _⟩ ↦ (Nat.not_lt_zero k hk).elim⟩⟩
  | succ n ih =>
    obtain ⟨s, hs, hs'⟩ := ih
    obtain ⟨p, hp⟩ := exists_pair hM (N.numeral n) (N.numeral (f n))
    obtain ⟨t, ht⟩ := exists_insert hM s p
    refine ⟨t, fun e he ↦ ?_, fun x y ↦ ⟨?_, ?_⟩⟩
    · obtain he | rfl := (ht e).mp he
      · exact hs e he
      · exact ⟨_, _, hp⟩
    · rintro ⟨e, he, hxy⟩
      obtain he | rfl := (ht e).mp he
      · obtain ⟨k, hk, h⟩ := (hs' x y).mp ⟨e, he, hxy⟩
        exact ⟨k, Nat.lt_succ_of_lt hk, h⟩
      · obtain ⟨rfl, rfl⟩ := pair_injective hM hxy hp
        exact ⟨n, Nat.lt_succ_self n, rfl, rfl⟩
    · rintro ⟨k, hk, rfl, rfl⟩
      obtain hk | rfl := Nat.lt_succ_iff_lt_or_eq.mp hk
      · obtain ⟨e, he, hxy⟩ := (hs' _ _).mpr ⟨k, hk, rfl, rfl⟩
        exact ⟨e, (ht e).mpr (Or.inl he), hxy⟩
      · exact ⟨p, (ht p).mpr (Or.inr rfl), hp⟩

/-! ### Primitive recursion -/

/-- **Primitive recursion**: if the functions [g](hyp:hg) and [h](hyp:hh) have definable graphs,
then so has [the function defined by recursion from g and h](goal). -/
theorem NumDefinable₃.natRec (hM : SatisfiesZF M) {g : ℕ → ℕ} {h : ℕ → ℕ → ℕ → ℕ}
    (hg : NumDefinable₂ N fun z y ↦ y = g z)
    (hh : NumDefinable₄ N fun z n y y' ↦ y' = h z n y) :
    NumDefinable₃ N fun z n y ↦ y = Nat.rec (g z) (fun n ih ↦ h z n ih) n := by
  obtain ⟨p, hp, hp'⟩ := hg.exists_definable
  obtain ⟨q, hq, hq'⟩ := hh.exists_definable
  refine ⟨fun v ↦ ∃ s, (∀ x y, Related M s x y → M.mem y N.omega ∧ (x = N.numeral 0 → p (v 0) y) ∧
    ∀ k, M.mem k N.omega → M.mem k x → (∀ j, M.mem j N.omega → M.mem j x → M.mem j k ∨ j = k) →
      ∃ y', M.mem y' N.omega ∧ Related M s k y' ∧ q (v 0) k y' y) ∧ Related M s (v 1) (v 2),
    by membership_definable, fun v ↦ ⟨?_, fun hv ↦ ?_⟩⟩
  · rintro ⟨s, hs, hv⟩
    have key : ∀ n y, Related M s (N.numeral n) y →
        y = N.numeral (Nat.rec (g (v 0)) (fun n ih ↦ h (v 0) n ih) n) := by
      intro n
      induction n with
      | zero =>
        intro y hy
        obtain ⟨hyω, h0, -⟩ := hs _ y hy
        obtain ⟨m, rfl⟩ := N.covers_omega y hyω
        exact congrArg N.numeral ((hp' _ _).mp (h0 rfl))
      | succ n ih =>
        intro y hy
        obtain ⟨hyω, -, h1⟩ := hs _ y hy
        obtain ⟨m, rfl⟩ := N.covers_omega y hyω
        obtain ⟨y', -, hy', hyy'⟩ := h1 (N.numeral n) (N.numeral_mem n)
          ((N.numeral_mem_iff _ _).mpr (Nat.lt_succ_self n)) fun j hj hjn ↦ by
            obtain ⟨j, rfl⟩ := N.covers_omega j hj
            obtain h | rfl := Nat.lt_succ_iff_lt_or_eq.mp ((N.numeral_mem_iff _ _).mp hjn)
            · exact Or.inl ((N.numeral_mem_iff _ _).mpr h)
            · exact Or.inr rfl
        rw [ih y' hy'] at hyy'
        exact congrArg N.numeral ((hq' _ _ _ _).mp hyy')
    exact N.numeral_injective (key _ _ hv)
  · obtain ⟨s, -, hs⟩ := exists_finite_graph N hM
      (fun n ↦ Nat.rec (g (v 0)) (fun n ih ↦ h (v 0) n ih) n) (v 1 + 1)
    refine ⟨s, fun x y hxy ↦ ?_, (hs _ _).mpr ⟨v 1, Nat.lt_succ_self _, rfl,
      congrArg N.numeral hv⟩⟩
    obtain ⟨k, hk, rfl, rfl⟩ := (hs x y).mp hxy
    refine ⟨N.numeral_mem _, fun h0 ↦ ?_, fun j hj hjk hj' ↦ ?_⟩
    · obtain rfl := N.numeral_injective h0
      exact (hp' _ _).mpr rfl
    · obtain ⟨j, rfl⟩ := N.covers_omega j hj
      have hjk := (N.numeral_mem_iff _ _).mp hjk
      obtain rfl : k = j + 1 := by
        refine le_antisymm (Nat.le_of_not_lt fun h ↦ ?_) hjk
        obtain h' | h' := hj' (N.numeral (j + 1)) (N.numeral_mem _) ((N.numeral_mem_iff _ _).mpr h)
        · exact absurd ((N.numeral_mem_iff _ _).mp h') (by omega)
        · exact absurd (N.numeral_injective h') (by omega)
      exact ⟨_, N.numeral_mem _, (hs _ _).mpr ⟨j, by omega, rfl, rfl⟩, (hq' _ _ _ _).mpr rfl⟩

/-- Addition is definable. -/
theorem numDefinable_add (hM : SatisfiesZF M) : NumDefinable₃ N fun a b c ↦ c = a + b := by
  have h0 : NumDefinable₂ N fun a c ↦ c = a := by num_definable
  have h1 : NumDefinable₄ N fun _ _ y y' ↦ y' = y + 1 := by
    have h : NumDefinable N fun v : Fin 4 → ℕ ↦ v 2 < v 3 ∧ ∀ j, j < v 3 → j < v 2 ∨ j = v 2 := by
      num_definable
    refine h.congr fun v ↦ ⟨fun ⟨h, h'⟩ ↦ ?_, fun h ↦ ⟨by omega, fun j hj ↦ by omega⟩⟩
    by_contra hcon
    have := h' (v 2 + 1) (by omega)
    omega
  refine (NumDefinable₃.natRec hM h0 h1).congr fun v ↦ iff_of_eq (congrArg (v 2 = ·) ?_)
  induction v 1 with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

/-- Multiplication is definable. -/
theorem numDefinable_mul (hM : SatisfiesZF M) : NumDefinable₃ N fun a b c ↦ c = a * b := by
  have hadd := numDefinable_add (N := N) hM
  have h0 : NumDefinable₂ N fun _ c ↦ c = 0 := by num_definable
  have h1 : NumDefinable₄ N fun a _ y y' ↦ y' = y + a :=
    NumDefinable₃.subst hadd (isNumTerm_var 2) (isNumTerm_var 0) (isNumTerm_var 3)
  refine (NumDefinable₃.natRec hM h0 h1).congr fun v ↦ iff_of_eq (congrArg (v 2 = ·) ?_)
  induction v 1 with
  | zero => rfl
  | succ n ih => exact (congrArg (· + v 0) ih).trans (Nat.mul_succ _ _).symm

/-- The pairing function is definable. -/
theorem numDefinable_pair (hM : SatisfiesZF M) : NumDefinable₃ N fun a b c ↦ c = Nat.pair a b := by
  have hadd := numDefinable_add (N := N) hM
  have hmul := numDefinable_mul (N := N) hM
  have h : NumDefinable N fun v : Fin 3 → ℕ ↦
      (v 0 < v 1 ∧ ∃ d, d = v 1 * v 1 ∧ v 2 = d + v 0) ∨
        (¬ v 0 < v 1 ∧ ∃ d, d = v 0 * v 0 ∧ ∃ e, e = d + v 0 ∧ v 2 = e + v 1) := by
    refine .or (.and (by num_definable) (.ex (.and ?_ ?_)))
      (.and (by num_definable) (.ex (.and ?_ (.ex (.and ?_ ?_)))))
    · exact hmul.subst (isNumTerm_var _) (isNumTerm_var _) (isNumTerm_var _)
    · exact hadd.subst (isNumTerm_var _) (isNumTerm_var _) (isNumTerm_var _)
    · exact hmul.subst (isNumTerm_var _) (isNumTerm_var _) (isNumTerm_var _)
    · exact hadd.subst (isNumTerm_var _) (isNumTerm_var _) (isNumTerm_var _)
    · exact hadd.subst (isNumTerm_var _) (isNumTerm_var _) (isNumTerm_var _)
  refine h.congr fun v ↦ ?_
  unfold Nat.pair
  beta_reduce
  split_ifs with hv
  · simp [hv]
  · simp [hv]

/-- **The graph of a primitive recursive function is definable** in each ω-model of ZF. -/
theorem numDefinable_of_natPrimrec (hM : SatisfiesZF M) {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    NumDefinable₂ N fun x y ↦ y = f x := by
  have hpair := numDefinable_pair (N := N) hM
  induction hf with
  | zero => exact NumDefinable.eq (isNumTerm_var 1) (isNumTerm_const 0)
  | succ =>
    exact ((numDefinable_add hM).subst (isNumTerm_var 0) (isNumTerm_const 1)
      (isNumTerm_var 1)).congr fun _ ↦ Iff.rfl
  | left =>
    have h : NumDefinable N fun v : Fin 2 → ℕ ↦ ∃ b, v 0 = Nat.pair (v 1) b :=
      .ex (hpair.subst (isNumTerm_var _) (isNumTerm_var _) (isNumTerm_var _))
    refine h.congr fun v ↦ ⟨fun ⟨b, hb⟩ ↦ ?_, fun h ↦ ⟨(Nat.unpair (v 0)).2, ?_⟩⟩
    · beta_reduce
      rw [hb, Nat.unpair_pair]
    · rw [h, Nat.pair_unpair]
  | right =>
    have h : NumDefinable N fun v : Fin 2 → ℕ ↦ ∃ b, v 0 = Nat.pair b (v 1) :=
      .ex (hpair.subst (isNumTerm_var _) (isNumTerm_var _) (isNumTerm_var _))
    refine h.congr fun v ↦ ⟨fun ⟨b, hb⟩ ↦ ?_, fun h ↦ ⟨(Nat.unpair (v 0)).1, ?_⟩⟩
    · beta_reduce
      rw [hb, Nat.unpair_pair]
    · rw [h, Nat.pair_unpair]
  | pair _ _ hf hg =>
    rename_i f g _ _
    have h : NumDefinable N fun v : Fin 2 → ℕ ↦
        ∃ a, a = f (v 0) ∧ ∃ b, b = g (v 0) ∧ v 1 = Nat.pair a b :=
      .ex (.and (hf.subst (isNumTerm_var _) (isNumTerm_var _))
        (.ex (.and (hg.subst (isNumTerm_var _) (isNumTerm_var _))
          (hpair.subst (isNumTerm_var _) (isNumTerm_var _) (isNumTerm_var _)))))
    exact h.congr fun v ↦ by simp only [exists_eq_left]
  | comp _ _ hf hg =>
    rename_i f g _ _
    have h : NumDefinable N fun v : Fin 2 → ℕ ↦ ∃ a, a = g (v 0) ∧ v 1 = f a :=
      .ex (.and (hg.subst (isNumTerm_var _) (isNumTerm_var _))
        (hf.subst (isNumTerm_var _) (isNumTerm_var _)))
    exact h.congr fun v ↦ by simp only [exists_eq_left]
  | prec _ _ hf hg =>
    rename_i f g _ _
    have h1 : NumDefinable₄ N fun z n y y' ↦ y' = g (Nat.pair z (Nat.pair n y)) := by
      have h : NumDefinable N fun v : Fin 4 → ℕ ↦
          ∃ a, a = Nat.pair (v 1) (v 2) ∧ ∃ b, b = Nat.pair (v 0) a ∧ v 3 = g b :=
        .ex (.and (hpair.subst (isNumTerm_var _) (isNumTerm_var _) (isNumTerm_var _))
          (.ex (.and (hpair.subst (isNumTerm_var _) (isNumTerm_var _) (isNumTerm_var _))
            (hg.subst (isNumTerm_var _) (isNumTerm_var _)))))
      exact h.congr fun v ↦ by simp only [exists_eq_left]
    have h2 := NumDefinable₃.natRec hM hf h1
    have h : NumDefinable N fun v : Fin 2 → ℕ ↦ ∃ z n, v 0 = Nat.pair z n ∧
        v 1 = Nat.rec (f z) (fun n ih ↦ g (Nat.pair z (Nat.pair n ih))) n :=
      .ex (.ex (.and (hpair.subst (isNumTerm_var _) (isNumTerm_var _) (isNumTerm_var _))
        (h2.subst (isNumTerm_var _) (isNumTerm_var _) (isNumTerm_var _))))
    refine h.congr fun v ↦ ⟨?_, fun h ↦ ⟨(Nat.unpair (v 0)).1, (Nat.unpair (v 0)).2, ?_, h⟩⟩
    · rintro ⟨z, n, h, h'⟩
      rw [h', h, Nat.unpaired, Nat.unpair_pair]
    · rw [Nat.pair_unpair]

/-- The graph of a primitive recursive function of two variables is definable. -/
theorem numDefinable_of_primrec₂ (hM : SatisfiesZF M) {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    NumDefinable₃ N fun a b c ↦ c = f a b := by
  have hpair := numDefinable_pair (N := N) hM
  have hf := numDefinable_of_natPrimrec (N := N) hM (Primrec₂.unpaired'.mpr hf)
  have h : NumDefinable N fun v : Fin 3 → ℕ ↦
      ∃ d, d = Nat.pair (v 0) (v 1) ∧ v 2 = Nat.unpaired f d :=
    .ex (.and (hpair.subst (isNumTerm_var _) (isNumTerm_var _) (isNumTerm_var _))
      (hf.subst (isNumTerm_var _) (isNumTerm_var _)))
  exact h.congr fun v ↦ by simp only [exists_eq_left, Nat.unpaired, Nat.unpair_pair]

/-- The graph of a primitive recursive function is definable. -/
theorem numDefinable_of_primrec (hM : SatisfiesZF M) {f : ℕ → ℕ} (hf : Primrec f) :
    NumDefinable₂ N fun x y ↦ y = f x :=
  numDefinable_of_natPrimrec hM (Primrec.nat_iff.mp hf)

end Papers.DixmierSpectra260926319v2.Certificate.OmegaModel
