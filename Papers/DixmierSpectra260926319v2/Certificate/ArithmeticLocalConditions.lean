module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeArithmeticLanguage
public import Papers.DixmierSpectra260926319v2.Certificate.OmegaModelBranches
public import Mathlib.Data.Finite.Sum
public import Mathlib.Data.Fintype.EquivFin

/-!
# Arithmetic formulas and local conditions

Let φ be a formula of arithmetic with real parameters and one free real variable b. The statement
φ(b) holds if and only if there are finitely many further functions of natural numbers which
together with b satisfy finitely many local conditions: the values of the terms, the truth values of
the subformulas and a counterexample for each false universal statement. So a real b with φ(b) can
be found by following a branch of a tree. If the parameters belong to a well-founded ω-model of ZF,
then the model contains such a real as soon as there is one. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.OmegaModel

open Papers.DixmierSpectra260926319v2.ModelTheory
open BorelRealCode.Arithmetic (StandardOmega Term Formula Holds eval FunctionSymbol RelationSymbol)
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)
open Toolkit.Foundations.SetTheory.MembershipDefinability
open Toolkit.Foundations.SetTheory.MembershipRecursion

universe u v

variable {M : MembershipModel.{u}} (N : StandardOmega M)

/-! ### Families of functions given by local conditions -/

/-- Rename the functions of a local condition. -/
def LocalCondition.map {γ δ : Type} (f : γ → δ) (c : LocalCondition γ) : LocalCondition δ :=
  ⟨f ∘ c.index, c.position, c.rel⟩

/-- The positions of a local condition are primitive recursive, and its relation is definable in the
model. -/
def LocalCondition.IsDefinable {γ : Type} (c : LocalCondition γ) : Prop :=
  (∀ i, Primrec (c.position i)) ∧ NumDefinable₄ N c.rel

/-- A property of families of functions which holds if and only if finitely many further functions
exist such that finitely many definable local conditions are satisfied. -/
def IsLocal {α : Type} (P : (α → ℕ → ℕ) → Prop) : Prop :=
  ∃ (β : Type) (_ : Finite β) (L : List (LocalCondition (α ⊕ β))),
    (∀ c ∈ L, c.IsDefinable N) ∧ ∀ v, P v ↔ ∃ w : β → ℕ → ℕ, ∀ c ∈ L, c.Holds (Sum.elim v w)

namespace IsLocal

variable {N} {α δ : Type}

lemma congr {P Q : (α → ℕ → ℕ) → Prop} (hP : IsLocal N P) (h : ∀ v, P v ↔ Q v) : IsLocal N Q := by
  obtain ⟨β, hβ, L, hL, hP⟩ := hP
  exact ⟨β, hβ, L, hL, fun v ↦ (h v).symm.trans (hP v)⟩

/-- A single local condition. -/
lemma of_condition {c : LocalCondition α} (hc : c.IsDefinable N) : IsLocal N c.Holds := by
  refine ⟨Empty, inferInstance, [c.map Sum.inl], fun d hd ↦ ?_,
    fun v ↦ ⟨fun h ↦ ⟨Empty.elim, ?_⟩, ?_⟩⟩
  · rw [List.mem_singleton.mp hd]
    exact hc
  · intro d hd
    rw [List.mem_singleton.mp hd]
    exact h
  · rintro ⟨w, hw⟩
    exact hw _ (List.mem_singleton.mpr rfl)

lemma and {P Q : (α → ℕ → ℕ) → Prop} (hP : IsLocal N P) (hQ : IsLocal N Q) :
    IsLocal N fun v ↦ P v ∧ Q v := by
  obtain ⟨β, hβ, L, hL, hP⟩ := hP
  obtain ⟨β', hβ', L', hL', hQ⟩ := hQ
  refine ⟨β ⊕ β', inferInstance, L.map (LocalCondition.map (Sum.map id Sum.inl)) ++
    L'.map (LocalCondition.map (Sum.map id Sum.inr)), fun d hd ↦ ?_, fun v ↦ ?_⟩
  · obtain hd | hd := List.mem_append.mp hd
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      exact hL c hc
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      exact hL' c hc
  · have h1 (w : β ⊕ β' → ℕ → ℕ) (c : LocalCondition (α ⊕ β)) :
        (c.map (Sum.map id Sum.inl)).Holds (Sum.elim v w) ↔
          c.Holds (Sum.elim v (w ∘ Sum.inl)) := by
      have h : Sum.elim v (w ∘ Sum.inl) = Sum.elim v w ∘ Sum.map id Sum.inl := by
        funext x; cases x <;> rfl
      rw [h]
      exact Iff.rfl
    have h2 (w : β ⊕ β' → ℕ → ℕ) (c : LocalCondition (α ⊕ β')) :
        (c.map (Sum.map id Sum.inr)).Holds (Sum.elim v w) ↔
          c.Holds (Sum.elim v (w ∘ Sum.inr)) := by
      have h : Sum.elim v (w ∘ Sum.inr) = Sum.elim v w ∘ Sum.map id Sum.inr := by
        funext x; cases x <;> rfl
      rw [h]
      exact Iff.rfl
    refine (and_congr (hP v) (hQ v)).trans ?_
    constructor
    · rintro ⟨⟨w, hw⟩, w', hw'⟩
      refine ⟨Sum.elim w w', fun d hd ↦ ?_⟩
      obtain hd | hd := List.mem_append.mp hd
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
        exact (h1 _ c).mpr (hw c hc)
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
        exact (h2 _ c).mpr (hw' c hc)
    · rintro ⟨w, hw⟩
      exact ⟨⟨w ∘ Sum.inl, fun c hc ↦ (h1 w c).mp
          (hw _ (List.mem_append.mpr (Or.inl (List.mem_map_of_mem hc))))⟩,
        w ∘ Sum.inr, fun c hc ↦ (h2 w c).mp
          (hw _ (List.mem_append.mpr (Or.inr (List.mem_map_of_mem hc))))⟩

/-- Existence of finitely many functions. -/
lemma ex [Finite δ] {P : (α ⊕ δ → ℕ → ℕ) → Prop} (hP : IsLocal N P) :
    IsLocal N fun v ↦ ∃ u : δ → ℕ → ℕ, P (Sum.elim v u) := by
  obtain ⟨β, hβ, L, hL, hP⟩ := hP
  refine ⟨δ ⊕ β, inferInstance, L.map (LocalCondition.map (Equiv.sumAssoc α δ β)), fun d hd ↦ ?_,
    fun v ↦ ?_⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
    exact hL c hc
  · have h (u : δ → ℕ → ℕ) (w : β → ℕ → ℕ) (c : LocalCondition ((α ⊕ δ) ⊕ β)) :
        (c.map (Equiv.sumAssoc α δ β)).Holds (Sum.elim v (Sum.elim u w)) ↔
          c.Holds (Sum.elim (Sum.elim v u) w) := by
      have h : Sum.elim (Sum.elim v u) w = Sum.elim v (Sum.elim u w) ∘ Equiv.sumAssoc α δ β := by
        funext x
        obtain (x | x) | x := x <;> rfl
      rw [h]
      exact Iff.rfl
    simp only [hP]
    constructor
    · rintro ⟨u, w, hw⟩
      refine ⟨Sum.elim u w, fun d hd ↦ ?_⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      exact (h u w c).mpr (hw c hc)
    · rintro ⟨w, hw⟩
      refine ⟨w ∘ Sum.inl, w ∘ Sum.inr, fun c hc ↦ (h _ _ c).mp ?_⟩
      rw [Sum.elim_comp_inl_inr]
      exact hw _ (List.mem_map_of_mem hc)

/-- Renaming of the functions. -/
lemma comp {P : (δ → ℕ → ℕ) → Prop} (hP : IsLocal N P) (f : δ → α) :
    IsLocal N fun v ↦ P (v ∘ f) := by
  obtain ⟨β, hβ, L, hL, hP⟩ := hP
  refine ⟨β, hβ, L.map (LocalCondition.map (Sum.map f id)), fun d hd ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
    exact hL c hc
  · have h (w : β → ℕ → ℕ) (c : LocalCondition (δ ⊕ β)) :
        (c.map (Sum.map f id)).Holds (Sum.elim v w) ↔ c.Holds (Sum.elim (v ∘ f) w) := by
      have h : Sum.elim (v ∘ f) w = Sum.elim v w ∘ Sum.map f id := by
        funext x; cases x <;> rfl
      rw [h]
      exact Iff.rfl
    simp only [hP, List.forall_mem_map, h]

end IsLocal

/-! ### Terms and formulas -/

/-- The tuple of n natural numbers coded by x. -/
def decodeTuple : (n : ℕ) → ℕ → Fin n → ℕ
  | 0, _ => Fin.elim0
  | n + 1, x => Fin.snoc (decodeTuple n x.unpair.1) x.unpair.2

lemma primrec_decodeTuple (n : ℕ) (i : Fin n) : Primrec fun x ↦ decodeTuple n x i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp only [decodeTuple, Fin.snoc_last]
      exact Primrec.snd.comp Primrec.unpair
    · simp only [decodeTuple, Fin.snoc_castSucc]
      exact (ih i).comp (Primrec.fst.comp Primrec.unpair)

variable {N} {ρ : Type v} (hM : SatisfiesZF M) {a : ρ → ℕ → ℕ}
  (ha : ∀ r, NumDefinable₂ N fun x y ↦ y = a r x)

/-- The condition on values of functions at the same argument. -/
lemma isLocal_pointwise {α : Type} (i j k : α) {r : ℕ → ℕ → ℕ → ℕ → Prop} (hr : NumDefinable₄ N r) :
    IsLocal N fun v : α → ℕ → ℕ ↦ ∀ x, r x (v i x) (v j x) (v k x) :=
  IsLocal.of_condition (c := ⟨![i, j, k], fun _ x ↦ x, r⟩) ⟨fun _ ↦ Primrec.id, hr⟩

include hM ha in
/-- [The function which gives the values of a term](goal) is determined by local conditions. -/
theorem isLocal_term {n : ℕ} (t : Term (ρ ⊕ Unit) n) :
    IsLocal N fun v : Fin 2 → ℕ → ℕ ↦
      ∀ x, v 1 x = eval (Sum.elim a fun _ ↦ v 0) t (decodeTuple n x) := by
  induction t with
  | var i =>
    obtain e | i := i
    · exact e.elim
    · have h := numDefinable_of_primrec (N := N) hM (primrec_decodeTuple n i)
      exact (isLocal_pointwise 1 1 1 (r := fun x y _ _ ↦ y = decodeTuple n x i)
        (h.subst (isNumTerm_var _) (isNumTerm_var _))).congr fun v ↦ Iff.rfl
  | func f ts ih =>
    cases f with
    | numeral k =>
      exact (isLocal_pointwise 1 1 1 (r := fun _ y _ _ ↦ y = k)
        (.eq (isNumTerm_var _) (isNumTerm_const _))).congr fun v ↦ Iff.rfl
    | unary f hf =>
      have h := numDefinable_of_primrec (N := N) hM hf
      refine (IsLocal.ex (δ := Unit) (((ih 0).comp ![Sum.inl 0, Sum.inr ()]).and
        (isLocal_pointwise (Sum.inl 1) (Sum.inr ()) (Sum.inr ()) (r := fun _ y z _ ↦ y = f z)
          (h.subst (isNumTerm_var _) (isNumTerm_var _))))).congr fun v ↦ ⟨?_, fun h ↦ ?_⟩
      · rintro ⟨u, hu, h⟩ x
        exact (h x).trans (congrArg f (hu x))
      · exact ⟨fun _ x ↦ eval (Sum.elim a fun _ ↦ v 0) (ts 0) (decodeTuple n x), fun x ↦ rfl, h⟩
    | binary f hf =>
      have h := numDefinable_of_primrec₂ (N := N) hM hf
      refine (IsLocal.ex (δ := Bool) ((((ih 0).comp ![Sum.inl 0, Sum.inr false]).and
        ((ih 1).comp ![Sum.inl 0, Sum.inr true])).and
        (isLocal_pointwise (Sum.inl 1) (Sum.inr false) (Sum.inr true)
          (r := fun _ y z w ↦ y = f z w)
          (h.subst (isNumTerm_var _) (isNumTerm_var _) (isNumTerm_var _))))).congr
        fun v ↦ ⟨?_, fun h ↦ ?_⟩
      · rintro ⟨u, ⟨hu, hu'⟩, h⟩ x
        exact (h x).trans (congrArg₂ f (hu x) (hu' x))
      · exact ⟨fun b x ↦ eval (Sum.elim a fun _ ↦ v 0) (ts (if b then 1 else 0)) (decodeTuple n x),
          ⟨fun x ↦ rfl, fun x ↦ rfl⟩, h⟩
    | read r =>
      obtain r | r := r
      · refine (IsLocal.ex (δ := Unit) (((ih 0).comp ![Sum.inl 0, Sum.inr ()]).and
          (isLocal_pointwise (Sum.inl 1) (Sum.inr ()) (Sum.inr ()) (r := fun _ y z _ ↦ y = a r z)
            ((ha r).subst (isNumTerm_var _) (isNumTerm_var _))))).congr fun v ↦ ⟨?_, fun h ↦ ?_⟩
        · rintro ⟨u, hu, h⟩ x
          exact (h x).trans (congrArg (a r) (hu x))
        · exact ⟨fun _ x ↦ eval (Sum.elim a fun _ ↦ v 0) (ts 0) (decodeTuple n x), fun x ↦ rfl, h⟩
      · -- The value of the variable real at the value of a term.
        have hr : NumDefinable₄ N fun x y z w ↦ y = x.unpair.2 → z = w := by
          have h := numDefinable_of_primrec (N := N) hM (Primrec.snd.comp Primrec.unpair)
          exact .imp (h.subst (isNumTerm_var _) (isNumTerm_var _))
            (.eq (isNumTerm_var _) (isNumTerm_var _))
        have h1 : Primrec fun x : ℕ ↦ x.unpair.1 := Primrec.fst.comp Primrec.unpair
        have h2 : Primrec fun x : ℕ ↦ x.unpair.2 := Primrec.snd.comp Primrec.unpair
        refine (IsLocal.ex (δ := Unit) (((ih 0).comp ![Sum.inl 0, Sum.inr ()]).and
          (IsLocal.of_condition (c := ⟨![Sum.inr (), Sum.inl 1, Sum.inl 0],
            ![fun x ↦ x.unpair.1, fun x ↦ x.unpair.1, fun x ↦ x.unpair.2],
            fun x y z w ↦ y = x.unpair.2 → z = w⟩)
            ⟨Fin.forall_fin_succ.mpr ⟨h1, Fin.forall_fin_two.mpr ⟨h1, h2⟩⟩, hr⟩))).congr
          fun v ↦ ⟨?_, fun h ↦ ?_⟩
        · rintro ⟨u, hu, h⟩ x
          have hx := h (Nat.pair x (u () x))
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.unpair_pair,
            Sum.elim_inl, Sum.elim_inr, forall_const] at hx
          exact hx.trans (congrArg (v 0) (hu x))
        · refine ⟨fun _ x ↦ eval (Sum.elim a fun _ ↦ v 0) (ts 0) (decodeTuple n x), fun x ↦ rfl,
            fun x hx ↦ ?_⟩
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Sum.elim_inl,
            Sum.elim_inr] at hx ⊢
          rw [← hx]
          exact h _

include hM ha in
/-- [The function which gives the truth values of a formula](goal) is determined by local
conditions. -/
theorem isLocal_formula {n : ℕ} (φ : Formula (ρ ⊕ Unit) n) :
    IsLocal N fun v : Fin 2 → ℕ → ℕ ↦
      ∀ x, v 1 x = 1 ↔ Holds (Sum.elim a fun _ ↦ v 0) φ (decodeTuple n x) := by
  classical
  induction φ with
  | falsum =>
    refine (isLocal_pointwise 1 1 1 (r := fun _ y _ _ ↦ ¬ y = 1)
      (.not (.eq (isNumTerm_var _) (isNumTerm_const _)))).congr fun v ↦ ?_
    exact forall_congr' fun x ↦ ⟨fun h ↦ iff_of_false h id, fun h ↦ h.mp⟩
  | equal t s =>
    refine (IsLocal.ex (δ := Bool) ((((isLocal_term hM ha t).comp ![Sum.inl 0, Sum.inr false]).and
      ((isLocal_term hM ha s).comp ![Sum.inl 0, Sum.inr true])).and
      (isLocal_pointwise (Sum.inl 1) (Sum.inr false) (Sum.inr true)
        (r := fun _ y z w ↦ y = 1 ↔ z = w) (.iff (.eq (isNumTerm_var _) (isNumTerm_const _))
          (.eq (isNumTerm_var _) (isNumTerm_var _)))))).congr fun v ↦ ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨u, ⟨hu, hu'⟩, h⟩ x
      refine (h x).trans ?_
      rw [BorelRealCode.Arithmetic.holds_equal]
      exact iff_of_eq (congrArg₂ Eq (hu x) (hu' x))
    · exact ⟨fun b x ↦ eval (Sum.elim a fun _ ↦ v 0) (if b then s else t) (decodeTuple _ x),
        ⟨fun x ↦ rfl, fun x ↦ rfl⟩, h⟩
  | rel R ts =>
    cases R with
    | less =>
      refine (IsLocal.ex (δ := Bool)
        ((((isLocal_term hM ha (ts 0)).comp ![Sum.inl 0, Sum.inr false]).and
        ((isLocal_term hM ha (ts 1)).comp ![Sum.inl 0, Sum.inr true])).and
        (isLocal_pointwise (Sum.inl 1) (Sum.inr false) (Sum.inr true)
          (r := fun _ y z w ↦ y = 1 ↔ z < w) (.iff (.eq (isNumTerm_var _) (isNumTerm_const _))
            (.lt (isNumTerm_var _) (isNumTerm_var _)))))).congr fun v ↦ ⟨?_, fun h ↦ ?_⟩
      · rintro ⟨u, ⟨hu, hu'⟩, h⟩ x
        exact (h x).trans (iff_of_eq (congrArg₂ (· < ·) (hu x) (hu' x)))
      · exact ⟨fun b x ↦ eval (Sum.elim a fun _ ↦ v 0) (ts (if b then 1 else 0)) (decodeTuple _ x),
          ⟨fun x ↦ rfl, fun x ↦ rfl⟩, h⟩
  | imp φ ψ ihφ ihψ =>
    refine (IsLocal.ex (δ := Bool) (((ihφ.comp ![Sum.inl 0, Sum.inr false]).and
      (ihψ.comp ![Sum.inl 0, Sum.inr true])).and
      (isLocal_pointwise (Sum.inl 1) (Sum.inr false) (Sum.inr true)
        (r := fun _ y z w ↦ y = 1 ↔ (z = 1 → w = 1))
        (.iff (.eq (isNumTerm_var _) (isNumTerm_const _))
          (.imp (.eq (isNumTerm_var _) (isNumTerm_const _))
            (.eq (isNumTerm_var _) (isNumTerm_const _))))))).congr fun v ↦ ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨u, ⟨hu, hu'⟩, h⟩ x
      refine (h x).trans ?_
      rw [BorelRealCode.Arithmetic.holds_imp]
      exact imp_congr (hu x) (hu' x)
    · refine ⟨fun b x ↦ if Holds (Sum.elim a fun _ ↦ v 0) (if b then ψ else φ) (decodeTuple _ x)
        then 1 else 0, ⟨fun x ↦ ?_, fun x ↦ ?_⟩, fun x ↦ ?_⟩
      · simp
      · simp
      · rw [Sum.elim_inl, h x, BorelRealCode.Arithmetic.holds_imp]
        simp
  | @all n φ ih =>
    have h1 : Primrec fun x : ℕ ↦ x.unpair.1 := Primrec.fst.comp Primrec.unpair
    have h2 : Primrec fun x : ℕ ↦ x.unpair.2 := Primrec.snd.comp Primrec.unpair
    -- The function u false gives the truth values of φ, and u true gives counterexamples.
    refine (IsLocal.ex (δ := Bool) ((ih.comp ![Sum.inl 0, Sum.inr false]).and
      ((IsLocal.of_condition (c := ⟨![Sum.inl 1, Sum.inr false, Sum.inr false],
        ![fun x ↦ x.unpair.1, id, id], fun _ y z _ ↦ y = 1 → z = 1⟩)
        ⟨Fin.forall_fin_succ.mpr ⟨h1, Fin.forall_fin_two.mpr ⟨Primrec.id, Primrec.id⟩⟩,
          .imp (.eq (isNumTerm_var _) (isNumTerm_const _))
            (.eq (isNumTerm_var _) (isNumTerm_const _))⟩).and
      (IsLocal.of_condition (c := ⟨![Sum.inl 1, Sum.inr true, Sum.inr false],
        ![fun x ↦ x.unpair.1, fun x ↦ x.unpair.1, id],
        fun x y z w ↦ ¬ y = 1 → z = x.unpair.2 → ¬ w = 1⟩)
        ⟨Fin.forall_fin_succ.mpr ⟨h1, Fin.forall_fin_two.mpr ⟨h1, Primrec.id⟩⟩,
          .imp (.not (.eq (isNumTerm_var _) (isNumTerm_const _)))
            (.imp ((numDefinable_of_primrec (N := N) hM h2).subst (isNumTerm_var _)
              (isNumTerm_var _)) (.not (.eq (isNumTerm_var _) (isNumTerm_const _))))⟩)))).congr
      fun v ↦ ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨u, hu, h, h'⟩ x
      rw [BorelRealCode.Arithmetic.holds_all]
      have hdec (k : ℕ) : decodeTuple (n + 1) (Nat.pair x k) = Fin.snoc (decodeTuple n x) k := by
        simp only [decodeTuple, Nat.unpair_pair]
      constructor
      · intro hx k
        have hk := h (Nat.pair x k)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.unpair_pair, id, Sum.elim_inl,
          Sum.elim_inr] at hk
        rw [← hdec]
        exact (hu _).mp (hk hx)
      · intro hx
        by_contra hcon
        have hk := h' (Nat.pair x (u true x))
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.unpair_pair, id,
          Sum.elim_inl, Sum.elim_inr] at hk
        refine hk hcon trivial ((hu _).mpr ?_)
        rw [hdec]
        exact hx _
    · refine ⟨fun b x ↦ if b then
          (if hx : ∃ k, ¬ Holds (Sum.elim a fun _ ↦ v 0) φ (Fin.snoc (decodeTuple n x) k)
            then hx.choose else 0)
          else if Holds (Sum.elim a fun _ ↦ v 0) φ (decodeTuple (n + 1) x) then 1 else 0,
        fun x ↦ ?_, fun x hx ↦ ?_, fun x hx hx' ↦ ?_⟩
      · simp
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, id, Sum.elim_inl,
          Sum.elim_inr] at hx ⊢
        have hx := (BorelRealCode.Arithmetic.holds_all _ _ _).mp ((h _).mp hx) x.unpair.2
        have hx : Holds (Sum.elim a fun _ ↦ v 0) φ (decodeTuple (n + 1) x) := hx
        simp [hx]
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, id, Sum.elim_inl,
          Sum.elim_inr, if_true] at hx hx' ⊢
        rw [h, BorelRealCode.Arithmetic.holds_all] at hx
        push Not at hx
        have hspec := hx.choose_spec
        rw [dif_pos hx] at hx'
        rw [hx'] at hspec
        have hspec : ¬ Holds (Sum.elim a fun _ ↦ v 0) φ (decodeTuple (n + 1) x) := hspec
        simp [hspec]

end Papers.DixmierSpectra260926319v2.Certificate.OmegaModel
