module

public import Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStageFormula
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Model-relative valuation of first-order formulas

Each formula has a Boolean value on assignments of internal names and a first-order formula
defining its encoded graph in the ground model. Quantification uses Separation on the Boolean
carrier and model-relative completeness.
-/

public section

namespace Papers.DixmierSpectra260926319v2.Helpers.ModelRelativeFormulaValuation

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStageFormula
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanGlobalValue
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula

variable (M : ZFCModel) {B : Type*} [BooleanAlgebra B]
variable (A : MCompleteBooleanAlgebra M B) (fallback : M.1.Carrier) (P : InternalPreorder M.1)

/-- Free variables of the defining formula consist of seven forcing parameters, the assigned
names, and the proposed Boolean output. -/
abbrev ValueContext (n : ℕ) := Fin (7 + n) ⊕ Unit

private abbrev baseIndex {n : ℕ} (i : Fin 7) : ValueContext n :=
  Sum.inl (Fin.castAdd n i)

private abbrev nameIndex {n : ℕ} (i : Fin n) : ValueContext n := Sum.inl (Fin.natAdd 7 i)

private def parameters {n : ℕ} (xs : Fin n → InternalName P) : Fin (7 + n) → M.1.Carrier :=
  Fin.addCases ![P.conditions, A.carrierCode, A.infGraph, A.supGraph, A.complGraph,
    fallback, A.encode ⊥] (fun i ↦ (xs i).1)

/-- Interpret the free variables of the defining formula in the ground model. -/
def assignment {n : ℕ} (xs : Fin n → InternalName P) (x : M.1.Carrier) :
    ValueContext n → M.1.Carrier :=
  Sum.elim (parameters M A fallback P xs) (fun _ ↦ x)

private theorem assignment_base {n : ℕ} (xs : Fin n → InternalName P)
    (x : M.1.Carrier) (i : Fin 7) :
    assignment M A fallback P xs x (baseIndex i) =
      ![P.conditions, A.carrierCode, A.infGraph, A.supGraph, A.complGraph,
        fallback, A.encode ⊥] i := by
  simp [assignment, parameters, baseIndex]

private theorem assignment_name {n : ℕ} (xs : Fin n → InternalName P)
    (x : M.1.Carrier) (i : Fin n) :
    assignment M A fallback P xs x (nameIndex i) = (xs i).1 := by
  simp [assignment, parameters, nameIndex]

private theorem assignment_out {n : ℕ} (xs : Fin n → InternalName P) (x : M.1.Carrier) :
    assignment M A fallback P xs x (Sum.inr ()) = x := rfl

/-- A valuation equipped with its defining membership-language formula. -/
structure DefinableValue (n : ℕ) where
  value : (Fin n → InternalName P) → B
  graph : MembershipLanguage.Formula (ValueContext n)
  graph_realizes : ∀ xs x, graph.Realize (assignment M A fallback P xs x) ↔ x = A.encode (value xs)

private theorem comp_cons (f : α → β) (a : α) (as : Fin n → α) :
    f ∘ Matrix.vecCons a as = Matrix.vecCons (f a) (f ∘ as) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem comp_nil (f : α → β) : f ∘ (![] : Fin 0 → α) = ![] :=
  funext (fun i ↦ Fin.elim0 i)

private def falsumValue (n : ℕ) : DefinableValue M A fallback P n where
  value _ := ⊥
  graph := (Term.var (Sum.inr ())).equal (Term.var (baseIndex 6))
  graph_realizes xs x := by
    simp only [Formula.realize_equal, Term.realize_var, assignment_out, assignment_base]
    rfl

private noncomputable def atomValue {n : ℕ} (isMembership : Bool) (i j : Fin n) :
    DefinableValue M A fallback P n where
  value xs := if isMembership then (atomicBooleanValuationOfNames M A fallback P (xs i) (xs j)).2
    else (atomicBooleanValuationOfNames M A fallback P (xs i) (xs j)).1
  graph := (atomicCoordinateFormula A.orderFormula isMembership).relabel
    ![baseIndex 0, baseIndex 1, baseIndex 2, baseIndex 3, baseIndex 4, baseIndex 5,
      nameIndex i, nameIndex j, Sum.inr ()]
  graph_realizes xs x := by
    simp only [Formula.realize_relabel, comp_cons, comp_nil, assignment_out,
      assignment_base, assignment_name]
    exact realize_atomicCoordinateFormula M A fallback P (xs i) (xs j) x isMembership

private theorem complEntry_iff (a : B) (x : M.1.Carrier) :
    IsUnaryGraphEntry M.1 A.complGraph (A.encode a) x ↔ x = A.encode aᶜ := by
  constructor
  · rintro ⟨e, he, hPair⟩
    obtain ⟨b, hEncoded⟩ := (A.complGraph_correct e).mp he
    obtain ⟨hab, hx⟩ := NameRankFormula.zfcModel_kuratowskiPair_injective M hPair hEncoded
    rw [← A.encode_injective hab] at hx
    exact hx
  · rintro rfl
    obtain ⟨e, hPair⟩ := NameRankFormula.zfcModel_kuratowskiPair_exists M (A.encode a) (A.encode aᶜ)
    exact ⟨e, (A.complGraph_correct e).mpr ⟨a, hPair⟩, hPair⟩

private theorem supEntry_iff (a b : B) (x : M.1.Carrier) :
    IsBinaryGraphEntry M.1 A.supGraph (A.encode a) (A.encode b) x ↔ x = A.encode (a ⊔ b) := by
  constructor
  · rintro ⟨p, e, he, hInput, hOutput⟩
    obtain ⟨c, d, p', hInput', hOutput'⟩ := (A.supGraph_correct e).mp he
    obtain ⟨rfl, hx⟩ := NameRankFormula.zfcModel_kuratowskiPair_injective M hOutput hOutput'
    obtain ⟨hac, hbd⟩ := NameRankFormula.zfcModel_kuratowskiPair_injective M hInput hInput'
    rw [← A.encode_injective hac, ← A.encode_injective hbd] at hx
    exact hx
  · rintro rfl
    obtain ⟨p, hp⟩ := NameRankFormula.zfcModel_kuratowskiPair_exists M (A.encode a) (A.encode b)
    obtain ⟨e, he⟩ := NameRankFormula.zfcModel_kuratowskiPair_exists M p (A.encode (a ⊔ b))
    exact ⟨p, e, (A.supGraph_correct e).mpr ⟨a, b, p, hp, he⟩, hp, he⟩

private noncomputable def implicationGraph {n : ℕ}
    (left right : MembershipLanguage.Formula (ValueContext n)) :
    MembershipLanguage.Formula (ValueContext n) :=
  Formula.iExs (Fin 3)
    (left.relabel (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ ↦ Sum.inr 0)) ⊓
      right.relabel (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ ↦ Sum.inr 1)) ⊓
      unaryGraphFormula.relabel ![Sum.inl (baseIndex 4), Sum.inr 0, Sum.inr 2] ⊓
      binaryGraphFormula.relabel
        ![Sum.inl (baseIndex 3), Sum.inr 2, Sum.inr 1, Sum.inl (Sum.inr ())])

private noncomputable def implicationValue {n : ℕ}
    (L R : DefinableValue M A fallback P n) : DefinableValue M A fallback P n where
  value xs := (L.value xs)ᶜ ⊔ R.value xs
  graph := implicationGraph L.graph R.graph
  graph_realizes xs x := by
    have hAssign (w : Fin 3 → M.1.Carrier) (j : Fin 3) :
        Sum.elim (assignment M A fallback P xs x) w ∘
            Sum.elim (Sum.inl ∘ Sum.inl) (fun _ ↦ Sum.inr j) =
          assignment M A fallback P xs (w j) := by
      funext i
      cases i <;> rfl
    simp only [implicationGraph, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel,
      hAssign, L.graph_realizes, R.graph_realizes, comp_cons, comp_nil, Sum.elim_inl, Sum.elim_inr,
      assignment_out, assignment_base, unaryGraphFormula_realizes M.1,
      binaryGraphFormula_realizes M.1,
      and_assoc]
    constructor
    · rintro ⟨w, hl, hr, hc, hs⟩
      have hc' := (complEntry_iff M A (L.value xs) (w 2)).mp (hl ▸ hc)
      exact (supEntry_iff M A (L.value xs)ᶜ (R.value xs) x).mp (hc' ▸ hr ▸ hs)
    · intro h
      refine ⟨![A.encode (L.value xs), A.encode (R.value xs), A.encode (L.value xs)ᶜ],
        rfl, rfl, ?_, ?_⟩
      · exact (complEntry_iff M A _ _).mpr rfl
      · exact (supEntry_iff M A _ _ x).mpr h

private def bindLast (n : ℕ) : ValueContext (n + 1) → ((Fin (7 + n) ⊕ Unit) ⊕ Unit)
  | Sum.inl i => Fin.lastCases (Sum.inl (Sum.inr ())) (fun j ↦ Sum.inl (Sum.inl j)) i
  | Sum.inr _ => Sum.inr ()

private theorem bindLast_last (n : ℕ) :
    bindLast n (Sum.inl (Fin.last (7 + n))) = Sum.inl (Sum.inr ()) :=
  @Fin.lastCases_last (7 + n) (fun _ ↦ ((Fin (7 + n) ⊕ Unit) ⊕ Unit)) _ _

private theorem bindLast_castSucc (n : ℕ) (j : Fin (7 + n)) :
    bindLast n (Sum.inl j.castSucc) = Sum.inl (Sum.inl j) :=
  @Fin.lastCases_castSucc (7 + n) (fun _ ↦ ((Fin (7 + n) ⊕ Unit) ⊕ Unit)) _ _ j

private theorem parameters_snoc {n : ℕ} (xs : Fin n → InternalName P) (s : InternalName P) :
    parameters M A fallback P (Fin.snoc xs s) = Fin.snoc (parameters M A fallback P xs) s.1 := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · have h := @Fin.snoc_castSucc (7 + n) (fun _ ↦ M.1.Carrier) s.1
      (parameters M A fallback P xs) (Fin.castAdd n j)
    rw [Fin.castSucc_castAdd] at h
    rw [h]
    simp [parameters]
  · refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · calc
        parameters M A fallback P (Fin.snoc xs s) (Fin.natAdd 7 (Fin.last n)) = s.1 := by
          unfold parameters
          rw [Fin.addCases_right (Fin.last n), Fin.snoc_last]
        _ = _ := (@Fin.snoc_last (7 + n) (fun _ ↦ M.1.Carrier) s.1
          (parameters M A fallback P xs)).symm
    · calc
        parameters M A fallback P (Fin.snoc xs s) (Fin.natAdd 7 j.castSucc) = (xs j).1 := by
          simp [parameters]
        _ = _ := ((@Fin.snoc_castSucc (7 + n) (fun _ ↦ M.1.Carrier) s.1
          (parameters M A fallback P xs) (Fin.natAdd 7 j)).trans (by simp [parameters])).symm

private theorem realize_boundBody {n : ℕ} (D : DefinableValue M A fallback P (n + 1))
    (xs : Fin n → InternalName P) (s : InternalName P) (x : M.1.Carrier) :
    (D.graph.relabel (bindLast n)).Realize
        (Sum.elim (Sum.elim (parameters M A fallback P xs) (fun _ ↦ s.1)) (fun _ ↦ x)) ↔
      x = A.encode (D.value (Fin.snoc xs s)) := by
  rw [Formula.realize_relabel, ← D.graph_realizes]
  have hAssign : Sum.elim (Sum.elim (parameters M A fallback P xs) (fun _ : Unit ↦ s.1))
      (fun _ : Unit ↦ x) ∘ bindLast n = assignment M A fallback P (Fin.snoc xs s) x := by
    funext i
    rcases i with i | i
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Function.comp_apply, assignment, parameters_snoc, Sum.elim_inl, Fin.snoc_last]
        exact congrArg _ (bindLast_last n)
      · simp only [Function.comp_apply, bindLast_castSucc, assignment, parameters_snoc,
          Sum.elim_inl, Fin.snoc_castSucc]
    · rfl
  rw [hAssign]

private noncomputable def allGraph {n : ℕ} (D : DefinableValue M A fallback P (n + 1)) :
    MembershipLanguage.Formula (ValueContext n) :=
  universalValueFormula A.orderFormula (Fin.castAdd n 0) (Fin.castAdd n 1)
    (D.graph.relabel (bindLast n))

private theorem boundBody_correct {n : ℕ} (D : DefinableValue M A fallback P (n + 1))
    (xs : Fin n → InternalName P) (s : InternalName P) (b : B) :
    (D.graph.relabel (bindLast n)).Realize
        (Sum.elim (Sum.elim (parameters M A fallback P xs) (fun _ ↦ s.1)) (fun _ ↦ A.encode b)) ↔
      D.value (Fin.snoc xs s) = b :=
  (realize_boundBody M A fallback P D xs s _).trans
    ⟨fun h ↦ (A.encode_injective h).symm, fun h ↦ congrArg A.encode h.symm⟩

private theorem allGraph_exists {n : ℕ} (D : DefinableValue M A fallback P (n + 1))
    (xs : Fin n → InternalName P) :
    ∃ i, ∀ x, (allGraph M A fallback P D).Realize (assignment M A fallback P xs x) ↔
      x = A.encode i := by
  obtain ⟨_, i, _, _, _, h⟩ := zfcModel_universalValueFormula M A P
    (Fin.castAdd n 0) (Fin.castAdd n 1) (parameters M A fallback P xs)
    (Fin.addCases_left 0) (Fin.addCases_left 1) (D.graph.relabel (bindLast n))
    (fun s ↦ D.value (Fin.snoc xs s)) (boundBody_correct M A fallback P D xs)
  exact ⟨i, h⟩

private noncomputable def universalValue {n : ℕ} (D : DefinableValue M A fallback P (n + 1)) :
    DefinableValue M A fallback P n where
  value xs := Classical.choose (allGraph_exists M A fallback P D xs)
  graph := allGraph M A fallback P D
  graph_realizes xs := Classical.choose_spec (allGraph_exists M A fallback P D xs)

private theorem universalValue_isGLB {n : ℕ} (D : DefinableValue M A fallback P (n + 1))
    (xs : Fin n → InternalName P) :
    IsGLB (Set.range (fun s ↦ D.value (Fin.snoc xs s)))
      ((universalValue M A fallback P D).value xs) := by
  let b := (universalValue M A fallback P D).value xs
  have h := ((universalValue M A fallback P D).graph_realizes xs (A.encode b)).mpr rfl
  exact (realize_universalValueFormula_encode M A P (Fin.castAdd n 0) (Fin.castAdd n 1)
    (parameters M A fallback P xs) (Fin.addCases_left 0) (Fin.addCases_left 1)
    (D.graph.relabel (bindLast n)) (fun s ↦ D.value (Fin.snoc xs s))
    (boundBody_correct M A fallback P D xs) b).mp h

private theorem universalValue_mem_iff {n : ℕ} (D : DefinableValue M A fallback P (n + 1))
    (U : MGenericUltrafilter M A) (xs : Fin n → InternalName P) :
    (universalValue M A fallback P D).value xs ∈ U.1.carrier ↔
      ∀ s : InternalName P, D.value (Fin.snoc xs s) ∈ U.1.carrier := by
  obtain ⟨i, hDef, hMem⟩ := zfcModel_universalValueFormula_generic M A P
    (Fin.castAdd n 0) (Fin.castAdd n 1) (parameters M A fallback P xs)
    (Fin.addCases_left 0) (Fin.addCases_left 1) (D.graph.relabel (bindLast n))
    (fun s ↦ D.value (Fin.snoc xs s)) (boundBody_correct M A fallback P D xs) U
  have h := (hDef (A.encode i)).mpr rfl
  have hi := A.encode_injective (((universalValue M A fallback P D).graph_realizes _ _).mp h)
  rw [← hi]
  exact hMem

private def termIndex {n : ℕ} : MembershipLanguage.Term (Empty ⊕ Fin n) → Fin n
  | .var (.inr i) => i
  | .var (.inl e) => nomatch e
  | .func f _ => nomatch f

private theorem term_eq_boundVar {n : ℕ} (t : MembershipLanguage.Term (Empty ⊕ Fin n)) :
    t = boundVar (termIndex t) := by
  cases t with
  | var i => cases i with
    | inl e => cases e
    | inr i => rfl
  | func f _ => cases f

private theorem relation_arity {k : ℕ} (R : MembershipLanguage.Relations k) : k = 2 := by
  rcases k with _ | _ | _ | k
  · cases R
  · cases R
  · rfl
  · cases R

private def relationIndices {n k : ℕ} (R : MembershipLanguage.Relations k)
    (ts : Fin k → MembershipLanguage.Term (Empty ⊕ Fin n)) (i : Fin 2) : Fin n :=
  termIndex (ts (Fin.cast (relation_arity R).symm i))

private theorem rel_eq_memBound {n k : ℕ} (R : MembershipLanguage.Relations k)
    (ts : Fin k → MembershipLanguage.Term (Empty ⊕ Fin n)) :
    BoundedFormula.rel R ts = memBound (relationIndices R ts 0) (relationIndices R ts 1) := by
  obtain rfl := relation_arity R
  cases R
  have hTerms : ts =
      ![boundVar (relationIndices membershipSymbol ts 0),
        boundVar (relationIndices membershipSymbol ts 1)] := by
    funext i
    fin_cases i <;> exact term_eq_boundVar _
  change BoundedFormula.rel membershipSymbol ts = BoundedFormula.rel membershipSymbol _
  exact congrArg (BoundedFormula.rel membershipSymbol) hTerms

/-- Structural interpretation of the entire first-order membership language. -/
noncomputable def formulaValuation :
    ∀ {n : ℕ}, MembershipLanguage.BoundedFormula Empty n → DefinableValue M A fallback P n
  | n, .falsum => falsumValue M A fallback P n
  | _, .equal t u => atomValue M A fallback P false (termIndex t) (termIndex u)
  | _, .rel R ts => atomValue M A fallback P true (relationIndices R ts 0) (relationIndices R ts 1)
  | _, .imp φ ψ => implicationValue M A fallback P
      (formulaValuation φ) (formulaValuation ψ)
  | _, .all φ => universalValue M A fallback P (formulaValuation φ)

/-- Boolean value of a formula on an assignment of internal names. -/
noncomputable def formulaBooleanValue {n : ℕ} (φ : MembershipLanguage.BoundedFormula Empty n)
    (xs : Fin n → InternalName P) : B :=
  (formulaValuation M A fallback P φ).value xs

theorem formulaBooleanValue_definable {n : ℕ} (φ : MembershipLanguage.BoundedFormula Empty n)
    (xs : Fin n → InternalName P) (x : M.1.Carrier) :
    (formulaValuation M A fallback P φ).graph.Realize (assignment M A fallback P xs x) ↔
      x = A.encode (formulaBooleanValue M A fallback P φ xs) :=
  (formulaValuation M A fallback P φ).graph_realizes xs x

theorem formulaBooleanValue_all_isGLB {n : ℕ}
    (φ : MembershipLanguage.BoundedFormula Empty (n + 1)) (xs : Fin n → InternalName P) :
    IsGLB (Set.range (fun s ↦ formulaBooleanValue M A fallback P φ (Fin.snoc xs s)))
      (formulaBooleanValue M A fallback P (.all φ) xs) :=
  universalValue_isGLB M A fallback P (formulaValuation M A fallback P φ) xs

/-- Every equality atom in the membership language compares two indexed variables. -/
theorem equalityFormula_has_indices {n : ℕ}
    (t u : MembershipLanguage.Term (Empty ⊕ Fin n)) :
    ∃ i j : Fin n, BoundedFormula.equal t u = eqBound i j :=
  ⟨termIndex t, termIndex u,
    congrArg₂ BoundedFormula.equal (term_eq_boundVar t) (term_eq_boundVar u)⟩

/-- Every relation atom in the membership language is membership of two indexed variables. -/
theorem relationFormula_has_indices {n k : ℕ} (R : MembershipLanguage.Relations k)
    (ts : Fin k → MembershipLanguage.Term (Empty ⊕ Fin n)) :
    ∃ i j : Fin n, BoundedFormula.rel R ts = memBound i j :=
  ⟨relationIndices R ts 0, relationIndices R ts 1, rel_eq_memBound R ts⟩

@[simp] theorem formulaBooleanValue_falsum {n : ℕ} (xs : Fin n → InternalName P) :
    formulaBooleanValue M A fallback P (.falsum : MembershipLanguage.BoundedFormula Empty n) xs =
      ⊥ := by
  simp only [formulaBooleanValue, formulaValuation, falsumValue]

@[simp] theorem formulaBooleanValue_eqBound {n : ℕ} (i j : Fin n)
    (xs : Fin n → InternalName P) :
    formulaBooleanValue M A fallback P (eqBound i j) xs =
      (atomicBooleanValuationOfNames M A fallback P (xs i) (xs j)).1 := by
  simp only [eqBound, formulaBooleanValue, formulaValuation, atomValue, boundVar, termIndex]
  rfl

@[simp] theorem formulaBooleanValue_memBound {n : ℕ} (i j : Fin n)
    (xs : Fin n → InternalName P) :
    formulaBooleanValue M A fallback P (memBound i j) xs =
      (atomicBooleanValuationOfNames M A fallback P (xs i) (xs j)).2 := by
  simp only [memBound, formulaBooleanValue]
  rfl

@[simp] theorem formulaBooleanValue_imp {n : ℕ}
    (φ ψ : MembershipLanguage.BoundedFormula Empty n) (xs : Fin n → InternalName P) :
    formulaBooleanValue M A fallback P (.imp φ ψ) xs =
      (formulaBooleanValue M A fallback P φ xs)ᶜ ⊔ formulaBooleanValue M A fallback P ψ xs := by
  simp only [formulaBooleanValue, formulaValuation, implicationValue]

open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanQuotient

variable (U : MGenericUltrafilter M A)

private theorem quotientRealizes_all {n : ℕ}
    (φ : MembershipLanguage.BoundedFormula Empty (n + 1)) (xs : Fin n → InternalName P) :
    quotientRealizes M A fallback P U.1 (.all φ) xs ↔
      ∀ s : InternalName P, quotientRealizes M A fallback P U.1 φ (Fin.snoc xs s) := by
  let : MembershipLanguage.Structure (QuotientNames M A fallback P U.1) :=
    membershipStructure _ (quotientMember M A fallback P U.1)
  have hAssign (s : InternalName P) :
      Fin.snoc (fun i ↦ nameClass M A fallback P U.1 (xs i)) (nameClass M A fallback P U.1 s) =
        fun i ↦ nameClass M A fallback P U.1 (@Fin.snoc n (fun _ ↦ InternalName P) xs s i) := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last, Fin.snoc_last]
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  simp only [quotientRealizes, BoundedFormula.realize_all]
  constructor
  · intro h s
    exact Eq.mp (congrArg (φ.Realize (fun e ↦ nomatch e)) (hAssign s)) (h _)
  · intro h q
    refine Quotient.inductionOn q (fun s ↦ ?_)
    change φ.Realize (fun e ↦ nomatch e)
      (Fin.snoc (fun i ↦ nameClass M A fallback P U.1 (xs i)) (nameClass M A fallback P U.1 s))
    exact Eq.mpr (congrArg (φ.Realize (fun e ↦ nomatch e)) (hAssign s)) (h s)

/-- Generic truth for all first-order membership formulas in the quotient of internal names. -/
theorem quotientRealizes_iff_formulaBooleanValue_mem {n : ℕ}
    (φ : MembershipLanguage.BoundedFormula Empty n) (xs : Fin n → InternalName P) :
    quotientRealizes M A fallback P U.1 φ xs ↔
      formulaBooleanValue M A fallback P φ xs ∈ U.1.carrier := by
  induction φ with
  | falsum =>
    change False ↔ (⊥ : B) ∈ U.1.carrier
    exact ⟨False.elim, U.1.bot_not_mem⟩
  | equal t u =>
    change quotientRealizes M A fallback P U.1 (.equal t u) xs ↔
      (atomicBooleanValuationOfNames M A fallback P (xs (termIndex t)) (xs (termIndex u))).1 ∈
        U.1.carrier
    have hEq : BoundedFormula.equal t u = eqBound (termIndex t) (termIndex u) :=
      congrArg₂ BoundedFormula.equal (term_eq_boundVar t) (term_eq_boundVar u)
    rw [hEq]
    exact quotientRealizes_eqBound_iff M A fallback P U.1 _ _ xs
  | rel R ts =>
    change quotientRealizes M A fallback P U.1 (.rel R ts) xs ↔
      (atomicBooleanValuationOfNames M A fallback P (xs (relationIndices R ts 0))
        (xs (relationIndices R ts 1))).2 ∈ U.1.carrier
    rw [rel_eq_memBound R ts]
    exact quotientRealizes_memBound_iff M A fallback P U.1 _ _ xs
  | imp φ ψ ihφ ihψ =>
    change (quotientRealizes M A fallback P U.1 φ xs → quotientRealizes M A fallback P U.1 ψ xs) ↔
      (formulaBooleanValue M A fallback P φ xs)ᶜ ⊔
        formulaBooleanValue M A fallback P ψ xs ∈ U.1.carrier
    rw [ihφ, ihψ, U.1.sup_mem_iff, U.1.compl_mem_iff]
    tauto
  | all φ ih =>
    rw [quotientRealizes_all]
    exact (forall_congr' fun s ↦ ih (Fin.snoc xs s)).trans
      (universalValue_mem_iff M A fallback P (formulaValuation M A fallback P φ) U xs).symm

section PositiveForcing

local notation "Context" => genericContext_ofMGenericUltrafilter A U
local notation "Atomic" => booleanAtomicForcing M A fallback U
local notation "value" => formulaBooleanValue M A fallback A.forcingPreorder

private noncomputable def conditionOf (b : B) (hb : b ≠ ⊥) : ForcingCondition Context :=
  ⟨A.encode b, (A.positiveCarrierCode_mem_iff _).mpr ⟨b, rfl, hb⟩⟩

private theorem encode_strengthens_iff (a b : B) :
    A.forcingPreorder.Strengthens (A.encode a) (A.encode b) ↔ a ≤ b := by
  constructor
  · intro h
    obtain ⟨a', b', ha, hb, hLe⟩ := (A.orderFormula_correct _ _).mp h
    simpa only [A.encode_injective ha, A.encode_injective hb] using hLe
  · intro h
    exact (A.orderFormula_correct _ _).mpr ⟨a, b, rfl, rfl, h⟩

private theorem exists_encode_le_iff (b c : B) :
    (∃ a, A.encode a = A.encode b ∧ a ≤ c) ↔ b ≤ c :=
  ⟨fun ⟨_, he, h⟩ ↦ A.encode_injective he ▸ h, fun h ↦ ⟨b, rfl, h⟩⟩

private theorem forces_conditionOf_iff_le {n : ℕ}
    (φ : MembershipLanguage.BoundedFormula Empty n) (xs : Fin n → ForcingName Context)
    (b : B) (hb : b ≠ ⊥) :
    Forces Atomic φ xs (conditionOf M A U b hb) ↔ b ≤ value φ xs := by
  induction φ generalizing b with
  | falsum =>
    change False ↔ b ≤ (⊥ : B)
    exact ⟨False.elim, fun h ↦ hb (le_bot_iff.mp h)⟩
  | equal t u =>
    have hEq : BoundedFormula.equal t u = eqBound (termIndex t) (termIndex u) :=
      congrArg₂ BoundedFormula.equal (term_eq_boundVar t) (term_eq_boundVar u)
    change Forces Atomic (.equal t u) xs (conditionOf M A U b hb) ↔
      b ≤ (atomicBooleanValuationOfNames M A fallback A.forcingPreorder
        (xs (termIndex t)) (xs (termIndex u))).1
    rw [hEq]
    exact exists_encode_le_iff M A _ _
  | rel R ts =>
    change Forces Atomic (.rel R ts) xs (conditionOf M A U b hb) ↔
      b ≤ (atomicBooleanValuationOfNames M A fallback A.forcingPreorder
        (xs (relationIndices R ts 0)) (xs (relationIndices R ts 1))).2
    rw [rel_eq_memBound R ts]
    exact exists_encode_le_iff M A _ _
  | imp φ ψ ihφ ihψ =>
    change (∀ q : ForcingCondition Context,
        (Context).forcing.Strengthens q.1 (A.encode b) → Forces Atomic φ xs q →
          Forces Atomic ψ xs q) ↔ b ≤ (value φ xs)ᶜ ⊔ value ψ xs
    have hImp (c a d : B) : c ≤ aᶜ ⊔ d ↔ c ⊓ a ≤ d := by
      rw [sup_comm, ← himp_eq, le_himp_iff]
    refine Iff.trans ?_ (hImp b _ _).symm
    constructor
    · intro h
      let c := b ⊓ value φ xs
      by_cases hc : c = ⊥
      · change c ≤ _
        rw [hc]
        exact bot_le
      · exact (ihψ xs c hc).mp (h (conditionOf M A U c hc)
          ((encode_strengthens_iff M A c b).mpr inf_le_left) ((ihφ xs c hc).mpr inf_le_right))
    · intro h q hq hφ
      obtain ⟨c, hc, hPos⟩ := (A.positiveCarrierCode_mem_iff q.1).mp q.2
      have hCond : q = conditionOf M A U c hPos := Subtype.ext hc.symm
      subst q
      exact (ihψ xs c hPos).mpr ((le_inf ((encode_strengthens_iff M A c b).mp hq)
        ((ihφ xs c hPos).mp hφ)).trans h)
  | all φ ih =>
    change (∀ s : ForcingName Context, Forces Atomic φ (Fin.snoc xs s)
      (conditionOf M A U b hb)) ↔ b ≤ value (.all φ) xs
    have hGLB := formulaBooleanValue_all_isGLB M A fallback A.forcingPreorder φ xs
    constructor
    · intro h
      apply hGLB.2
      rintro _ ⟨s, rfl⟩
      exact (ih (Fin.snoc xs s) b hb).mp (h s)
    · intro h s
      exact (ih (Fin.snoc xs s) b hb).mpr (h.trans (hGLB.1 ⟨s, rfl⟩))

/-- A positive condition forces a formula exactly when its Boolean element is below the value. -/
theorem forces_iff_le_formulaBooleanValue {n : ℕ} (φ : MembershipLanguage.BoundedFormula Empty n)
    (xs : Fin n → ForcingName Context) (p : ForcingCondition Context) :
    Forces Atomic φ xs p ↔ ∃ b, A.encode b = p.1 ∧ b ≤ value φ xs := by
  obtain ⟨a, ha, hPos⟩ := (A.positiveCarrierCode_mem_iff p.1).mp p.2
  have hp : p = conditionOf M A U a hPos := Subtype.ext ha.symm
  subst p
  exact (forces_conditionOf_iff_le M A fallback U φ xs a hPos).trans
    (exists_encode_le_iff M A a _).symm

/-- A formula is true in the quotient exactly when a condition in the generic filter forces it. -/
theorem quotientRealizes_iff_exists_forces {n : ℕ} (φ : MembershipLanguage.BoundedFormula Empty n)
    (xs : Fin n → ForcingName Context) :
    quotientRealizes M A fallback A.forcingPreorder U.1 φ xs ↔
      ∃ p : ForcingCondition Context, p.1 ∈ (Context).generic ∧ Forces Atomic φ xs p := by
  refine (quotientRealizes_iff_formulaBooleanValue_mem M A fallback A.forcingPreorder U φ xs).trans
    ?_
  constructor
  · intro h
    have hPos : value φ xs ≠ ⊥ := fun he ↦ U.1.bot_not_mem (he ▸ h)
    let p := conditionOf M A U (value φ xs) hPos
    exact ⟨p, ⟨value φ xs, rfl, h⟩,
      (forces_iff_le_formulaBooleanValue M A fallback U φ xs p).mpr ⟨value φ xs, rfl, le_rfl⟩⟩
  · rintro ⟨p, ⟨a, ha, haU⟩, h⟩
    obtain ⟨b, hb, hLe⟩ := (forces_iff_le_formulaBooleanValue M A fallback U φ xs p).mp h
    have hab := A.encode_injective (ha.trans hb.symm)
    exact U.1.upward hLe (hab ▸ haU)

open Papers.DixmierSpectra260926319v2.IterationData.GenericQuotientInterface (membershipModel)
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanQuotientExtensionality
  (booleanGenericQuotient_mem_iff)

/-- The truth lemma for the membership model used by the positive-condition interface. -/
theorem booleanGenericQuotient_realizes_iff_exists_forces {n : ℕ}
    (φ : MembershipLanguage.BoundedFormula Empty n) (xs : Fin n → ForcingName Context) :
    let I := booleanGenericQuotient M A fallback U
    (membershipModel I).realizesBounded φ (fun i ↦ I.nameClass (xs i)) ↔
      ∃ p : ForcingCondition Context, p.1 ∈ (Context).generic ∧ Forces Atomic φ xs p := by
  let I := booleanGenericQuotient M A fallback U
  let Q := QuotientNames M A fallback A.forcingPreorder U.1
  have hMem : I.extensionMember = quotientMember M A fallback A.forcingPreorder U.1 :=
    funext fun x ↦ funext fun y ↦ propext (booleanGenericQuotient_mem_iff M A U fallback x y)
  let realizes (mem : Q → Q → Prop) : Prop :=
    let : MembershipLanguage.Structure Q := membershipStructure Q mem
    φ.Realize (fun e ↦ nomatch e) (fun i ↦ nameClass M A fallback A.forcingPreorder U.1 (xs i))
  exact (Iff.of_eq (congrArg realizes hMem)).trans
    (quotientRealizes_iff_exists_forces M A fallback U φ xs)

/-- The constructed quotient discharges the generic truth target of the forcing interface. -/
theorem booleanGenericQuotient_genericTruthTarget :
    (booleanGenericQuotient M A fallback U).GenericTruthTarget := by
  intro n φ xs
  exact booleanGenericQuotient_realizes_iff_exists_forces M A fallback U φ xs

end PositiveForcing

end Papers.DixmierSpectra260926319v2.Helpers.ModelRelativeFormulaValuation

end
