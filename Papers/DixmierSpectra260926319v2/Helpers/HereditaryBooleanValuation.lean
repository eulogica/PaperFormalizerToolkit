module

public import Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanQuotient

/-!
# Boolean valuation on hereditary function names

Boolean equality value one permits substitution in every formula. Normalization then allows
quantifiers to range over hereditary function names while preserving their Boolean values.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanValuation

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanGlobalValue
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanReflexivity
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleFormula
open Papers.DixmierSpectra260926319v2.Helpers.ModelRelativeFormulaValuation
open Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanNames
open Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanQuotient
open Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationEquality
open Toolkit.Foundations.SetTheory.CorazzaForcing

variable (M : ZFCModel) {B : Type*} [BooleanAlgebra B]
variable (A : MCompleteBooleanAlgebra M B) (fallback : M.1.Carrier)

section General

variable (P : InternalPreorder M.1)
local notation "Names" => InternalName P
local notation "atomic" => atomicBooleanValuationOfNames M A fallback P
local notation "value" => formulaBooleanValue M A fallback P

theorem atomicEquality_congr_equal_top (s t s' t' : Names)
    (hs : (atomic s s').1 = ⊤) (ht : (atomic t t').1 = ⊤) :
    (atomic s t).1 = (atomic s' t').1 := by
  have transfer (x y x' y' : Names) (hx : (atomic x x').1 = ⊤)
      (hy : (atomic y y').1 = ⊤) : (atomic x y).1 ≤ (atomic x' y').1 := by
    have hxSym := (atomicBooleanValuationOfNames_equality_symm M A fallback P x' x).trans hx
    have hLeft := (atomicBooleanValuationOfNames_atomicLaws M A fallback P x' x y).transitivity
    have hRight := (atomicBooleanValuationOfNames_atomicLaws M A fallback P x' y y').transitivity
    rw [hxSym, top_inf_eq] at hLeft
    rw [hy, inf_top_eq] at hRight
    exact hLeft.trans hRight
  exact le_antisymm (transfer s t s' t' hs ht)
    (transfer s' t' s t
      ((atomicBooleanValuationOfNames_equality_symm M A fallback P s' s).trans hs)
      ((atomicBooleanValuationOfNames_equality_symm M A fallback P t' t).trans ht))

theorem atomicMembership_congr_equal_top (s t s' t' : Names)
    (hs : (atomic s s').1 = ⊤) (ht : (atomic t t').1 = ⊤) :
    (atomic s t).2 = (atomic s' t').2 := by
  have transfer (x y x' y' : Names) (hx : (atomic x x').1 = ⊤)
      (hy : (atomic y y').1 = ⊤) : (atomic x y).2 ≤ (atomic x' y').2 := by
    have hLeft := (atomicBooleanValuationOfNames_atomicLaws M A fallback P x y x').memberCongr
    have hRight := (atomicBooleanValuationOfNames_atomicLaws M A fallback P x' y y').containerCongr
    rw [hx, inf_top_eq] at hLeft
    rw [hy, inf_top_eq] at hRight
    exact hLeft.trans hRight
  exact le_antisymm (transfer s t s' t' hs ht)
    (transfer s' t' s t
      ((atomicBooleanValuationOfNames_equality_symm M A fallback P s' s).trans hs)
      ((atomicBooleanValuationOfNames_equality_symm M A fallback P t' t).trans ht))

/-- Parameter assignments equal with Boolean value one give the same value to every formula. -/
theorem formulaBooleanValue_congr_equal_top {n : ℕ}
    (φ : MembershipLanguage.BoundedFormula Empty n) (xs ys : Fin n → Names)
    (hEqual : ∀ i, (atomic (xs i) (ys i)).1 = ⊤) : value φ xs = value φ ys := by
  induction φ with
  | falsum => simp only [formulaBooleanValue_falsum]
  | equal t u =>
    obtain ⟨i, j, hAtom⟩ := equalityFormula_has_indices t u
    simpa only [hAtom, formulaBooleanValue_eqBound] using
      atomicEquality_congr_equal_top M A fallback P (xs i) (xs j) (ys i) (ys j)
        (hEqual i) (hEqual j)
  | rel R ts =>
    obtain ⟨i, j, hAtom⟩ := relationFormula_has_indices R ts
    simpa only [hAtom, formulaBooleanValue_memBound] using
      atomicMembership_congr_equal_top M A fallback P (xs i) (xs j) (ys i) (ys j)
        (hEqual i) (hEqual j)
  | imp φ ψ ihφ ihψ =>
    simp only [formulaBooleanValue_imp]
    exact congrArg₂ (fun a b : B ↦ aᶜ ⊔ b) (ihφ xs ys hEqual) (ihψ xs ys hEqual)
  | all φ ih =>
    have hBody (a : Names) : value φ (Fin.snoc xs a) = value φ (Fin.snoc ys a) := by
      apply ih
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa only [Fin.snoc_last] using atomicBooleanValuationOfNames_equality_refl M A fallback P a
      · simpa only [Fin.snoc_castSucc] using hEqual j
    have hX := formulaBooleanValue_all_isGLB M A fallback P φ xs
    have hY := formulaBooleanValue_all_isGLB M A fallback P φ ys
    apply le_antisymm
    · apply hY.2
      rintro _ ⟨a, rfl⟩
      change value (.all φ) xs ≤ value φ (Fin.snoc ys a)
      rw [← hBody a]
      exact hX.1 ⟨a, rfl⟩
    · apply hX.2
      rintro _ ⟨a, rfl⟩
      change value (.all φ) ys ≤ value φ (Fin.snoc xs a)
      rw [hBody a]
      exact hY.1 ⟨a, rfl⟩

end General

local notation "FullNames" => InternalName A.booleanNamePreorder
local notation "HNames" => HereditaryBooleanName M A
local notation "embed" => hereditaryToInternalName M A
local notation "fullValue" => formulaBooleanValue M A fallback A.booleanNamePreorder

/-- The checked Boolean valuation restricted to hereditary function-name parameters. -/
noncomputable def hereditaryFormulaValue {n : ℕ}
    (φ : MembershipLanguage.BoundedFormula Empty n) (xs : Fin n → HNames) : B :=
  fullValue φ (embed ∘ xs)

private theorem embed_snoc {n : ℕ} (xs : Fin n → HNames) (a : HNames) :
    embed ∘ Fin.snoc xs a = Fin.snoc (embed ∘ xs) (embed a) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
    simp only [Function.comp_apply, Fin.snoc_last, Fin.snoc_castSucc]

@[simp] theorem hereditaryFormulaValue_falsum {n : ℕ} (xs : Fin n → HNames) :
    hereditaryFormulaValue M A fallback (.falsum : MembershipLanguage.BoundedFormula Empty n) xs =
      ⊥ := by
  simp only [hereditaryFormulaValue, formulaBooleanValue_falsum]

@[simp] theorem hereditaryFormulaValue_eqBound {n : ℕ} (i j : Fin n) (xs : Fin n → HNames) :
    hereditaryFormulaValue M A fallback (eqBound i j) xs =
      (atomicBooleanValuationOfNames M A fallback A.booleanNamePreorder
        (embed (xs i)) (embed (xs j))).1 := by
  simp only [hereditaryFormulaValue, formulaBooleanValue_eqBound, Function.comp_apply]

@[simp] theorem hereditaryFormulaValue_memBound {n : ℕ} (i j : Fin n) (xs : Fin n → HNames) :
    hereditaryFormulaValue M A fallback (memBound i j) xs =
      (atomicBooleanValuationOfNames M A fallback A.booleanNamePreorder
        (embed (xs i)) (embed (xs j))).2 := by
  simp only [hereditaryFormulaValue, formulaBooleanValue_memBound, Function.comp_apply]

@[simp] theorem hereditaryFormulaValue_imp {n : ℕ}
    (φ ψ : MembershipLanguage.BoundedFormula Empty n) (xs : Fin n → HNames) :
    hereditaryFormulaValue M A fallback (.imp φ ψ) xs =
      (hereditaryFormulaValue M A fallback φ xs)ᶜ ⊔ hereditaryFormulaValue M A fallback ψ xs := by
  simp only [hereditaryFormulaValue, formulaBooleanValue_imp]

/-- The universal value is the greatest lower bound over hereditary function names themselves. -/
theorem hereditaryFormulaValue_all_isGLB {n : ℕ}
    (φ : MembershipLanguage.BoundedFormula Empty (n + 1)) (xs : Fin n → HNames) :
    IsGLB (Set.range (fun a : HNames ↦ hereditaryFormulaValue M A fallback φ (Fin.snoc xs a)))
      (hereditaryFormulaValue M A fallback (.all φ) xs) := by
  have hFull := formulaBooleanValue_all_isGLB M A fallback A.booleanNamePreorder φ (embed ∘ xs)
  have hAppend (a : HNames) : hereditaryFormulaValue M A fallback φ (Fin.snoc xs a) =
      fullValue φ (Fin.snoc (embed ∘ xs) (embed a)) :=
    congrArg (fullValue φ) (embed_snoc M A xs a)
  constructor
  · rintro _ ⟨a, rfl⟩
    change hereditaryFormulaValue M A fallback (.all φ) xs ≤
      hereditaryFormulaValue M A fallback φ (Fin.snoc xs a)
    rw [hAppend a]
    exact hFull.1 ⟨embed a, rfl⟩
  · intro b hb
    apply hFull.2
    rintro _ ⟨a, rfl⟩
    change b ≤ fullValue φ (Fin.snoc (embed ∘ xs) a)
    obtain ⟨h, hEqual⟩ := internalName_hasHereditaryEquivalent M A fallback a
    have hBody := formulaBooleanValue_congr_equal_top M A fallback A.booleanNamePreorder φ
      (Fin.snoc (embed ∘ xs) a) (Fin.snoc (embed ∘ xs) (embed h)) (fun i ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · have hLeft := Fin.snoc_last (α := fun _ : Fin (n + 1) ↦ FullNames) a (embed ∘ xs)
          have hRight :=
            Fin.snoc_last (α := fun _ : Fin (n + 1) ↦ FullNames) (embed h) (embed ∘ xs)
          exact (congrArg₂ (fun s t : FullNames ↦
            (atomicBooleanValuationOfNames M A fallback A.booleanNamePreorder s t).1)
              hLeft hRight).trans hEqual
        · simpa only [Fin.snoc_castSucc, Function.comp_apply] using
            atomicBooleanValuationOfNames_equality_refl M A fallback A.booleanNamePreorder (embed (xs j)))
    rw [hBody, ← hAppend h]
    exact hb ⟨h, rfl⟩

@[simp] theorem hereditaryFormulaValue_not {n : ℕ}
    (φ : MembershipLanguage.BoundedFormula Empty n) (xs : Fin n → HNames) :
    hereditaryFormulaValue M A fallback φ.not xs = (hereditaryFormulaValue M A fallback φ xs)ᶜ := by
  change hereditaryFormulaValue M A fallback (.imp φ .falsum) xs = _
  rw [hereditaryFormulaValue_imp, hereditaryFormulaValue_falsum, sup_bot_eq]

/-- The existential value is the least upper bound over hereditary function names. -/
theorem hereditaryFormulaValue_ex_isLUB {n : ℕ}
    (φ : MembershipLanguage.BoundedFormula Empty (n + 1)) (xs : Fin n → HNames) :
    IsLUB (Set.range (fun a : HNames ↦ hereditaryFormulaValue M A fallback φ (Fin.snoc xs a)))
      (hereditaryFormulaValue M A fallback φ.ex xs) := by
  have hInf := hereditaryFormulaValue_all_isGLB M A fallback φ.not xs
  have hEx : hereditaryFormulaValue M A fallback φ.ex xs =
      (hereditaryFormulaValue M A fallback (.all φ.not) xs)ᶜ := by
    simp only [BoundedFormula.ex, hereditaryFormulaValue_not]
  rw [hEx]
  constructor
  · rintro _ ⟨a, rfl⟩
    have h := compl_le_compl (hInf.1 ⟨a, rfl⟩)
    simpa only [hereditaryFormulaValue_not, compl_compl] using h
  · intro b hb
    have hLower : bᶜ ≤ hereditaryFormulaValue M A fallback (.all φ.not) xs := by
      apply hInf.2
      rintro _ ⟨a, rfl⟩
      change bᶜ ≤ hereditaryFormulaValue M A fallback φ.not (Fin.snoc xs a)
      rw [hereditaryFormulaValue_not]
      exact compl_le_compl (hb ⟨a, rfl⟩)
    simpa only [compl_compl] using compl_le_compl hLower

@[simp] theorem hereditaryFormulaValue_inf {n : ℕ}
    (φ ψ : MembershipLanguage.BoundedFormula Empty n) (xs : Fin n → HNames) :
    hereditaryFormulaValue M A fallback (φ ⊓ ψ) xs =
      hereditaryFormulaValue M A fallback φ xs ⊓ hereditaryFormulaValue M A fallback ψ xs := by
  change hereditaryFormulaValue M A fallback (BoundedFormula.imp φ ψ.not).not xs = _
  rw [hereditaryFormulaValue_not, hereditaryFormulaValue_imp, hereditaryFormulaValue_not,
    compl_sup, compl_compl, compl_compl]

/-- Atomic values and the compositional clauses uniquely determine the valuation. -/
theorem hereditaryFormulaValue_unique
    (W : ∀ {n : ℕ}, MembershipLanguage.BoundedFormula Empty n → (Fin n → HNames) → B)
    (hBot : ∀ {n} (xs : Fin n → HNames), W .falsum xs = ⊥)
    (hEq : ∀ {n} (i j : Fin n) (xs : Fin n → HNames), W (eqBound i j) xs =
      (atomicBooleanValuationOfNames M A fallback A.booleanNamePreorder
        (embed (xs i)) (embed (xs j))).1)
    (hMem : ∀ {n} (i j : Fin n) (xs : Fin n → HNames), W (memBound i j) xs =
      (atomicBooleanValuationOfNames M A fallback A.booleanNamePreorder
        (embed (xs i)) (embed (xs j))).2)
    (hImp : ∀ {n} (φ ψ : MembershipLanguage.BoundedFormula Empty n) (xs : Fin n → HNames),
      W (.imp φ ψ) xs = (W φ xs)ᶜ ⊔ W ψ xs)
    (hAll : ∀ {n} (φ : MembershipLanguage.BoundedFormula Empty (n + 1))
      (xs : Fin n → HNames), IsGLB (Set.range (fun a : HNames ↦ W φ (Fin.snoc xs a)))
        (W (.all φ) xs))
    {n : ℕ} (φ : MembershipLanguage.BoundedFormula Empty n) (xs : Fin n → HNames) :
    W φ xs = hereditaryFormulaValue M A fallback φ xs := by
  induction φ with
  | falsum => rw [hBot, hereditaryFormulaValue_falsum]
  | equal t u =>
    obtain ⟨i, j, hAtom⟩ := equalityFormula_has_indices t u
    rw [hAtom, hEq, hereditaryFormulaValue_eqBound]
  | rel R ts =>
    obtain ⟨i, j, hAtom⟩ := relationFormula_has_indices R ts
    rw [hAtom, hMem, hereditaryFormulaValue_memBound]
  | imp φ ψ ihφ ihψ =>
    rw [hImp, hereditaryFormulaValue_imp, ihφ xs, ihψ xs]
  | all φ ih =>
    have hW := hAll φ xs
    have hV := hereditaryFormulaValue_all_isGLB M A fallback φ xs
    apply le_antisymm
    · apply hV.2
      rintro _ ⟨a, rfl⟩
      change W (.all φ) xs ≤ hereditaryFormulaValue M A fallback φ (Fin.snoc xs a)
      rw [← ih (Fin.snoc xs a)]
      exact hW.1 ⟨a, rfl⟩
    · apply hW.2
      rintro _ ⟨a, rfl⟩
      change hereditaryFormulaValue M A fallback (.all φ) xs ≤ W φ (Fin.snoc xs a)
      rw [ih (Fin.snoc xs a)]
      exact hV.1 ⟨a, rfl⟩

/-- The restricted valuation retains generic truth for the hereditary quotient. -/
theorem hereditaryQuotientRealizes_iff_hereditaryFormulaValue_mem
    (U : MGenericUltrafilter M A) {n : ℕ}
    (φ : MembershipLanguage.BoundedFormula Empty n) (xs : Fin n → HNames) :
    hereditaryQuotientRealizes M A fallback U.1 φ xs ↔
      hereditaryFormulaValue M A fallback φ xs ∈ U.1.carrier :=
  hereditaryQuotientRealizes_iff_value_mem M A fallback U φ xs

end Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanValuation

end
