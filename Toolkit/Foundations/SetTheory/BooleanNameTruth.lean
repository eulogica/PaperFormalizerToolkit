module

public import Mathlib.ModelTheory.ElementaryMaps
public import Papers.DixmierSpectra260926319v2.Helpers.ModelTheoryZF
public import Toolkit.Foundations.SetTheory.BooleanNames
public import Toolkit.Foundations.SetTheory.BooleanValuedTruth
public import Toolkit.Foundations.SetTheory.MembershipDefinability

/-!
# Truth in the quotients of the Boolean-valued universe

Every formula of set theory has a value in B at each assignment of names. Let U be an ultrafilter on
B and let N be a set of names. The names in N modulo the equalities with value in U form a structure
for the language of set theory. If N contains a witness of each existential formula with parameters
in N, then a formula holds in this structure if and only if its value belongs to U. By the maximum
principle this applies to the set of all names. A suitable countable set N gives a countable
structure with the same theory. -/

@[expose] public section

open Set FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Papers.DixmierSpectra260926319v2.ModelTheory

namespace Toolkit.Foundations.SetTheory

universe u

open BooleanValuedTruth (BooleanUltrafilter)

namespace BooleanName

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- The variable of a term; the language has no function symbols. -/
def termIndex {n : ℕ} : MembershipLanguage.Term (Empty ⊕ Fin n) → Fin n
  | .var (.inr i) => i
  | .var (.inl e) => nomatch e
  | .func f _ => nomatch f

/-- The value of an atomic formula. -/
def relV {n : ℕ} (v : Fin n → BooleanName B) : ∀ l : ℕ, MembershipLanguage.Relations l →
    (Fin l → MembershipLanguage.Term (Empty ⊕ Fin n)) → B
  | 2, _, ts => memV (v (termIndex (ts 0))) (v (termIndex (ts 1)))
  | 0, R, _ => nomatch R
  | 1, R, _ => nomatch R
  | _ + 3, R, _ => nomatch R

/-- [The Boolean value of a formula at an assignment of names](goal). -/
def formulaV : ∀ {n : ℕ}, MembershipLanguage.BoundedFormula Empty n → (Fin n → BooleanName B) → B
  | _, .falsum, _ => ⊥
  | _, .equal s t, v => eqV (v (termIndex s)) (v (termIndex t))
  | _, .rel R ts, v => relV v _ R ts
  | _, .imp φ ψ, v => formulaV φ v ⇨ formulaV ψ v
  | _, .all φ, v => ⨅ a, formulaV φ (Fin.snoc v a)

/-- [The value of a formula respects the equality of names](goal). -/
theorem formulaV_congr {n : ℕ} (φ : MembershipLanguage.BoundedFormula Empty n)
    (v w : Fin n → BooleanName B) : (⨅ i, eqV (v i) (w i)) ⊓ formulaV φ v ≤ formulaV φ w := by
  induction φ with
  | falsum => exact inf_le_right
  | equal s t =>
    change (⨅ i, eqV (v i) (w i)) ⊓ eqV _ _ ≤ eqV _ _
    calc _ ≤ eqV (w (termIndex s)) (v (termIndex s)) ⊓
          (eqV (v (termIndex s)) (v (termIndex t)) ⊓ eqV (v (termIndex t)) (w (termIndex t))) :=
          le_inf (inf_le_left.trans ((iInf_le _ (termIndex s)).trans (eqV_comm _ _).le))
            (le_inf inf_le_right (inf_le_left.trans (iInf_le _ (termIndex t))))
      _ ≤ _ := (inf_le_inf_left _ (eqV_trans _ _ _)).trans (eqV_trans _ _ _)
  | @rel n l R ts =>
    match l, R with
    | 2, _ =>
      change (⨅ i, eqV (v i) (w i)) ⊓ memV _ _ ≤ memV _ _
      calc _ ≤ eqV (v (termIndex (ts 1))) (w (termIndex (ts 1))) ⊓
            (eqV (v (termIndex (ts 0))) (w (termIndex (ts 0))) ⊓
              memV (v (termIndex (ts 0))) (v (termIndex (ts 1)))) :=
            le_inf (inf_le_left.trans (iInf_le _ (termIndex (ts 1))))
              (inf_le_inf_right _ (iInf_le _ (termIndex (ts 0))))
        _ ≤ _ := (inf_le_inf_left _ (eqV_inf_memV_le' _ _ _)).trans (eqV_inf_memV_le _ _ _)
    | 0, R => exact nomatch R
    | 1, R => exact nomatch R
    | _ + 3, R => exact nomatch R
  | imp φ ψ hφ hψ =>
    change (⨅ i, eqV (v i) (w i)) ⊓ (formulaV φ v ⇨ formulaV ψ v) ≤ formulaV φ w ⇨ formulaV ψ w
    rw [le_himp_iff]
    refine le_trans (le_inf (inf_le_left.trans inf_le_left) ?_) (hψ v w)
    refine (le_inf (inf_le_left.trans inf_le_right) (le_trans (le_inf ?_ inf_le_right)
      (hφ w v))).trans himp_inf_le
    exact inf_le_left.trans (inf_le_left.trans (iInf_mono fun i ↦ (eqV_comm _ _).le))
  | all φ hφ =>
    refine le_iInf fun a ↦ ?_
    refine le_trans (le_inf (le_iInf fun i ↦ ?_) (inf_le_right.trans (iInf_le _ a)))
      (hφ (Fin.snoc v a) (Fin.snoc w a))
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp only [Fin.snoc_last, eqV_refl, le_top]
    · simp only [Fin.snoc_castSucc]
      exact inf_le_left.trans (iInf_le _ i)

/-- [The value of a formula is an extensional function of the last variable](goal). -/
theorem extensional_formulaV {n : ℕ} (φ : MembershipLanguage.BoundedFormula Empty (n + 1))
    (v : Fin n → BooleanName B) : Extensional fun a ↦ formulaV φ (Fin.snoc v a) := fun a b ↦ by
  refine le_trans (inf_le_inf_right _ (le_iInf fun i ↦ ?_)) (formulaV_congr φ _ _)
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp only [Fin.snoc_last, le_refl]
  · simp only [Fin.snoc_castSucc, eqV_refl, le_top]

/-- [The value of a formula is an extensional function of the last but one variable](goal). -/
theorem extensional_formulaV' {n : ℕ} (φ : MembershipLanguage.BoundedFormula Empty (n + 2))
    (v : Fin n → BooleanName B) (c : BooleanName B) :
    Extensional fun a ↦ formulaV φ (Fin.snoc (Fin.snoc v a : Fin (n + 1) → _) c) := fun a b ↦ by
  refine le_trans (inf_le_inf_right _ (le_iInf fun i ↦ ?_)) (formulaV_congr φ _ _)
  refine Fin.lastCases ?_ (fun i ↦ Fin.lastCases ?_ (fun i ↦ ?_) i) i
  · simp only [Fin.snoc_last, eqV_refl, le_top]
  · simp only [Fin.snoc_castSucc, Fin.snoc_last, le_refl]
  · simp only [Fin.snoc_castSucc, eqV_refl, le_top]

/-- [The set N contains a witness with the maximal value for each formula with parameters in
N](goal). -/
def Witnessed (N : Set (BooleanName B)) : Prop :=
  ∀ {n : ℕ} (φ : MembershipLanguage.BoundedFormula Empty (n + 1)) (v : Fin n → BooleanName B),
    (∀ i, v i ∈ N) → ∃ a ∈ N, formulaV φ (Fin.snoc v a) = ⨆ a, formulaV φ (Fin.snoc v a)

/-- [The set of all names contains all witnesses](goal), by the maximum principle. -/
theorem witnessed_univ : Witnessed (univ : Set (BooleanName B)) := fun φ v _ ↦
  let ⟨m, hm⟩ := (extensional_formulaV φ v).exists_eq_iSup
  ⟨m, mem_univ m, hm⟩

end BooleanName

open BooleanName

namespace BooleanUltrafilterLemmas

variable {B : Type u} [CompleteBooleanAlgebra B] (U : BooleanUltrafilter B)

theorem inf_mem_iff {a b : B} : a ⊓ b ∈ U.carrier ↔ a ∈ U.carrier ∧ b ∈ U.carrier :=
  ⟨fun h ↦ ⟨U.upward inf_le_left h, U.upward inf_le_right h⟩, fun h ↦ U.inf_mem h.1 h.2⟩

theorem himp_mem_iff {a b : B} : a ⇨ b ∈ U.carrier ↔ (a ∈ U.carrier → b ∈ U.carrier) := by
  rw [himp_eq, U.sup_mem_iff, U.compl_mem_iff, or_comm, imp_iff_not_or]

/-- For [an extensional function](hyp:hf), [the supremum belongs to an ultrafilter if and only if
some value does](goal). -/
theorem iSup_mem_iff {f : BooleanName B → B} (hf : Extensional f) :
    (⨆ a, f a) ∈ U.carrier ↔ ∃ a, f a ∈ U.carrier := by
  refine ⟨fun h ↦ ?_, fun ⟨a, ha⟩ ↦ U.upward (le_iSup f a) ha⟩
  obtain ⟨m, hm⟩ := hf.exists_eq_iSup
  exact ⟨m, hm ▸ h⟩

/-- For [an extensional function](hyp:hf), [the infimum belongs to an ultrafilter if and only if all
values do](goal). -/
theorem iInf_mem_iff {f : BooleanName B → B} (hf : Extensional f) :
    (⨅ a, f a) ∈ U.carrier ↔ ∀ a, f a ∈ U.carrier := by
  have h := iSup_mem_iff U hf.compl
  rw [← compl_iInf, U.compl_mem_iff] at h
  simp only [U.compl_mem_iff] at h
  rw [← not_iff_not, h, not_forall]

end BooleanUltrafilterLemmas

section Quotient

variable {B : Type u} [CompleteBooleanAlgebra B] (U : BooleanUltrafilter B)
  (N : Set (BooleanName B))

/-- [Equality of the names in N modulo the ultrafilter U](goal). -/
def nameSetoid : Setoid N where
  r a b := eqV a.1 b.1 ∈ U.carrier
  iseqv :=
    { refl := fun a ↦ by rw [eqV_refl]; exact U.top_mem
      symm := fun {a b} h ↦ by rwa [eqV_comm]
      trans := fun {a b c} h h' ↦ U.upward (eqV_trans a.1 b.1 c.1) (U.inf_mem h h') }

/-- [The structure of the names in N modulo the ultrafilter U](goal). -/
def nameModel : MembershipModel.{u + 1} where
  Carrier := Quotient (nameSetoid U N)
  mem := Quotient.lift₂ (fun a b ↦ memV a.1 b.1 ∈ U.carrier) fun _ _ _ _ ha hb ↦ propext
    ⟨fun h ↦ U.upward (eqV_inf_memV_le _ _ _)
      (U.inf_mem hb (U.upward (eqV_inf_memV_le' _ _ _) (U.inf_mem ha h))),
    fun h ↦ U.upward (eqV_inf_memV_le _ _ _) (U.inf_mem ((nameSetoid U N).symm hb)
      (U.upward (eqV_inf_memV_le' _ _ _) (U.inf_mem ((nameSetoid U N).symm ha) h)))⟩

variable {N}

/-- [The class of a name](goal). -/
def nameClass (a : N) : (nameModel U N).Carrier := Quotient.mk (nameSetoid U N) a

theorem nameClass_surjective : Function.Surjective (nameClass U : N → _) := Quotient.mk_surjective

theorem nameClass_eq_iff {a b : N} : nameClass U a = nameClass U b ↔ eqV a.1 b.1 ∈ U.carrier :=
  Quotient.eq (r := nameSetoid U N)

theorem mem_nameClass_iff {a b : N} :
    (nameModel U N).mem (nameClass U a) (nameClass U b) ↔ memV a.1 b.1 ∈ U.carrier := Iff.rfl

/-- The value of a term in the structure is [the class of its variable](goal). -/
theorem realize_termIndex (M : MembershipModel) {n : ℕ}
    (t : MembershipLanguage.Term (Empty ⊕ Fin n)) (e : Empty → M.Carrier) (v : Fin n → M.Carrier) :
    t.realize (Sum.elim e v) = v (termIndex t) := by
  cases t with
  | var x =>
    cases x with
    | inl e => exact nomatch e
    | inr i => rfl
  | func f _ => exact nomatch f

/-- **Truth**: suppose that [N contains the witnesses of its formulas](hyp:hN). [A formula holds in
the structure given by N and U if and only if its value belongs to U](goal). -/
theorem realizesBounded_nameModel_iff (hN : Witnessed N) {n : ℕ}
    (φ : MembershipLanguage.BoundedFormula Empty n) (v : Fin n → N) :
    (nameModel U N).realizesBounded φ (fun i ↦ nameClass U (v i)) ↔
      formulaV φ (fun i ↦ (v i).1) ∈ U.carrier := by
  induction φ with
  | falsum => exact ⟨fun h ↦ h.elim, fun h ↦ (U.bot_not_mem h).elim⟩
  | equal s t =>
    change s.realize _ = t.realize _ ↔ _
    rw [realize_termIndex (nameModel U N), realize_termIndex (nameModel U N)]
    exact nameClass_eq_iff U
  | @rel n l R ts =>
    match l, R with
    | 2, _ =>
      change (nameModel U N).mem ((ts 0).realize _) ((ts 1).realize _) ↔ _
      rw [realize_termIndex (nameModel U N), realize_termIndex (nameModel U N)]
      exact Iff.rfl
    | 0, R => exact nomatch R
    | 1, R => exact nomatch R
    | _ + 3, R => exact nomatch R
  | imp φ ψ hφ hψ =>
    change ((nameModel U N).realizesBounded φ _ → (nameModel U N).realizesBounded ψ _) ↔
      formulaV φ _ ⇨ formulaV ψ _ ∈ U.carrier
    rw [hφ, hψ, BooleanUltrafilterLemmas.himp_mem_iff]
  | @all n φ hφ =>
    have hcoe (a : N) : (fun i ↦ ((Fin.snoc v a : Fin (n + 1) → N) i).1) =
        (Fin.snoc (fun i ↦ (v i).1) a.1 : Fin (n + 1) → BooleanName B) := by
      funext i
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    have hcls (a : N) : (fun i ↦ nameClass U ((Fin.snoc v a : Fin (n + 1) → N) i)) =
        (Fin.snoc (fun i ↦ nameClass U (v i)) (nameClass U a) :
          Fin (n + 1) → (nameModel U N).Carrier) := by
      funext i
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    have h1 : (nameModel U N).realizesBounded φ.all (fun i ↦ nameClass U (v i)) ↔
        ∀ a : N, formulaV φ (Fin.snoc (fun i ↦ (v i).1) a.1) ∈ U.carrier := by
      change (∀ x : (nameModel U N).Carrier, (nameModel U N).realizesBounded φ _) ↔ _
      rw [(nameClass_surjective U).forall]
      refine forall_congr' fun a ↦ ?_
      rw [← hcls, hφ, hcoe]
    rw [h1]
    change _ ↔ (⨅ a, formulaV φ (Fin.snoc (fun i ↦ (v i).1) a)) ∈ U.carrier
    refine ⟨fun h ↦ ?_, fun h a ↦ U.upward (iInf_le _ a.1) h⟩
    obtain ⟨a, ha, ha'⟩ := hN φ.not (fun i ↦ (v i).1) fun i ↦ (v i).2
    have h2 (a : BooleanName B) : formulaV φ.not (Fin.snoc (fun i ↦ (v i).1) a) =
        (formulaV φ (Fin.snoc (fun i ↦ (v i).1) a))ᶜ := himp_bot _
    simp only [h2, ← compl_iInf, compl_inj_iff] at ha'
    exact ha' ▸ h ⟨a, ha⟩

/-- [The structure of a set of names that contains the witnesses of its formulas](hyp:hN) [is an
elementary substructure of the structure of all names](goal). -/
def nameModelEmbedding (hN : Witnessed N) : (nameModel U N).Carrier ↪ₑ[MembershipLanguage]
    (nameModel U (univ : Set (BooleanName B))).Carrier where
  toFun := Quotient.lift (fun a : N ↦ nameClass U (⟨a.1, mem_univ _⟩ : (univ : Set _)))
    fun _ _ h ↦ (nameClass_eq_iff U).2 h
  map_formula' {n} φ x := by
    choose v hv using fun i ↦ nameClass_surjective U (x i)
    obtain rfl : (fun i ↦ nameClass U (v i)) = x := funext hv
    rw [← MembershipDefinability.realizesBounded_toBounded (M := nameModel U N),
      ← MembershipDefinability.realizesBounded_toBounded (M := nameModel U univ),
      realizesBounded_nameModel_iff U hN]
    exact realizesBounded_nameModel_iff U witnessed_univ _
      fun i ↦ (⟨(v i).1, mem_univ _⟩ : (univ : Set _))

end Quotient

end Toolkit.Foundations.SetTheory
