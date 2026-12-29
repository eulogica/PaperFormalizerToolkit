module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalCHSyntax
public import Mathlib.ModelTheory.Skolem

/-!
# Elementary submodels of models of ZFC

The axioms of ZFC, including each instance of Separation and Replacement, are written as formulas in
the language of set theory. So a structure with an elementary embedding into a model of ZFC is a
model of ZFC. By the downward Löwenheim–Skolem theorem, each infinite structure has a countable
elementary substructure, which has a copy in every universe.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder FirstOrder.Language ModelTheory
open scoped Cardinal

universe u v

/-! ### The axioms of ZFC as formulas -/

/-- Equality of two variables. -/
def equalAt {α : Type*} (x y : α) : MembershipLanguage.Formula α :=
  (Term.var x).equal (Term.var y)

theorem realize_equalAt {α : Type*} (M : MembershipModel) (w : α → M.Carrier) (x y : α) :
    (equalAt x y).Realize w ↔ w x = w y := by
  simp only [equalAt, Formula.realize_equal, Term.realize_var]

/-- There is exactly one x with the given property. -/
noncomputable def exUnique {α : Type*} (body : (α → α ⊕ Unit) → (α ⊕ Unit) →
    MembershipLanguage.Formula (α ⊕ Unit)) : MembershipLanguage.Formula α :=
  exOne fun i y ↦ body i y ⊓
    allOne fun j z ↦ ((body i y).relabel fun a ↦ a.elim (fun b ↦ j (i b)) fun _ ↦ z).imp
      (equalAt z (j y))

theorem realize_exUnique {α : Type*} (M : MembershipModel) (w : α → M.Carrier)
    (body : (α → α ⊕ Unit) → (α ⊕ Unit) → MembershipLanguage.Formula (α ⊕ Unit)) :
    (exUnique body).Realize w ↔
      ∃! x : M.Carrier, (body Sum.inl (Sum.inr ())).Realize (Sum.elim w fun _ ↦ x) := by
  have h1 (x y : M.Carrier) :
      (Sum.elim (Sum.elim w fun _ : Unit ↦ x) fun _ : Unit ↦ y) ∘
        (fun a : α ⊕ Unit ↦ a.elim (fun b ↦ Sum.inl (Sum.inl b)) fun _ ↦ Sum.inr ()) =
      Sum.elim w fun _ ↦ y := by
    funext a
    cases a <;> rfl
  simp only [exUnique, realize_exOne M, Formula.realize_inf, realize_allOne M,
    Formula.realize_imp, realize_equalAt M, Formula.realize_relabel, h1, Sum.elim_inl, Sum.elim_inr,
    ExistsUnique]

/-- A bounded formula, evaluated at given variables. -/
def boundedAt {α : Type*} {n : ℕ} (ψ : MembershipLanguage.BoundedFormula Empty n) (t : Fin n → α) :
    MembershipLanguage.Formula α :=
  ψ.toFormula.relabel (Sum.elim Empty.elim t)

theorem realize_boundedAt {α : Type*} (M : MembershipModel) (w : α → M.Carrier) {n : ℕ}
    (ψ : MembershipLanguage.BoundedFormula Empty n) (t : Fin n → α) :
    (boundedAt ψ t).Realize w ↔ M.realizesBounded ψ (w ∘ t) := by
  rw [boundedAt, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  exact iff_of_eq (congrArg₂ (fun (e : Empty → M.Carrier) w ↦ ψ.Realize e w)
    (Subsingleton.elim _ _) rfl)

/-- The conjunction of the axioms of ZFC which aren't schemes, apart from Choice. -/
noncomputable def basicAxiomsSentence : MembershipLanguage.Sentence :=
  (allOne fun _ x ↦ allOne fun j y ↦
    (allOne fun k z ↦ (memAt z (k (j x))).iff (memAt z (k y))).imp (equalAt (j x) y)) ⊓
  ((exOne fun _ e ↦ allOne fun j x ↦ (memAt x (j e)).not) ⊓
  ((allOne fun _ x ↦ allOne fun j y ↦ exOne fun k p ↦ allOne fun l z ↦
    (memAt z (l p)).iff (equalAt z (l (k (j x))) ⊔ equalAt z (l (k y)))) ⊓
  ((allOne fun _ a ↦ exOne fun j b ↦ allOne fun k x ↦
    (memAt x (k b)).iff (exOne fun l y ↦ memAt y (l (k (j a))) ⊓ memAt (l x) y)) ⊓
  ((allOne fun _ a ↦ exOne fun j p ↦ internalPowerSetFormula (j a) p) ⊓
  ((exOne fun _ i ↦ inductiveAt i) ⊓
  (allOne fun _ a ↦ (exOne fun j x ↦ memAt x (j a)).imp
    (exOne fun j x ↦ memAt x (j a) ⊓
      allOne fun k y ↦ (memAt y (k x)).imp (memAt y (k (j a))).not)))))))

theorem realize_basicAxiomsSentence (M : MembershipModel) :
    Formula.Realize basicAxiomsSentence (default : Empty → M.Carrier) ↔
      (∀ x y : M.Carrier, (∀ z, M.mem z x ↔ M.mem z y) → x = y) ∧
      (∃ e, M.IsEmptySet e) ∧ (∀ x y, ∃ p, M.IsUnorderedPair x y p) ∧
      (∀ a, ∃ b, M.IsUnionSet a b) ∧ (∀ a, ∃ p, M.IsPowerSet a p) ∧ (∃ i, M.IsInductiveSet i) ∧
      ∀ a, (∃ x, M.mem x a) → ∃ x, M.mem x a ∧ ∀ y, M.mem y x → ¬ M.mem y a := by
  simp only [basicAxiomsSentence, Formula.realize_inf, realize_allOne M, realize_exOne M,
    Formula.realize_imp, Formula.realize_iff, Formula.realize_not, Formula.realize_sup,
    realize_memAt M, realize_equalAt M, internalPowerSetFormula_realizes M, realize_inductiveAt M,
    Sum.elim_inl, Sum.elim_inr, MembershipModel.IsEmptySet, MembershipModel.IsUnorderedPair,
    MembershipModel.IsUnionSet]

/-- The axiom of choice. -/
noncomputable def choiceSentence : MembershipLanguage.Sentence :=
  allOne fun _ F ↦
    (allOne fun j x ↦ (memAt x (j F)).imp (exOne fun k y ↦ memAt y (k x))).imp
      (exOne fun j c ↦
        (allOne fun k p ↦ (memAt p (k c)).imp (exOne fun l x ↦ exOne fun m y ↦
          memAt (m x) (m (l (k (j F)))) ⊓ (memAt y (m x) ⊓ pairAt (m x) y (m (l p))))) ⊓
        (allOne fun k x ↦ (memAt x (k (j F))).imp (exUnique fun l y ↦
          memAt y (l x) ⊓ (exOne fun m p ↦ memAt p (m (l (k c))) ⊓
            pairAt (m (l x)) (m y) p))))

theorem realize_choiceSentence (M : MembershipModel) :
    Formula.Realize choiceSentence (default : Empty → M.Carrier) ↔
      ∀ F, (∀ x, M.mem x F → ∃ y, M.mem y x) → ∃ c, M.IsChoiceFunctionFor F c := by
  simp only [choiceSentence, Formula.realize_inf, realize_allOne M, realize_exOne M,
    Formula.realize_imp, realize_memAt M, realize_pairAt M, realize_exUnique M,
    Sum.elim_inl, Sum.elim_inr, MembershipModel.IsChoiceFunctionFor]

/-- An instance of Separation, with its parameters as free variables. -/
noncomputable def separationFormula {n : ℕ}
    (ψ : MembershipLanguage.BoundedFormula Empty (n + 1)) : MembershipLanguage.Formula (Fin n) :=
  allOne fun i a ↦ exOne fun j b ↦ allOne fun k x ↦
    (memAt x (k b)).iff (memAt x (k (j a)) ⊓ boundedAt ψ (Fin.snoc (fun c ↦ k (j (i c))) x))

theorem realize_separationFormula (M : MembershipModel) {n : ℕ}
    (ψ : MembershipLanguage.BoundedFormula Empty (n + 1)) (p : Fin n → M.Carrier) :
    (separationFormula ψ).Realize p ↔ ∀ a, ∃ b, ∀ x, M.mem x b ↔
      M.mem x a ∧ M.realizesBounded ψ (Fin.snoc p x) := by
  have h1 (a b x : M.Carrier) :
      Sum.elim (Sum.elim (Sum.elim p fun _ : Unit ↦ a) fun _ : Unit ↦ b) (fun _ : Unit ↦ x) ∘
        (Fin.snoc (fun c ↦ Sum.inl (Sum.inl (Sum.inl c))) (Sum.inr ()) :
          Fin (n + 1) → ((Fin n ⊕ Unit) ⊕ Unit) ⊕ Unit) = Fin.snoc p x := by
    funext c
    refine Fin.lastCases ?_ (fun c ↦ ?_) c
    · simp only [Function.comp_apply, Fin.snoc_last, Sum.elim_inr]
    · simp only [Function.comp_apply, Fin.snoc_castSucc, Sum.elim_inl]
  simp only [separationFormula, Formula.realize_inf, realize_allOne M, realize_exOne M,
    Formula.realize_iff, realize_memAt M, realize_boundedAt M, h1, Sum.elim_inl, Sum.elim_inr]

/-- An instance of Replacement, with its parameters as free variables. -/
noncomputable def replacementFormula {n : ℕ}
    (ψ : MembershipLanguage.BoundedFormula Empty (n + 2)) : MembershipLanguage.Formula (Fin n) :=
  allOne fun i a ↦
    (allOne fun j x ↦ (memAt x (j a)).imp (exUnique fun k y ↦
      boundedAt ψ (Fin.snoc (Fin.snoc (fun c ↦ k (j (i c))) (k x) : Fin (n + 1) → _) y))).imp
    (exOne fun j b ↦ allOne fun k y ↦ (memAt y (k b)).iff (exOne fun l x ↦
      memAt x (l (k (j a))) ⊓
        boundedAt ψ (Fin.snoc (Fin.snoc (fun c ↦ l (k (j (i c)))) x : Fin (n + 1) → _) (l y))))

theorem realize_replacementFormula (M : MembershipModel) {n : ℕ}
    (ψ : MembershipLanguage.BoundedFormula Empty (n + 2)) (p : Fin n → M.Carrier) :
    (replacementFormula ψ).Realize p ↔ ∀ a, (∀ x, M.mem x a →
      ∃! y, M.realizesBounded ψ (Fin.snoc (Fin.snoc p x : Fin (n + 1) → M.Carrier) y)) →
        ∃ b, ∀ y, M.mem y b ↔ ∃ x, M.mem x a ∧
          M.realizesBounded ψ (Fin.snoc (Fin.snoc p x : Fin (n + 1) → M.Carrier) y) := by
  have h1 (a x y : M.Carrier) :
      Sum.elim (Sum.elim (Sum.elim p fun _ : Unit ↦ a) fun _ : Unit ↦ x) (fun _ : Unit ↦ y) ∘
        (Fin.snoc (Fin.snoc (fun c ↦ Sum.inl (Sum.inl (Sum.inl c))) (Sum.inl (Sum.inr ())) :
          Fin (n + 1) → ((Fin n ⊕ Unit) ⊕ Unit) ⊕ Unit) (Sum.inr ()) :
          Fin (n + 2) → ((Fin n ⊕ Unit) ⊕ Unit) ⊕ Unit) =
        Fin.snoc (Fin.snoc p x : Fin (n + 1) → M.Carrier) y := by
    funext c
    refine Fin.lastCases ?_ (fun c ↦ Fin.lastCases ?_ (fun c ↦ ?_) c) c
    · simp only [Function.comp_apply, Fin.snoc_last, Sum.elim_inr]
    · simp only [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_last, Sum.elim_inl, Sum.elim_inr]
    · simp only [Function.comp_apply, Fin.snoc_castSucc, Sum.elim_inl]
  have h2 (a b x y : M.Carrier) :
      Sum.elim (Sum.elim (Sum.elim (Sum.elim p fun _ : Unit ↦ a) fun _ : Unit ↦ b)
          fun _ : Unit ↦ y) (fun _ : Unit ↦ x) ∘
        (Fin.snoc (Fin.snoc (fun c ↦ Sum.inl (Sum.inl (Sum.inl (Sum.inl c)))) (Sum.inr ()) :
          Fin (n + 1) → (((Fin n ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) (Sum.inl (Sum.inr ())) :
          Fin (n + 2) → (((Fin n ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) =
        Fin.snoc (Fin.snoc p x : Fin (n + 1) → M.Carrier) y := by
    funext c
    refine Fin.lastCases ?_ (fun c ↦ Fin.lastCases ?_ (fun c ↦ ?_) c) c
    · simp only [Function.comp_apply, Fin.snoc_last, Sum.elim_inl, Sum.elim_inr]
    · simp only [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_last, Sum.elim_inr]
    · simp only [Function.comp_apply, Fin.snoc_castSucc, Sum.elim_inl]
  simp only [replacementFormula, Formula.realize_inf, realize_allOne M, realize_exOne M,
    Formula.realize_iff, Formula.realize_imp, realize_exUnique M, realize_memAt M,
    realize_boundedAt M, h1, h2, Sum.elim_inl, Sum.elim_inr]

/-! ### Transfer along elementary embeddings -/

/-- [A structure with an elementary embedding into a model of ZFC](hyp:f,hZ) [is a model of
ZFC](goal). The two structures can lie in different universes. -/
theorem satisfiesZFC_of_elementaryEmbedding {N : MembershipModel.{u}} {Z : MembershipModel.{v}}
    (f : N.Carrier ↪ₑ[MembershipLanguage] Z.Carrier) (hZ : Z.SatisfiesZFC) : N.SatisfiesZFC := by
  have hsent (φ : MembershipLanguage.Sentence) :
      Formula.Realize φ (default : Empty → Z.Carrier) →
        Formula.Realize φ (default : Empty → N.Carrier) := by
    intro h
    rw [← f.map_formula φ, Subsingleton.elim (f ∘ default) (default : Empty → Z.Carrier)]
    exact h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := (realize_basicAxiomsSentence N).mp
    (hsent _ ((realize_basicAxiomsSentence Z).mpr ⟨hZ.extensionality, hZ.empty_set, hZ.pairing,
      hZ.union, hZ.power_set, hZ.infinity, hZ.foundation⟩))
  refine ⟨h1, h2, h3, h4, h5, h6, fun ψ p ↦ ?_, fun ψ p ↦ ?_, h7,
    (realize_choiceSentence N).mp (hsent _ ((realize_choiceSentence Z).mpr hZ.choice))⟩
  · exact (realize_separationFormula N ψ p).mp ((f.map_formula _ p).mp
      ((realize_separationFormula Z ψ (f ∘ p)).mpr fun a ↦ hZ.separation ψ (f ∘ p) a))
  · exact (realize_replacementFormula N ψ p).mp ((f.map_formula _ p).mp
      ((realize_replacementFormula Z ψ (f ∘ p)).mpr fun a ↦ hZ.replacement ψ (f ∘ p) a))

/-- The continuum hypothesis is preserved by elementary embeddings. -/
theorem satisfiesInternalCH_of_elementaryEmbedding {N : ZFCModel.{u}} {Z : ZFCModel.{v}}
    (f : N.1.Carrier ↪ₑ[MembershipLanguage] Z.1.Carrier) (hZ : SatisfiesInternalCH Z) :
    SatisfiesInternalCH N := by
  rw [← internalCHSentence_realizes] at hZ ⊢
  unfold zfcModelRealizes Sentence.Realize at hZ ⊢
  rw [← f.map_formula internalCHSentence,
    Subsingleton.elim (f ∘ default) (default : Empty → Z.1.Carrier)]
  exact hZ

/-- The structure induced on a type by a map into the carrier of a structure. -/
def inducedModel (Z : MembershipModel.{v}) {C : Type u} (g : C → Z.Carrier) : MembershipModel.{u} :=
  ⟨C, fun x y ↦ Z.mem (g x) (g y)⟩

/-- **Löwenheim–Skolem**: [an infinite structure for the language of set theory](hyp:Z) [has an
elementary submodel with a countable carrier in any given universe](goal). -/
theorem exists_countable_elementaryEmbedding (Z : MembershipModel.{v}) [Infinite Z.Carrier] :
    ∃ N : MembershipModel.{u}, Countable N.Carrier ∧
      Nonempty (N.Carrier ↪ₑ[MembershipLanguage] Z.Carrier) := by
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
  obtain ⟨S, -, hS⟩ := exists_elementarySubstructure_card_eq MembershipLanguage
    (∅ : Set Z.Carrier) Cardinal.aleph0.{0} le_rfl (by simp) (by simpa using hL)
    (by simp)
  have hS' : #S = ℵ₀ := by simpa using hS
  obtain ⟨d⟩ := Cardinal.denumerable_iff.mpr hS'
  let e : ULift.{u} ℕ ≃ S := Equiv.ulift.trans (Denumerable.eqv S).symm
  let E : (inducedModel Z fun x ↦ (e x).1).Carrier ≃[MembershipLanguage] S :=
    { e with
      map_fun' := fun {n} k ↦ nomatch k
      map_rel' := by
        intro n r x
        match n, r with
        | 2, _ => exact Iff.rfl }
  exact ⟨inducedModel Z fun x ↦ (e x).1, inferInstanceAs (Countable (ULift.{u} ℕ)),
    ⟨S.subtype.comp E.toElementaryEmbedding⟩⟩

end Papers.DixmierSpectra260926319v2.Certificate
