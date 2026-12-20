module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalCHConsistency
import Mathlib.Tactic.FinCases

/-!
# The continuum hypothesis in the membership language

These formulas express the least inductive set and the power set relative
to the membership structure. Their interpretation uses the actual
first-order realization function on the model's carrier.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion

universe u

private abbrev F (α : Type*) := MembershipLanguage.Formula α

noncomputable def allOne {α : Type*}
    (body : (α → α ⊕ Unit) → (α ⊕ Unit) → MembershipLanguage.Formula (α ⊕ Unit)) : MembershipLanguage.Formula α :=
  Formula.iAlls Unit (body Sum.inl (Sum.inr ()))

noncomputable def exOne {α : Type*}
    (body : (α → α ⊕ Unit) → (α ⊕ Unit) → MembershipLanguage.Formula (α ⊕ Unit)) : MembershipLanguage.Formula α :=
  Formula.iExs Unit (body Sum.inl (Sum.inr ()))

theorem realize_allOne {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (body : (α → α ⊕ Unit) → (α ⊕ Unit) → MembershipLanguage.Formula (α ⊕ Unit)) :
    (allOne body).Realize v ↔
      ∀ x : M.Carrier, (body Sum.inl (Sum.inr ())).Realize (Sum.elim v (fun _ => x)) := by
  rw [allOne, Formula.realize_iAlls]
  refine ⟨fun h x => h (fun _ => x), fun h w => ?_⟩
  have hw : (fun _ : Unit => w ()) = w := funext fun i => by cases i; rfl
  simpa only [hw] using h (w ())

theorem realize_exOne {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (body : (α → α ⊕ Unit) → (α ⊕ Unit) → MembershipLanguage.Formula (α ⊕ Unit)) :
    (exOne body).Realize v ↔
      ∃ x : M.Carrier, (body Sum.inl (Sum.inr ())).Realize (Sum.elim v (fun _ => x)) := by
  rw [exOne, Formula.realize_iExs]
  refine ⟨?_, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩
  rintro ⟨w, hw⟩
  have hEq : (fun _ : Unit => w ()) = w := funext fun i => by cases i; rfl
  exact ⟨w (), by simpa only [hEq] using hw⟩

def memAt {α : Type*} (x y : α) : MembershipLanguage.Formula α :=
  membershipSymbol.formula₂ (Term.var x) (Term.var y)

private def eqAt {α : Type*} (x y : α) : F α :=
  (Term.var x).equal (Term.var y)

theorem realize_memAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (x y : α) : (memAt x y).Realize v ↔ M.mem (v x) (v y) := by
  simp only [memAt, Formula.realize_rel₂, Term.realize_var, MembershipModel.relMap_membership]

private theorem realize_eqAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (x y : α) : (eqAt x y).Realize v ↔ v x = v y := by
  simp only [eqAt, Formula.realize_equal, Term.realize_var]

private noncomputable def emptyAt {α : Type*} (a : α) : F α :=
  allOne fun i x => (memAt x (i a)).not

private theorem realize_emptyAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (a : α) : (emptyAt a).Realize v ↔ M.IsEmptySet (v a) := by
  simp only [emptyAt, realize_allOne M, Formula.realize_not, realize_memAt M,
    Sum.elim_inl, Sum.elim_inr, MembershipModel.IsEmptySet]

private noncomputable def subsetAt {α : Type*} (a b : α) : F α :=
  allOne fun i x => (memAt x (i a)).imp (memAt x (i b))

private theorem realize_subsetAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (a b : α) : (subsetAt a b).Realize v ↔ ∀ x, M.mem x (v a) → M.mem x (v b) := by
  simp only [subsetAt, realize_allOne M, Formula.realize_imp, realize_memAt M,
    Sum.elim_inl, Sum.elim_inr]

private noncomputable def successorAt {α : Type*} (a s : α) : F α :=
  allOne fun i x => (memAt x (i s)).iff (memAt x (i a) ⊔ eqAt x (i a))

private theorem realize_successorAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (a s : α) : (successorAt a s).Realize v ↔ M.IsSuccessor (v a) (v s) := by
  simp only [successorAt, realize_allOne M, Formula.realize_iff, Formula.realize_sup,
    realize_memAt M, realize_eqAt M, Sum.elim_inl, Sum.elim_inr, MembershipModel.IsSuccessor]

@[no_expose] noncomputable def inductiveAt {α : Type*} (a : α) : MembershipLanguage.Formula α :=
  (exOne fun i e => emptyAt e ⊓ memAt e (i a)) ⊓
    allOne fun i x => (memAt x (i a)).imp
      (exOne fun j s => successorAt (j x) s ⊓ memAt s (j (i a)))

theorem realize_inductiveAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (a : α) : (inductiveAt a).Realize v ↔ M.IsInductiveSet (v a) := by
  simp only [inductiveAt, realize_exOne M, realize_allOne M, Formula.realize_inf,
    Formula.realize_imp, realize_emptyAt M, realize_memAt M, realize_successorAt M,
    Sum.elim_inl, Sum.elim_inr, MembershipModel.IsInductiveSet]

/-- The formula saying that the designated set is least among inductive sets. -/
@[no_expose] noncomputable def internalOmegaFormula {α : Type*} (ω : α) :
    MembershipLanguage.Formula α :=
  inductiveAt ω ⊓ allOne fun i a => (inductiveAt a).imp (subsetAt (i ω) a)

/-- The formula realizes the internal least-inductive-set predicate. -/
theorem internalOmegaFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (ω : α) :
    (internalOmegaFormula ω).Realize v ↔ IsInternalOmega M (v ω) := by
  simp only [internalOmegaFormula, Formula.realize_inf, realize_inductiveAt M,
    realize_allOne M, Formula.realize_imp, realize_subsetAt M, Sum.elim_inl,
    Sum.elim_inr, IsInternalOmega]

/-- The formula saying that `p` consists of all the internal subsets of `a`. -/
@[no_expose] noncomputable def internalPowerSetFormula {α : Type*} (a p : α) :
    MembershipLanguage.Formula α :=
  allOne fun i x => (memAt x (i p)).iff (subsetAt x (i a))

/-- The formula realizes the internal power-set predicate. -/
theorem internalPowerSetFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (a p : α) :
    (internalPowerSetFormula a p).Realize v ↔ M.IsPowerSet (v a) (v p) := by
  simp only [internalPowerSetFormula, realize_allOne M, Formula.realize_iff,
    realize_memAt M, realize_subsetAt M, Sum.elim_inl, Sum.elim_inr, MembershipModel.IsPowerSet]

noncomputable def pairAt {α : Type*} (x y p : α) : MembershipLanguage.Formula α :=
  ForcingSemantics.NameFormula.kuratowskiPair.relabel ![x, y, p]

theorem realize_pairAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (x y p : α) : (pairAt x y p).Realize v ↔ M.IsKuratowskiPair (v x) (v y) (v p) := by
  rw [pairAt, Formula.realize_relabel]
  have h : v ∘ ![x, y, p] = ![v x, v y, v p] := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  exact ForcingSemantics.NameFormula.kuratowskiPair_realizes M (v x) (v y) (v p)

@[no_expose] noncomputable def valueAt {α : Type*} (g x y : α) : MembershipLanguage.Formula α :=
  exOne fun i p => memAt p (i g) ⊓ pairAt (i x) (i y) p

theorem realize_valueAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (g x y : α) :
    (valueAt g x y).Realize v ↔ InternalFunctionValue M (v g) (v x) (v y) := by
  simp only [valueAt, realize_exOne M, Formula.realize_inf, realize_memAt M,
    realize_pairAt M, Sum.elim_inl, Sum.elim_inr, InternalFunctionValue]

@[no_expose] noncomputable def functionAt {α : Type*} (a g : α) : MembershipLanguage.Formula α :=
  (allOne fun i p => (memAt p (i g)).imp
    (exOne fun j x => exOne fun k y =>
      memAt (k x) (k (j (i a))) ⊓ pairAt (k x) y (k (j p)))) ⊓
  ((allOne fun i x => (memAt x (i a)).imp
    (exOne fun j y => valueAt (j (i g)) (j x) y)) ⊓
  allOne fun i x => allOne fun j y => allOne fun k z =>
    (valueAt (k (j (i g))) (k (j x)) (k y)).imp
      ((valueAt (k (j (i g))) (k (j x)) z).imp (eqAt (k y) z)))

theorem realize_functionAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (a g : α) :
    (functionAt a g).Realize v ↔ IsFunctionGraphOn M (v a) (v g) := by
  simp only [functionAt, realize_allOne M, realize_exOne M, Formula.realize_inf,
    Formula.realize_imp, realize_memAt M, realize_eqAt M, realize_pairAt M,
    realize_valueAt M, Sum.elim_inl, Sum.elim_inr, InternalFunctionValue, IsFunctionGraphOn]
  constructor
  · rintro ⟨hShape, hTotal, hUnique⟩
    exact ⟨hShape, hTotal, fun x y z e f he hf hye hzf =>
      hUnique x y z ⟨e, he, hye⟩ ⟨f, hf, hzf⟩⟩
  · rintro ⟨hShape, hTotal, hUnique⟩
    refine ⟨hShape, hTotal, ?_⟩
    rintro x y z ⟨e, he, hye⟩ ⟨f, hf, hzf⟩
    exact hUnique x y z e f he hf hye hzf

private noncomputable def injectionAt {α : Type*} (a b g : α) : F α :=
  functionAt a g ⊓
  ((allOne fun i x => allOne fun j y =>
    (valueAt (j (i g)) (j x) y).imp (memAt y (j (i b)))) ⊓
  allOne fun i x => allOne fun j x' => allOne fun k y =>
    (valueAt (k (j (i g))) (k (j x)) y).imp
      ((valueAt (k (j (i g))) (k x') y).imp (eqAt (k (j x)) (k x'))))

private theorem realize_injectionAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (a b g : α) :
    (injectionAt a b g).Realize v ↔ IsInternalInjection M (v a) (v b) (v g) := by
  simp only [injectionAt, Formula.realize_inf, realize_functionAt M, realize_allOne M,
    realize_valueAt M, Formula.realize_imp, realize_memAt M, realize_eqAt M,
    Sum.elim_inl, Sum.elim_inr, IsInternalInjection]

@[no_expose] noncomputable def bijectionAt {α : Type*} (a b g : α) : MembershipLanguage.Formula α :=
  injectionAt a b g ⊓ allOne fun i y =>
    (memAt y (i b)).imp (exOne fun j x => valueAt (j (i g)) x (j y))

theorem realize_bijectionAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (a b g : α) :
    (bijectionAt a b g).Realize v ↔ IsInternalBijection M (v a) (v b) (v g) := by
  simp only [bijectionAt, Formula.realize_inf, realize_injectionAt M, realize_allOne M,
    Formula.realize_imp, realize_memAt M, realize_exOne M, realize_valueAt M,
    Sum.elim_inl, Sum.elim_inr, IsInternalBijection]

private noncomputable def ordinalAt {α : Type*} (a : α) : F α :=
  ForcingSemantics.NameRankFormula.membershipOrdinal.relabel ![a]

private theorem realize_ordinalAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (a : α) : (ordinalAt a).Realize v ↔ ForcingSemantics.IsMembershipOrdinal M (v a) := by
  rw [ordinalAt, Formula.realize_relabel]
  have h : v ∘ ![a] = ![v a] := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  exact ForcingSemantics.NameRankFormula.membershipOrdinal_realizes M (v a)

private noncomputable def omegaOneAt {α : Type*} (w a : α) : F α :=
  ordinalAt a ⊓
  ((exOne fun i f => injectionAt (i a) (i w) f).not ⊓
    allOne fun i b => (memAt b (i a)).imp
      (exOne fun j f => injectionAt (j b) (j (i w)) f))

private theorem realize_omegaOneAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (w a : α) : (omegaOneAt w a).Realize v ↔ IsInternalOmegaOne M (v w) (v a) := by
  simp only [omegaOneAt, Formula.realize_inf, realize_ordinalAt M, Formula.realize_not,
    realize_exOne M, realize_injectionAt M, realize_allOne M, Formula.realize_imp,
    realize_memAt M, Sum.elim_inl, Sum.elim_inr, IsInternalOmegaOne]

/-- The closed membership sentence saying that the internal continuum is `ℵ₁`. -/
@[no_expose] noncomputable def internalCHSentence : MembershipLanguage.Sentence :=
  exOne fun _ w => exOne fun i a => exOne fun j p => exOne fun k f =>
    internalOmegaFormula (k (j (i w))) ⊓
      (omegaOneAt (k (j (i w))) (k (j a)) ⊓
        (internalPowerSetFormula (k (j (i w))) (k p) ⊓ bijectionAt (k p) (k (j a)) f))

/-- The closed sentence realizes the internal continuum hypothesis used by
the semantic consistency result. -/
theorem internalCHSentence_realizes (M : ZFCModel) :
    zfcModelRealizes M internalCHSentence ↔ SatisfiesInternalCH M := by
  unfold zfcModelRealizes Sentence.Realize
  simp only [internalCHSentence, realize_exOne M.1, Formula.realize_inf,
    internalOmegaFormula_realizes M.1, realize_omegaOneAt M.1,
    internalPowerSetFormula_realizes M.1, realize_bijectionAt M.1,
    Sum.elim_inl, Sum.elim_inr, SatisfiesInternalCH]

/-- Gödel's published implication for models of ZFC, with CH given by the
exact closed membership sentence. -/
theorem satisfiability_internalCHSentence :
    Nonempty (ZFCModel.{u}) →
      Nonempty {M : ZFCModel.{u} // zfcModelRealizes M internalCHSentence} := by
  intro h
  obtain ⟨⟨M, hCH⟩⟩ := godel1939_relativeConsistency_CH h
  exact ⟨⟨M, (internalCHSentence_realizes M).mpr hCH⟩⟩
end Papers.DixmierSpectra260926319v2.Certificate
