module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeArithmeticOnOmega
import Mathlib.Tactic.FinCases

/-!
# Membership formulas for arithmetic operations and number binders

Numerals and graph codes are free set parameters. The syntactic
binders introduced here restrict their quantified variables to the
designated omega.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics

universe u v w

abbrev MemFormula (α : Type w) := MembershipLanguage.Formula α

variable {α : Type w} {ρ : Type v}

def memAt (a b : α) : MemFormula α :=
  membershipSymbol.formula₂ (.var a) (.var b)

def equalAt (a b : α) : MemFormula α :=
  FirstOrder.Language.Term.equal (.var a) (.var b)

noncomputable def orderedPairAt (a b entry : α) : MemFormula α :=
  NameFormula.kuratowskiPair.relabel ![a, b, entry]

@[simp] theorem memAt_realizes (M : MembershipModel.{u}) (v : α → M.Carrier) (a b : α) :
    (memAt a b).Realize v ↔ M.mem (v a) (v b) := Iff.rfl

@[simp] theorem equalAt_realizes (M : MembershipModel.{u}) (v : α → M.Carrier) (a b : α) :
    (equalAt a b).Realize v ↔ v a = v b := Iff.rfl

@[simp] theorem orderedPairAt_realizes (M : MembershipModel.{u}) (v : α → M.Carrier)
    (a b entry : α) :
    (orderedPairAt a b entry).Realize v ↔ IsKuratowskiPair M (v a) (v b) (v entry) := by
  rw [orderedPairAt, FirstOrder.Language.Formula.realize_relabel]
  have h : v ∘ ![a, b, entry] = ![v a, v b, v entry] := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  exact NameFormula.kuratowskiPair_realizes M (v a) (v b) (v entry)

noncomputable def unaryGraphAt (graph input output : α) : MemFormula α :=
  FirstOrder.Language.Formula.iExs (Fin 1)
    (memAt (.inr 0) (.inl graph) ⊓ orderedPairAt (.inl input) (.inl output) (.inr 0))

noncomputable def binaryGraphAt (graph left right output : α) : MemFormula α :=
  FirstOrder.Language.Formula.iExs (Fin 2)
    (memAt (.inr 1) (.inl graph) ⊓
      (orderedPairAt (.inl left) (.inl right) (.inr 0) ⊓
        orderedPairAt (.inr 0) (.inl output) (.inr 1)))

@[simp] theorem unaryGraphAt_realizes (M : MembershipModel.{u}) (v : α → M.Carrier)
    (graph input output : α) :
    (unaryGraphAt graph input output).Realize v ↔ ReadsUnaryNumberGraph M (v graph) (v input) (v output) := by
  simp only [unaryGraphAt, FirstOrder.Language.Formula.realize_iExs,
    FirstOrder.Language.Formula.realize_inf, memAt_realizes, orderedPairAt_realizes,
    Sum.elim_inl, Sum.elim_inr, ReadsUnaryNumberGraph]
  constructor
  · rintro ⟨entries, he, hp⟩
    exact ⟨entries 0, he, hp⟩
  · rintro ⟨entry, he, hp⟩
    exact ⟨fun _ => entry, he, hp⟩

@[simp] theorem binaryGraphAt_realizes (M : MembershipModel.{u}) (v : α → M.Carrier)
    (graph left right output : α) :
    (binaryGraphAt graph left right output).Realize v ↔
      ReadsBinaryNumberGraph M (v graph) (v left) (v right) (v output) := by
  simp only [binaryGraphAt, FirstOrder.Language.Formula.realize_iExs,
    FirstOrder.Language.Formula.realize_inf, memAt_realizes, orderedPairAt_realizes,
    Sum.elim_inl, Sum.elim_inr, ReadsBinaryNumberGraph]
  constructor
  · rintro ⟨entries, he, ha, hp⟩
    exact ⟨entries 0, entries 1, he, ha, hp⟩
  · rintro ⟨argument, entry, he, ha, hp⟩
    exact ⟨![argument, entry], he, ha, hp⟩

theorem finiteConjunction_realizes {ι : Type*} [Finite ι] (M : MembershipModel.{u})
    (v : α → M.Carrier) (forms : ι → MemFormula α) :
    (FirstOrder.Language.Formula.iInf forms).Realize v ↔ ∀ i, (forms i).Realize v := by
  exact FirstOrder.Language.BoundedFormula.realize_iInf

/-- Existential number quantifiers expressed using membership in omega. -/
noncomputable def existsNumbers {k : ℕ} (omega : α) (body : MemFormula (α ⊕ Fin k)) :
    MemFormula α :=
  FirstOrder.Language.Formula.iExs (Fin k)
    (FirstOrder.Language.Formula.iInf (fun i : Fin k => memAt (.inr i) (.inl omega)) ⊓ body)

theorem existsNumbers_realizes {M : MembershipModel.{u}} (N : StandardOmega M) {k : ℕ}
    (v : α → M.Carrier) {omega : α} (hOmega : v omega = N.omega)
    (body : MemFormula (α ⊕ Fin k)) :
    (existsNumbers omega body).Realize v ↔
      ∃ ns : Fin k → ℕ, body.Realize (Sum.elim v (N.numeral ∘ ns)) := by
  simp only [existsNumbers, FirstOrder.Language.Formula.realize_iExs,
    FirstOrder.Language.Formula.realize_inf, finiteConjunction_realizes M,
    memAt_realizes M, Sum.elim_inl, Sum.elim_inr, hOmega]
  constructor
  · rintro ⟨values, hValues, hBody⟩
    let ns (i : Fin k) := N.numberEquiv.symm ⟨values i, hValues i⟩
    have hExact : N.numeral ∘ ns = values := by
      funext i
      exact congrArg Subtype.val (N.numberEquiv.apply_symm_apply ⟨values i, hValues i⟩)
    refine ⟨ns, ?_⟩
    rw [hExact]
    exact hBody
  · rintro ⟨ns, h⟩
    exact ⟨N.numeral ∘ ns, fun i => N.numeral_mem (ns i), h⟩

/-- Universal quantification over one member of omega. -/
noncomputable def forallNumber (omega : α) (body : MemFormula (α ⊕ Fin 1)) : MemFormula α :=
  FirstOrder.Language.Formula.iAlls (Fin 1) ((memAt (.inr 0) (.inl omega)).imp body)

theorem forallNumber_realizes {M : MembershipModel.{u}} (N : StandardOmega M)
    (v : α → M.Carrier) {omega : α} (hOmega : v omega = N.omega)
    (body : MemFormula (α ⊕ Fin 1)) :
    (forallNumber omega body).Realize v ↔
      ∀ n : ℕ, body.Realize (Sum.elim v (fun _ : Fin 1 => N.numeral n)) := by
  simp only [forallNumber, FirstOrder.Language.Formula.realize_iAlls,
    FirstOrder.Language.Formula.realize_imp, memAt_realizes M, Sum.elim_inl, Sum.elim_inr, hOmega]
  constructor
  · intro h n
    exact h (fun _ => N.numeral n) (N.numeral_mem n)
  · intro h values hMem
    obtain ⟨n, hn⟩ := N.covers_omega (values 0) hMem
    have he : values = fun _ : Fin 1 => N.numeral n := by
      funext i
      rw [Subsingleton.elim i 0]
      exact hn.symm
    rw [he]
    exact h n

/-- Parameters are omega and the numeral or graph of each function symbol. -/
inductive ArithmeticParameter (ρ : Type v) where
  | omega
  | symbol {arity : ℕ} (f : FunctionSymbol ρ arity)

variable {carrier : Set ZFSet.{u}}

noncomputable def setArithmeticParameters (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) {reals : ρ → ℕ → ℕ}
    (graphs : ContainsArithmeticGraphs carrier reals) : ArithmeticParameter ρ → carrier
  | .omega => (standardOmegaOfTransitive carrier hTrans hOmega).omega
  | .symbol f =>
      match f with
      | .numeral k => (standardOmegaOfTransitive carrier hTrans hOmega).numeral k
      | .unary op hop => ⟨unarySetGraph op, graphs.unary_mem op hop⟩
      | .binary op hop => ⟨binarySetGraph op, graphs.binary_mem op hop⟩
      | .read r => ⟨unarySetGraph (reals r), graphs.real_mem r⟩

noncomputable def symbolValueFormula {arity : ℕ} (f : FunctionSymbol ρ arity)
    (parameter : α) (args : Fin arity → α) (out : α) : MemFormula α :=
  match f, args with
  | .numeral _, _ => equalAt parameter out
  | .unary _ _, xs => unaryGraphAt parameter (xs 0) out
  | .binary _ _, xs => binaryGraphAt parameter (xs 0) (xs 1) out
  | .read _, xs => unaryGraphAt parameter (xs 0) out

theorem symbolValueFormula_realizes (hTrans : IsTransitiveCarrier carrier)
    (hOmega : ZFSet.omega.{u} ∈ carrier) {reals : ρ → ℕ → ℕ}
    (graphs : ContainsArithmeticGraphs carrier reals) {arity : ℕ}
    (f : FunctionSymbol ρ arity) (v : α → carrier) (parameter : α) (args : Fin arity → α) (out : α)
    (ns : Fin arity → ℕ) (result : ℕ)
    (hParam : v parameter = setArithmeticParameters hTrans hOmega graphs (.symbol f))
    (hArgs : ∀ i, v (args i) = (standardOmegaOfTransitive carrier hTrans hOmega).numeral (ns i))
    (hOut : v out = (standardOmegaOfTransitive carrier hTrans hOmega).numeral result) :
    letI : MembershipLanguage.Structure carrier := (setMembershipModel carrier).instMembershipLanguageStructure
    (symbolValueFormula f parameter args out).Realize v ↔ (natStructure reals).funMap f ns = result := by
  letI : MembershipLanguage.Structure carrier := (setMembershipModel carrier).instMembershipLanguageStructure
  refine Iff.trans ?_ (readsArithmeticSymbol_iff hTrans hOmega graphs f ns result)
  cases f with
  | numeral k =>
      change (equalAt parameter out).Realize v ↔ _
      refine (equalAt_realizes (setMembershipModel carrier) v parameter out).trans ?_
      simp only [hParam, hOut, ReadsArithmeticSymbol, setArithmeticParameters]
  | unary op hop =>
      change (unaryGraphAt parameter (args 0) out).Realize v ↔ _
      refine (unaryGraphAt_realizes (setMembershipModel carrier) v parameter (args 0) out).trans ?_
      simp only [hParam, hArgs 0, hOut, ReadsArithmeticSymbol, setArithmeticParameters]
  | binary op hop =>
      change (binaryGraphAt parameter (args 0) (args 1) out).Realize v ↔ _
      refine (binaryGraphAt_realizes (setMembershipModel carrier) v parameter
        (args 0) (args 1) out).trans ?_
      simp only [hParam, hArgs 0, hArgs 1, hOut, ReadsArithmeticSymbol, setArithmeticParameters]
  | read r =>
      change (unaryGraphAt parameter (args 0) out).Realize v ↔ _
      refine (unaryGraphAt_realizes (setMembershipModel carrier) v parameter (args 0) out).trans ?_
      simp only [hParam, hArgs 0, hOut, ReadsArithmeticSymbol, setArithmeticParameters]

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
