module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalGraphTerm

/-!
# Decoding algebraic term evaluations

An equivalence of the represented carrier with an ambient type transports
evaluation when every represented operation lookup has the exact decoded
value. The lookup hypotheses also account for membership of raw outputs.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.InternalGraphTerm

open ModelTheory

/-- Ordinary recursive evaluation of the same finite term in ambient operations. -/
def ambientEval {ι κ ρ σ A : Type*}
    (variableValues : ι → A) (constants : κ → A)
    (unaryOp : ρ → A → A) (binaryOp : σ → A → A → A) :
    InternalGraphTerm ι κ ρ σ → A
  | .var i => variableValues i
  | .const c => constants c
  | .unary u t => unaryOp u (ambientEval variableValues constants unaryOp binaryOp t)
  | .binary b t s =>
    binaryOp b (ambientEval variableValues constants unaryOp binaryOp t)
      (ambientEval variableValues constants unaryOp binaryOp s)

/-- A raw term value is exactly a carrier member decoding to the ambient evaluation. -/
theorem evaluates_iff_exists_decoded_eq
    (M : MembershipModel) {carrier : M.Carrier} {ι κ ρ σ A : Type*}
    (decode : {x : M.Carrier // M.mem x carrier} ≃ A) (variableValues : ι → {x : M.Carrier // M.mem x carrier})
    (constants : κ → {x : M.Carrier // M.mem x carrier})
    (unaries : ρ → M.Carrier) (binaries : σ → M.Carrier)
    (unaryOp : ρ → A → A) (binaryOp : σ → A → A → A)
    (hUnary : ∀ (u : ρ) (x : {x : M.Carrier // M.mem x carrier}) (value : M.Carrier),
      InternalFunctionValue M (unaries u) x.val value ↔
        ∃ h : M.mem value carrier, decode ⟨value, h⟩ = unaryOp u (decode x))
    (hBinary : ∀ (b : σ) (x y : {x : M.Carrier // M.mem x carrier}) (value : M.Carrier),
      InternalBinaryOperationValue M (binaries b) x.val y.val value ↔
        ∃ h : M.mem value carrier, decode ⟨value, h⟩ = binaryOp b (decode x) (decode y))
    (t : InternalGraphTerm ι κ ρ σ) (value : M.Carrier) :
    t.Evaluates M (Subtype.val ∘ variableValues) (Subtype.val ∘ constants) unaries binaries value ↔
      ∃ h : M.mem value carrier, decode ⟨value, h⟩ =
        ambientEval (decode ∘ variableValues) (decode ∘ constants) unaryOp binaryOp t := by
  induction t generalizing value with
  | var i =>
    simp only [Evaluates, ambientEval, Function.comp_apply]
    constructor
    · intro hv
      subst value
      exact ⟨(variableValues i).property, rfl⟩
    · rintro ⟨_, h⟩
      exact congrArg (fun x : {x : M.Carrier // M.mem x carrier} ↦ x.val) (decode.injective h)
  | const c =>
    simp only [Evaluates, ambientEval, Function.comp_apply]
    constructor
    · intro hv
      subst value
      exact ⟨(constants c).property, rfl⟩
    · rintro ⟨_, h⟩
      exact congrArg (fun x : {x : M.Carrier // M.mem x carrier} ↦ x.val) (decode.injective h)
  | unary u t ih =>
    simp only [Evaluates, ambientEval]
    constructor
    · rintro ⟨x, hx, hLookup⟩
      obtain ⟨hxMem, hxEq⟩ := (ih x).mp hx
      obtain ⟨hv, hvEq⟩ := (hUnary u ⟨x, hxMem⟩ value).mp hLookup
      exact ⟨hv, hvEq.trans (congrArg (unaryOp u) hxEq)⟩
    · rintro ⟨hv, hvEq⟩
      let x :=
        decode.symm (ambientEval (decode ∘ variableValues) (decode ∘ constants) unaryOp binaryOp t)
      have hxEq : decode x =
          ambientEval (decode ∘ variableValues) (decode ∘ constants) unaryOp binaryOp t :=
        decode.apply_symm_apply _
      exact ⟨x.val, (ih x.val).mpr ⟨x.property, hxEq⟩,
        (hUnary u x value).mpr ⟨hv, hvEq.trans (congrArg (unaryOp u) hxEq.symm)⟩⟩
  | binary b t s ihT ihS =>
    simp only [Evaluates, ambientEval]
    constructor
    · rintro ⟨x, y, hx, hy, hLookup⟩
      obtain ⟨hxMem, hxEq⟩ := (ihT x).mp hx
      obtain ⟨hyMem, hyEq⟩ := (ihS y).mp hy
      obtain ⟨hv, hvEq⟩ := (hBinary b ⟨x, hxMem⟩ ⟨y, hyMem⟩ value).mp hLookup
      exact ⟨hv, hvEq.trans (congrArg₂ (binaryOp b) hxEq hyEq)⟩
    · rintro ⟨hv, hvEq⟩
      let x :=
        decode.symm (ambientEval (decode ∘ variableValues) (decode ∘ constants) unaryOp binaryOp t)
      let y :=
        decode.symm (ambientEval (decode ∘ variableValues) (decode ∘ constants) unaryOp binaryOp s)
      have hxEq : decode x =
          ambientEval (decode ∘ variableValues) (decode ∘ constants) unaryOp binaryOp t :=
        decode.apply_symm_apply _
      have hyEq : decode y =
          ambientEval (decode ∘ variableValues) (decode ∘ constants) unaryOp binaryOp s :=
        decode.apply_symm_apply _
      exact ⟨x.val, y.val, (ihT x.val).mpr ⟨x.property, hxEq⟩,
        (ihS y.val).mpr ⟨y.property, hyEq⟩,
        (hBinary b x y value).mpr ⟨hv, hvEq.trans (congrArg₂ (binaryOp b) hxEq.symm hyEq.symm)⟩⟩

/-- A common represented value is equivalent to equality of ambient evaluations. -/
theorem sameValue_iff_ambientEval_eq
    (M : MembershipModel) {carrier : M.Carrier} {ι κ ρ σ A : Type*}
    (decode : {x : M.Carrier // M.mem x carrier} ≃ A) (variableValues : ι → {x : M.Carrier // M.mem x carrier})
    (constants : κ → {x : M.Carrier // M.mem x carrier})
    (unaries : ρ → M.Carrier) (binaries : σ → M.Carrier)
    (unaryOp : ρ → A → A) (binaryOp : σ → A → A → A)
    (hUnary : ∀ (u : ρ) (x : {x : M.Carrier // M.mem x carrier}) (value : M.Carrier),
      InternalFunctionValue M (unaries u) x.val value ↔
        ∃ h : M.mem value carrier, decode ⟨value, h⟩ = unaryOp u (decode x))
    (hBinary : ∀ (b : σ) (x y : {x : M.Carrier // M.mem x carrier}) (value : M.Carrier),
      InternalBinaryOperationValue M (binaries b) x.val y.val value ↔
        ∃ h : M.mem value carrier, decode ⟨value, h⟩ = binaryOp b (decode x) (decode y))
    (left right : InternalGraphTerm ι κ ρ σ) :
    SameValue M (Subtype.val ∘ variableValues) (Subtype.val ∘ constants) unaries binaries left right ↔
      ambientEval (decode ∘ variableValues) (decode ∘ constants) unaryOp binaryOp left =
        ambientEval (decode ∘ variableValues) (decode ∘ constants) unaryOp binaryOp right := by
  have hEval (t : InternalGraphTerm ι κ ρ σ) (value : M.Carrier) :=
    evaluates_iff_exists_decoded_eq M decode variableValues constants unaries binaries
      unaryOp binaryOp hUnary hBinary t value
  constructor
  · rintro ⟨value, hLeft, hRight⟩
    obtain ⟨_, hLeftEq⟩ := (hEval left value).mp hLeft
    obtain ⟨_, hRightEq⟩ := (hEval right value).mp hRight
    exact hLeftEq.symm.trans hRightEq
  · intro hEq
    let value :=
      decode.symm (ambientEval (decode ∘ variableValues) (decode ∘ constants) unaryOp binaryOp left)
    have hValue : decode value =
        ambientEval (decode ∘ variableValues) (decode ∘ constants) unaryOp binaryOp left :=
      decode.apply_symm_apply _
    exact ⟨value.val, (hEval left value.val).mpr ⟨value.property, hValue⟩,
      (hEval right value.val).mpr ⟨value.property, hValue.trans hEq⟩⟩

/-- Quantification over represented variable assignments transports to all ambient assignments. -/
theorem forall_sameValue_iff_forall_ambientEval_eq
    (M : MembershipModel) {carrier : M.Carrier} {ι κ ρ σ A : Type*}
    (decode : {x : M.Carrier // M.mem x carrier} ≃ A)
    (constants : κ → {x : M.Carrier // M.mem x carrier})
    (unaries : ρ → M.Carrier) (binaries : σ → M.Carrier)
    (unaryOp : ρ → A → A) (binaryOp : σ → A → A → A)
    (hUnary : ∀ (u : ρ) (x : {x : M.Carrier // M.mem x carrier}) (value : M.Carrier),
      InternalFunctionValue M (unaries u) x.val value ↔
        ∃ h : M.mem value carrier, decode ⟨value, h⟩ = unaryOp u (decode x))
    (hBinary : ∀ (b : σ) (x y : {x : M.Carrier // M.mem x carrier}) (value : M.Carrier),
      InternalBinaryOperationValue M (binaries b) x.val y.val value ↔
        ∃ h : M.mem value carrier, decode ⟨value, h⟩ = binaryOp b (decode x) (decode y))
    (left right : InternalGraphTerm ι κ ρ σ) :
    (∀ values : ι → M.Carrier, (∀ i, M.mem (values i) carrier) →
      SameValue M values (Subtype.val ∘ constants) unaries binaries left right) ↔
      ∀ values : ι → A,
        ambientEval values (decode ∘ constants) unaryOp binaryOp left =
          ambientEval values (decode ∘ constants) unaryOp binaryOp right := by
  constructor
  · intro h values
    let codes := decode.symm ∘ values
    have hDecoded : decode ∘ codes = values := by
      funext i
      exact decode.apply_symm_apply (values i)
    have hEquation := (sameValue_iff_ambientEval_eq M decode codes constants unaries binaries
        unaryOp binaryOp hUnary hBinary left right).mp
      (h (Subtype.val ∘ codes) (fun i ↦ (codes i).property))
    simpa only [hDecoded] using hEquation
  · intro h values hValues
    let codes : ι → {x : M.Carrier // M.mem x carrier} := fun i ↦ ⟨values i, hValues i⟩
    exact (sameValue_iff_ambientEval_eq M decode codes constants unaries binaries
      unaryOp binaryOp hUnary hBinary left right).mpr (h (decode ∘ codes))

end Papers.DixmierSpectra260926319v2.Certificate.InternalGraphTerm
