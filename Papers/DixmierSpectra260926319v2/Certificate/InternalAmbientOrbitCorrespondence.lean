module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalUnitaryCarrier
public import Papers.DixmierSpectra260926319v2.Certificate.InternalPureStateInnerOrbit
public import Papers.DixmierSpectra260926319v2.Certificate.PureStateOrbitPublishedResults

/-!
# Decoding inverse conjugation of pure states

A faithful decoding of the algebra, the scalar values, and the two evaluation
graphs identifies represented inverse conjugation with the ambient unitary action.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Tricks.Analysis.Normed

/-- Every evaluation of the represented graph at an algebra code has exactly the indicated
decoded scalar value. -/
def DecodesInternalPureStateEvaluations (M : MembershipModel)
    {A : Type*} [CStarAlgebra A] {algebra scalars : M.Carrier}
    (decode : {x : M.Carrier // M.mem x algebra} ≃ A)
    (decodeScalar : {x : M.Carrier // M.mem x scalars} ≃ ℂ)
    (graph : M.Carrier) (F : WeakDual ℂ A) : Prop :=
  ∀ (a : {x : M.Carrier // M.mem x algebra}) (z : M.Carrier),
    InternalFunctionValue M graph a.val z ↔
      ∃ hz : M.mem z scalars, decodeScalar ⟨z, hz⟩ = F (decode a)

section

variable (M : MembershipModel) {A : Type*} [CStarAlgebra A]
    {algebra adjoint mul one unitaries scalars f g : M.Carrier}

variable (hCarrier : IsInternalUnitaryCarrier M algebra adjoint mul one unitaries)
    (decode : {x : M.Carrier // M.mem x algebra} ≃ A)
    (hOneMem : M.mem one algebra) (hOne : decode ⟨one, hOneMem⟩ = 1)
    (hAdjoint : ∀ u v : {x : M.Carrier // M.mem x algebra},
      InternalFunctionValue M adjoint u.val v.val ↔ decode v = star (decode u))
    (hMul : ∀ u v w : {x : M.Carrier // M.mem x algebra},
      InternalBinaryOperationValue M mul u.val v.val w.val ↔ decode w = decode u * decode v)
    (decodeScalar : {x : M.Carrier // M.mem x scalars} ≃ ℂ)

include hCarrier hOneMem hOne hAdjoint hMul

/-- With faithful decoding, represented inverse conjugation sends the source state to the
target state exactly when the ambient unitary action does. -/
theorem internalPureStateInverseConjugate_iff_unitary_orbit
    (F G : {φ : WeakDual ℂ A // IsPureState (A := A) φ})
    (hF : DecodesInternalPureStateEvaluations M decode decodeScalar f F.val)
    (hG : DecodesInternalPureStateEvaluations M decode decodeScalar g G.val) :
    letI : MulAction (unitary A) {φ : WeakDual ℂ A // IsPureState (A := A) φ} :=
      unitaryPureStateAction (A := A)
    IsInternalPureStateInverseConjugate M algebra unitaries adjoint mul f g ↔
      ∃ v : unitary A, v • F = G := by
  letI : MulAction (unitary A) {φ : WeakDual ℂ A // IsPureState (A := A) φ} :=
    unitaryPureStateAction (A := A)
  let unitaryDecode := internalUnitaryCarrierEquiv M hCarrier decode hOneMem hOne hAdjoint hMul
  have hUnitaryValue (u : {x : M.Carrier // M.mem x unitaries}) (hu : M.mem u.val algebra) :
      (unitaryDecode u : A) = decode ⟨u.val, hu⟩ := by
    rfl
  constructor
  · rintro ⟨u, uAdjoint, hu, huAlg, huAdjointAlg, hStarPair, hAt⟩
    let uCode : {x : M.Carrier // M.mem x algebra} := ⟨u, huAlg⟩
    let uAdjointCode : {x : M.Carrier // M.mem x algebra} := ⟨uAdjoint, huAdjointAlg⟩
    let v := unitaryDecode ⟨u, hu⟩
    have hv : (v : A) = decode uCode := hUnitaryValue ⟨u, hu⟩ huAlg
    have hStar : decode uAdjointCode = star (decode uCode) :=
      (hAdjoint uCode uAdjointCode).mp hStarPair
    have hEval (b : A) : (v • F).val b = G.val b := by
      let a := decode.symm b
      have ha : decode a = b := decode.apply_symm_apply b
      obtain ⟨intermediate, conjugated, z, hIntermediate, hConjugated, hFirst, hSecond,
        hTargetValue, hSourceValue⟩ := hAt a.val a.property
      let intermediateCode : {x : M.Carrier // M.mem x algebra} := ⟨intermediate, hIntermediate⟩
      let conjugatedCode : {x : M.Carrier // M.mem x algebra} := ⟨conjugated, hConjugated⟩
      have hFirstProduct : decode intermediateCode = decode uAdjointCode * decode a :=
        (hMul uAdjointCode a intermediateCode).mp hFirst
      have hProduct : decode conjugatedCode = star (v : A) * b * (v : A) := by
        calc
          decode conjugatedCode = decode intermediateCode * decode uCode :=
            (hMul intermediateCode uCode conjugatedCode).mp hSecond
          decode intermediateCode * decode uCode = star (v : A) * b * (v : A) := by
            rw [hFirstProduct, hStar, ← hv, ha]
      obtain ⟨hz, hTarget⟩ := (hG a z).mp hTargetValue
      obtain ⟨_, hSource⟩ := (hF conjugatedCode z).mp hSourceValue
      calc
        (v • F).val b = F.val (star (v : A) * b * (v : A)) :=
          unitaryPureStateAction_smul_eval v F b
        F.val (star (v : A) * b * (v : A)) = F.val (decode conjugatedCode) :=
          congrArg (fun x : A => F.val x) hProduct.symm
        F.val (decode conjugatedCode) = decodeScalar ⟨z, hz⟩ := hSource.symm
        decodeScalar ⟨z, hz⟩ = G.val (decode a) := hTarget
        G.val (decode a) = G.val b := congrArg (fun x : A => G.val x) ha
    exact ⟨v, Subtype.ext (WeakDual.toStrongDual.injective (ContinuousLinearMap.ext hEval))⟩
  · intro hOrbit
    obtain ⟨v, hv⟩ : ∃ v : unitary A, v • F = G := hOrbit
    let u := unitaryDecode.symm v
    have huAlg : M.mem u.val algebra := ((hCarrier u.val).mp u.property).1
    let uCode : {x : M.Carrier // M.mem x algebra} := ⟨u.val, huAlg⟩
    have hUnitary : decode uCode = (v : A) :=
      (hUnitaryValue u huAlg).symm.trans
        (congrArg (fun w : unitary A => (w : A)) (unitaryDecode.apply_symm_apply v))
    let uAdjoint := decode.symm (star (decode uCode))
    have hStar : decode uAdjoint = star (decode uCode) :=
      decode.apply_symm_apply (star (decode uCode))
    refine ⟨u.val, uAdjoint.val, u.property, huAlg, uAdjoint.property,
      (hAdjoint uCode uAdjoint).mpr hStar, ?_⟩
    intro a ha
    let aCode : {x : M.Carrier // M.mem x algebra} := ⟨a, ha⟩
    let intermediate := decode.symm (decode uAdjoint * decode aCode)
    let conjugated := decode.symm (decode intermediate * decode uCode)
    let z : {x : M.Carrier // M.mem x scalars} := decodeScalar.symm (G.val (decode aCode))
    have hIntermediate : decode intermediate = decode uAdjoint * decode aCode :=
      decode.apply_symm_apply (decode uAdjoint * decode aCode)
    have hConjugated : decode conjugated = decode intermediate * decode uCode :=
      decode.apply_symm_apply (decode intermediate * decode uCode)
    have hProduct : decode conjugated = star (v : A) * decode aCode * (v : A) := by
      rw [hConjugated, hIntermediate, hStar, hUnitary]
    have hValue : G.val (decode aCode) = F.val (star (v : A) * decode aCode * (v : A)) :=
      (congrArg (fun S : {φ : WeakDual ℂ A // IsPureState (A := A) φ} =>
        S.val (decode aCode)) hv.symm).trans
        (unitaryPureStateAction_smul_eval v F (decode aCode))
    have hz : decodeScalar z = G.val (decode aCode) :=
      decodeScalar.apply_symm_apply (G.val (decode aCode))
    have hzSource : decodeScalar z = F.val (decode conjugated) :=
      hz.trans (hValue.trans (congrArg (fun x : A => F.val x) hProduct).symm)
    exact ⟨intermediate.val, conjugated.val, z.val, intermediate.property, conjugated.property,
      (hMul uAdjoint aCode intermediate).mpr hIntermediate,
      (hMul intermediate uCode conjugated).mpr hConjugated,
      (hG aCode z.val).mpr ⟨z.property, hz⟩, (hF conjugated z.val).mpr ⟨z.property, hzSource⟩⟩

/-- Under the same faithful decoding, represented inverse conjugation corresponds
to GNS equivalence of the decoded source and target. -/
theorem internalPureStateInverseConjugate_iff_gnsEquivalent
    (F G : {φ : WeakDual ℂ A // IsPureState (A := A) φ})
    (hF : DecodesInternalPureStateEvaluations M decode decodeScalar f F.val)
    (hG : DecodesInternalPureStateEvaluations M decode decodeScalar g G.val) :
    IsInternalPureStateInverseConjugate M algebra unitaries adjoint mul f g ↔
      pureStateGNSEquivalent (A := A) F G := by
  letI : MulAction (unitary A) {φ : WeakDual ℂ A // IsPureState (A := A) φ} :=
    unitaryPureStateAction (A := A)
  have hOrbit : IsInternalPureStateInverseConjugate M algebra unitaries adjoint mul f g ↔
      ∃ v : unitary A, v • F = G :=
    internalPureStateInverseConjugate_iff_unitary_orbit
      (M := M) (A := A) (hCarrier := hCarrier) (decode := decode) (hOneMem := hOneMem)
      (hOne := hOne) (hAdjoint := hAdjoint) (hMul := hMul) (decodeScalar := decodeScalar)
      (F := F) (G := G) (hF := hF) (hG := hG)
  have hSymm : pureStateGNSEquivalent (A := A) G F ↔ pureStateGNSEquivalent (A := A) F G :=
    ⟨(pureStateGNSEquivalent_equivalence (A := A)).symm,
      (pureStateGNSEquivalent_equivalence (A := A)).symm⟩
  exact hOrbit.trans ((pureStateGNSEquivalent_iff_unitary_orbit (B := A) G F).symm.trans hSymm)

end

end Papers.DixmierSpectra260926319v2.Certificate
