module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalAmbientOrbitCorrespondence
public import Papers.DixmierSpectra260926319v2.Certificate.InternalPureStatePredicate

/-!
# Decoding open segments of represented states

The represented positive reals decode to strictly positive real coefficients.
The scalar operation hypotheses account for every result code of an operation
on the indicated inputs, including membership in the represented scalar carrier.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

section

variable (M : MembershipModel) {A : Type*} [CStarAlgebra A]
    {coordinates scalars positiveReals realAdd one scalarAdd scale : M.Carrier}

variable (decode : {x : M.Carrier // M.mem x coordinates} ≃ A)
    (decodeScalar : {x : M.Carrier // M.mem x scalars} ≃ ℂ)
    (decodePositive : {x : M.Carrier // M.mem x positiveReals} ≃ {r : ℝ // 0 < r})
    (hRealAddOne : ∀ r s : {x : M.Carrier // M.mem x positiveReals},
      InternalBinaryOperationValue M realAdd r.val s.val one ↔
        (decodePositive r).val + (decodePositive s).val = 1)
    (hScalarAdd : ∀ (x y : {x : M.Carrier // M.mem x scalars}) (z : M.Carrier),
      InternalBinaryOperationValue M scalarAdd x.val y.val z ↔
        ∃ hz : M.mem z scalars, decodeScalar ⟨z, hz⟩ = decodeScalar x + decodeScalar y)
    (hScale : ∀ (r : {x : M.Carrier // M.mem x positiveReals})
        (x : {x : M.Carrier // M.mem x scalars}) (z : M.Carrier),
      InternalBinaryOperationValue M scale r.val x.val z ↔
        ∃ hz : M.mem z scalars, decodeScalar ⟨z, hz⟩ = (decodePositive r).val • decodeScalar x)

include decode decodeScalar decodePositive hRealAddOne hScalarAdd hScale

/-- A represented strict convex decomposition gives, and is determined by, membership
of the decoded state in the open segment between the decoded endpoints. -/
theorem internalConvexDecomposition_iff_openSegment
    {left right state : M.Carrier} {L R F : WeakDual ℂ A}
    (hLeft : DecodesInternalPureStateEvaluations M decode decodeScalar left L)
    (hRight : DecodesInternalPureStateEvaluations M decode decodeScalar right R)
    (hState : DecodesInternalPureStateEvaluations M decode decodeScalar state F) :
    IsInternalConvexDecomposition M coordinates positiveReals realAdd one scalarAdd scale
      left right state ↔ F ∈ openSegment ℝ L R := by
  change IsInternalConvexDecomposition M coordinates positiveReals realAdd one scalarAdd scale
      left right state ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a • L + b • R = F
  constructor
  · rintro ⟨r, s, hr, hs, hAddOne, hAt⟩
    let rCode : {x : M.Carrier // M.mem x positiveReals} := ⟨r, hr⟩
    let sCode : {x : M.Carrier // M.mem x positiveReals} := ⟨s, hs⟩
    let α : ℝ := (decodePositive rCode).val
    let β : ℝ := (decodePositive sCode).val
    have hEval (a : A) : (α • L + β • R) a = F a := by
      let aCode := decode.symm a
      have ha : decode aCode = a := decode.apply_symm_apply a
      obtain ⟨u, v, z, ⟨x, hLeftValue, hLeftScale⟩, ⟨y, hRightValue, hRightScale⟩,
        hStateValue, hCombination⟩ := hAt aCode.val aCode.property
      obtain ⟨hx, hDecodedLeft⟩ := (hLeft aCode x).mp hLeftValue
      obtain ⟨hy, hDecodedRight⟩ := (hRight aCode y).mp hRightValue
      obtain ⟨hu, hDecodedU⟩ := (hScale rCode ⟨x, hx⟩ u).mp hLeftScale
      obtain ⟨hv, hDecodedV⟩ := (hScale sCode ⟨y, hy⟩ v).mp hRightScale
      obtain ⟨hz, hDecodedState⟩ := (hState aCode z).mp hStateValue
      obtain ⟨_, hDecodedSum⟩ := (hScalarAdd ⟨u, hu⟩ ⟨v, hv⟩ z).mp hCombination
      change α • L a + β • R a = F a
      calc
        α • L a + β • R a = α • L (decode aCode) + β • R (decode aCode) := by rw [ha]
        α • L (decode aCode) + β • R (decode aCode) =
            decodeScalar ⟨u, hu⟩ + decodeScalar ⟨v, hv⟩ := by
          rw [hDecodedU, hDecodedV, hDecodedLeft, hDecodedRight]
        decodeScalar ⟨u, hu⟩ + decodeScalar ⟨v, hv⟩ = decodeScalar ⟨z, hz⟩ := hDecodedSum.symm
        decodeScalar ⟨z, hz⟩ = F (decode aCode) := hDecodedState
        F (decode aCode) = F a := congrArg (fun b : A => F b) ha
    exact ⟨α, β, (decodePositive rCode).property, (decodePositive sCode).property,
      (hRealAddOne rCode sCode).mp hAddOne,
      WeakDual.toStrongDual.injective (ContinuousLinearMap.ext hEval)⟩
  · rintro ⟨r, s, hr, hs, hAddOne, hCombination⟩
    let rCode := decodePositive.symm ⟨r, hr⟩
    let sCode := decodePositive.symm ⟨s, hs⟩
    have hDecodedR : (decodePositive rCode).val = r :=
      congrArg Subtype.val (decodePositive.apply_symm_apply ⟨r, hr⟩)
    have hDecodedS : (decodePositive sCode).val = s :=
      congrArg Subtype.val (decodePositive.apply_symm_apply ⟨s, hs⟩)
    refine ⟨rCode.val, sCode.val, rCode.property, sCode.property,
      (hRealAddOne rCode sCode).mpr (by rw [hDecodedR, hDecodedS, hAddOne]), ?_⟩
    intro a ha
    let aCode : {x : M.Carrier // M.mem x coordinates} := ⟨a, ha⟩
    let x : {x : M.Carrier // M.mem x scalars} := decodeScalar.symm (L (decode aCode))
    let y : {x : M.Carrier // M.mem x scalars} := decodeScalar.symm (R (decode aCode))
    let z : {x : M.Carrier // M.mem x scalars} := decodeScalar.symm (F (decode aCode))
    let u : {x : M.Carrier // M.mem x scalars} :=
      decodeScalar.symm ((decodePositive rCode).val • decodeScalar x)
    let v : {x : M.Carrier // M.mem x scalars} :=
      decodeScalar.symm ((decodePositive sCode).val • decodeScalar y)
    have hx : decodeScalar x = L (decode aCode) :=
      decodeScalar.apply_symm_apply (L (decode aCode))
    have hy : decodeScalar y = R (decode aCode) :=
      decodeScalar.apply_symm_apply (R (decode aCode))
    have hz : decodeScalar z = F (decode aCode) :=
      decodeScalar.apply_symm_apply (F (decode aCode))
    have hu : decodeScalar u = (decodePositive rCode).val • decodeScalar x :=
      decodeScalar.apply_symm_apply ((decodePositive rCode).val • decodeScalar x)
    have hv : decodeScalar v = (decodePositive sCode).val • decodeScalar y :=
      decodeScalar.apply_symm_apply ((decodePositive sCode).val • decodeScalar y)
    have hAt := congrArg (fun W : WeakDual ℂ A ↦ W (decode aCode)) hCombination
    change r • L (decode aCode) + s • R (decode aCode) = F (decode aCode) at hAt
    have hSum : decodeScalar z = decodeScalar u + decodeScalar v := by
      rw [hz, hu, hv, hx, hy, hDecodedR, hDecodedS, hAt]
    exact ⟨u.val, v.val, z.val,
      ⟨x.val, (hLeft aCode x.val).mpr ⟨x.property, hx⟩,
        (hScale rCode x u.val).mpr ⟨u.property, hu⟩⟩,
      ⟨y.val, (hRight aCode y.val).mpr ⟨y.property, hy⟩,
        (hScale sCode y v.val).mpr ⟨v.property, hv⟩⟩,
      (hState aCode z.val).mpr ⟨z.property, hz⟩,
      (hScalarAdd u v z.val).mpr ⟨z.property, hSum⟩⟩

/-- The separately represented pure subset decodes to the extreme points of the decoded
state set when its coordinate evaluations and scalar operations are faithful. -/
theorem internalPureStateSubset_iff_decoded_extremePoints {states pure : M.Carrier}
    (hPure : IsInternalPureStateSubset M states coordinates positiveReals realAdd one
      scalarAdd scale pure)
    (K : Set (WeakDual ℂ A))
    (e : {g : M.Carrier // M.mem g states} ≃ K)
    (hEval : ∀ g : {g : M.Carrier // M.mem g states},
      DecodesInternalPureStateEvaluations M decode decodeScalar g.val (e g).val)
    (state : {g : M.Carrier // M.mem g states}) :
    M.mem state.val pure ↔ (e state).val ∈ K.extremePoints ℝ := by
  refine internalPureStateSubset_iff_extremePoints M hPure (𝕜 := ℝ) K e ?_ state
  intro left right target
  exact internalConvexDecomposition_iff_openSegment (M := M) (A := A) (decode := decode)
    (decodeScalar := decodeScalar) (decodePositive := decodePositive) (hRealAddOne := hRealAddOne)
    (hScalarAdd := hScalarAdd) (hScale := hScale) (left := left.val) (right := right.val)
    (state := target.val) (hEval left) (hEval right) (hEval target)

end

end Papers.DixmierSpectra260926319v2.Certificate
