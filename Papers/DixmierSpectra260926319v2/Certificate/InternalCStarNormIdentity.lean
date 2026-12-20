module

public import Mathlib.Analysis.Normed.Group.Defs
public import Papers.DixmierSpectra260926319v2.Certificate.InternalFunctionSpace
import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# The C*-identity in represented norm and operation graphs

The two norm computations at an element and at its adjoint product
must have values in the represented real carrier. The represented
real product of the first value with itself is the second.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

def IsInternalCStarNormIdentity (M : MembershipModel)
    (algebra reals adjoint mul norm realMul : M.Carrier) : Prop :=
  ∀ a : M.Carrier, M.mem a algebra →
    ∃ adj product value squared : M.Carrier,
      M.mem adj algebra ∧ M.mem product algebra ∧
      M.mem value reals ∧ M.mem squared reals ∧
      InternalFunctionValue M adjoint a adj ∧
      InternalBinaryOperationValue M mul adj a product ∧
      InternalFunctionValue M norm a value ∧
      InternalFunctionValue M norm product squared ∧
      InternalBinaryOperationValue M realMul value value squared

@[no_expose] noncomputable def internalCStarNormIdentityFormula {α : Type*}
    (algebra reals adjoint mul norm realMul : α) : MembershipLanguage.Formula α :=
  allOne fun i a => (memAt a (i algebra)).imp
    (exOne fun j adj => exOne fun k product => exOne fun l value => exOne fun m squared =>
      let lift := m ∘ l ∘ k ∘ j ∘ i
      let a' := m (l (k (j a)))
      let adj' := m (l (k adj))
      let product' := m (l product)
      let value' := m value
      memAt adj' (lift algebra) ⊓
        (memAt product' (lift algebra) ⊓
          (memAt value' (lift reals) ⊓
            (memAt squared (lift reals) ⊓
              (valueAt (lift adjoint) a' adj' ⊓
                (binaryValueAt (lift mul) adj' a' product' ⊓
                  (valueAt (lift norm) a' value' ⊓
                    (valueAt (lift norm) product' squared ⊓
                      binaryValueAt (lift realMul) value' value' squared))))))))

theorem internalCStarNormIdentityFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (algebra reals adjoint mul norm realMul : α) :
    (internalCStarNormIdentityFormula algebra reals adjoint mul norm realMul).Realize v ↔
      IsInternalCStarNormIdentity M (v algebra) (v reals) (v adjoint) (v mul) (v norm) (v realMul) := by
  simp only [internalCStarNormIdentityFormula, IsInternalCStarNormIdentity, realize_allOne M,
    Formula.realize_imp, realize_exOne M, Formula.realize_inf, realize_memAt M, realize_valueAt M,
    realize_binaryValueAt M, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]

/-- The represented norm identity agrees with the ordinary identity under faithful decoding. -/
theorem internalCStarNormIdentity_iff_decoded (M : MembershipModel)
    {algebra reals adjoint mul norm realMul : M.Carrier}
    {A : Type*} [Mul A] [Star A] [Norm A]
    (decode : {x : M.Carrier // M.mem x algebra} ≃ A)
    (realDecode : {x : M.Carrier // M.mem x reals} ≃ ℝ)
    (hStar : ∀ x y : {x : M.Carrier // M.mem x algebra},
      InternalFunctionValue M adjoint x.val y.val ↔ decode y = star (decode x))
    (hMul : ∀ x y z : {x : M.Carrier // M.mem x algebra},
      InternalBinaryOperationValue M mul x.val y.val z.val ↔ decode z = decode x * decode y)
    (hNorm : ∀ (x : {x : M.Carrier // M.mem x algebra}) (r : {x : M.Carrier // M.mem x reals}),
      InternalFunctionValue M norm x.val r.val ↔ realDecode r = ‖decode x‖)
    (hRealMul : ∀ x y z : {x : M.Carrier // M.mem x reals},
      InternalBinaryOperationValue M realMul x.val y.val z.val ↔ realDecode z = realDecode x * realDecode y) :
    IsInternalCStarNormIdentity M algebra reals adjoint mul norm realMul ↔
      ∀ x : A, ‖star x * x‖ = ‖x‖ * ‖x‖ := by
  constructor
  · intro h x
    let a := decode.symm x
    obtain ⟨adj, product, value, squared, hAdj, hProduct, hValue, hSquared,
      hAdjGraph, hProdGraph, hNormGraph, hNormProdGraph, hSquareGraph⟩ := h a.val a.property
    have ha : decode a = x := decode.apply_symm_apply x
    have hAdjEq := (hStar a ⟨adj, hAdj⟩).mp hAdjGraph
    have hProdEq := (hMul ⟨adj, hAdj⟩ a ⟨product, hProduct⟩).mp hProdGraph
    have hValueEq := (hNorm a ⟨value, hValue⟩).mp hNormGraph
    have hSquaredEq := (hNorm ⟨product, hProduct⟩ ⟨squared, hSquared⟩).mp hNormProdGraph
    have hMulEq := (hRealMul ⟨value, hValue⟩ ⟨value, hValue⟩ ⟨squared, hSquared⟩).mp hSquareGraph
    exact hSquaredEq.symm.trans hMulEq |> fun hResult => by
      simpa only [hProdEq, hAdjEq, hValueEq, ha] using hResult
  · intro h x hx
    let a : {x : M.Carrier // M.mem x algebra} := ⟨x, hx⟩
    let adj := decode.symm (star (decode a))
    let product := decode.symm (decode adj * decode a)
    let value := realDecode.symm ‖decode a‖
    let squared := realDecode.symm ‖decode product‖
    have hAdjEq : decode adj = star (decode a) := decode.apply_symm_apply _
    have hProdEq : decode product = decode adj * decode a := decode.apply_symm_apply _
    have hValueEq : realDecode value = ‖decode a‖ := realDecode.apply_symm_apply _
    have hSquaredEq : realDecode squared = ‖decode product‖ := realDecode.apply_symm_apply _
    have hMulEq : realDecode squared = realDecode value * realDecode value := by
      rw [hSquaredEq, hProdEq, hAdjEq, hValueEq]
      exact h (decode a)
    exact ⟨adj.val, product.val, value.val, squared.val, adj.property, product.property,
      value.property, squared.property, (hStar a adj).mpr hAdjEq, (hMul adj a product).mpr hProdEq,
      (hNorm a value).mpr hValueEq, (hNorm product squared).mpr hSquaredEq,
      (hRealMul value value squared).mpr hMulEq⟩

end Papers.DixmierSpectra260926319v2.Certificate
