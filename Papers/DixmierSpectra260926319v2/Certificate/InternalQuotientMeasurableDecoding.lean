module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Papers.DixmierSpectra260926319v2.Certificate.InternalBorelFamilySyntax

/-!
# Measurability of represented quotient subsets

A represented pullback decodes as a preimage under the ambient quotient map.
If the base family agrees with ambient measurability on represented subsets,
the induced family on the quotient satisfies the analogous preimage criterion
for represented quotient subsets.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

private noncomputable def pullbackMemberAt {α : Type*} (graph v x : α) :
    MembershipLanguage.Formula α :=
  exOne fun i y => memAt y (i v) ⊓ valueAt (i graph) (i x) y

private theorem pullbackMemberAt_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (graph v x : α) :
    (pullbackMemberAt graph v x).Realize valuation ↔
      ∃ y : M.Carrier, M.mem y (valuation v) ∧
        InternalFunctionValue M (valuation graph) (valuation x) y := by
  simp only [pullbackMemberAt, realize_exOne M, Formula.realize_inf, realize_memAt M,
    realize_valueAt M, Sum.elim_inl, Sum.elim_inr]

/-- Separation forms the pullback associated with any represented graph. -/
theorem zfcModel_internalPullback_exists (Z : ZFCModel) (a graph v : Z.1.Carrier) :
    ∃ u, IsInternalPullback Z.1 a graph v u := by
  let formula : MembershipLanguage.Formula (Fin 3) := pullbackMemberAt 0 1 2
  let params : Fin 2 → Z.1.Carrier := ![graph, v]
  obtain ⟨u, hu⟩ := zfcModel_separateMembershipFormula Z formula params a
  refine ⟨u, fun x => (hu x).trans (and_congr Iff.rfl ?_)⟩
  exact pullbackMemberAt_realizes Z.1 (Fin.snoc params x) 0 1 2

/-- The ambient slice given by membership in a represented set. -/
def decodeRepresentedSubset (M : MembershipModel) {d : M.Carrier} {B : Type*}
    (decode : {x : M.Carrier // M.mem x d} ≃ B) (v : M.Carrier) : Set B :=
  {y | M.mem (decode.symm y).val v}

/-- Pullback by the represented projection decodes as preimage by the quotient map. -/
theorem decodeRepresentedSubset_internalPullback (M : MembershipModel)
    {a relation q projection u v : M.Carrier} {A : Type*} (s : Setoid A)
    (decode : {x : M.Carrier // M.mem x a} ≃ A)
    (e : {c : M.Carrier // M.mem c q} ≃ Quotient s)
    (hCarrier : IsInternalQuotientCarrier M a relation q)
    (hProj : IsInternalQuotientProjection M a relation projection)
    (hValue : ∀ (x : {z : M.Carrier // M.mem z a}) (c : {z : M.Carrier // M.mem z q}),
      InternalFunctionValue M projection x.val c.val → e c = Quotient.mk s (decode x))
    (hPull : IsInternalPullback M a projection v u) :
    decodeRepresentedSubset M decode u =
      (Quotient.mk s : A → Quotient s) ⁻¹' decodeRepresentedSubset M e v := by
  apply Set.ext
  intro y
  let x := decode.symm y
  change M.mem x.val u ↔ M.mem (e.symm (Quotient.mk s y)).val v
  have hDecoded (c : M.Carrier) (hc : InternalFunctionValue M projection x.val c) :
      (e.symm (Quotient.mk s y)).val = c := by
    have hcMem : M.mem c q := (hCarrier c).mpr ⟨x.val, (hProj.2 x.val c).mp hc⟩
    let c' : {z : M.Carrier // M.mem z q} := ⟨c, hcMem⟩
    have hCompat : e c' = Quotient.mk s y := by
      have hCompat := hValue x c' hc
      rw [show decode x = y from decode.apply_symm_apply y] at hCompat
      exact hCompat
    have hEq : e.symm (Quotient.mk s y) = c' := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact hCompat.symm
    exact congrArg Subtype.val hEq
  constructor
  · intro hu
    obtain ⟨_, c, hcv, hc⟩ := (hPull x.val).mp hu
    rw [hDecoded c hc]
    exact hcv
  · intro hv
    obtain ⟨c, entry, he, hPair⟩ := hProj.1.2.1 x.val x.property
    have hc : InternalFunctionValue M projection x.val c := ⟨entry, he, hPair⟩
    rw [hDecoded c hc] at hv
    exact (hPull x.val).mpr ⟨x.property, c, hv, hc⟩

/-- On represented subsets, quotient-family membership is the ambient measurable-preimage
criterion, provided the base family agrees with ambient measurability on represented subsets. -/
theorem internalQuotientMeasurableFamily_mem_iff_measurablePreimage (Z : ZFCModel)
    {a relation q projection sigma quotientSigma v : Z.1.Carrier} {A : Type*}
    [MeasurableSpace A] (s : Setoid A)
    (decode : {x : Z.1.Carrier // Z.1.mem x a} ≃ A)
    (e : {c : Z.1.Carrier // Z.1.mem c q} ≃ Quotient s)
    (hCarrier : IsInternalQuotientCarrier Z.1 a relation q)
    (hProj : IsInternalQuotientProjection Z.1 a relation projection)
    (hValue : ∀ (x : {z : Z.1.Carrier // Z.1.mem z a}) (c : {z : Z.1.Carrier // Z.1.mem z q}),
      InternalFunctionValue Z.1 projection x.val c.val → e c = Quotient.mk s (decode x))
    (hFamily : IsInternalQuotientMeasurableFamily Z.1 a q projection sigma quotientSigma)
    (hBase : ∀ u : Z.1.Carrier, InternalSubset Z.1 u a →
      (Z.1.mem u sigma ↔ MeasurableSet (decodeRepresentedSubset Z.1 decode u)))
    (hv : InternalSubset Z.1 v q) :
    Z.1.mem v quotientSigma ↔
      MeasurableSet ((Quotient.mk s : A → Quotient s) ⁻¹' decodeRepresentedSubset Z.1 e v) := by
  have hMeas (u : Z.1.Carrier) (hPull : IsInternalPullback Z.1 a projection v u) :
      Z.1.mem u sigma ↔
        MeasurableSet ((Quotient.mk s : A → Quotient s) ⁻¹' decodeRepresentedSubset Z.1 e v) := by
    rw [← decodeRepresentedSubset_internalPullback Z.1 s decode e hCarrier hProj hValue hPull]
    exact hBase u (fun x hx => ((hPull x).mp hx).1)
  constructor
  · intro hvSigma
    obtain ⟨_, u, hu, hPull⟩ := (hFamily v).mp hvSigma
    exact (hMeas u hPull).mp hu
  · intro hPreimage
    obtain ⟨u, hPull⟩ := zfcModel_internalPullback_exists Z a projection v
    exact (hFamily v).mpr ⟨hv, u, (hMeas u hPull).mpr hPreimage, hPull⟩

end Papers.DixmierSpectra260926319v2.Certificate
