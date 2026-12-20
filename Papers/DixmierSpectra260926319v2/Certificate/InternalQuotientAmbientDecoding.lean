module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalQuotientClassCorrespondence
public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteSequenceIndexing

/-!
# Decoding represented quotient classes

A faithful decoding of the representative carrier and its represented
equivalence relation identifies the set-coded classes with the ambient
quotient. The identification respects every value of the represented
quotient projection.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation)

/-- The represented quotient carrier is the quotient of the faithfully decoded representatives. -/
theorem exists_internalQuotientCarrierEquiv (Z : ZFCModel)
    {a relation q projection : Z.1.Carrier} {A : Type*} (s : Setoid A)
    (decode : {x : Z.1.Carrier // Z.1.mem x a} ≃ A)
    (hCarrier : IsInternalQuotientCarrier Z.1 a relation q)
    (hProj : IsInternalQuotientProjection Z.1 a relation projection)
    (hRelation : ∀ x y : {z : Z.1.Carrier // Z.1.mem z a},
      InternalRelation Z.1 relation x.val y.val ↔ s.r (decode x) (decode y)) :
    ∃ e : {c : Z.1.Carrier // Z.1.mem c q} ≃ Quotient s,
      ∀ (x : {z : Z.1.Carrier // Z.1.mem z a}) (c : {z : Z.1.Carrier // Z.1.mem z q}),
        InternalFunctionValue Z.1 projection x.val c.val → e c = Quotient.mk s (decode x) := by
  classical
  let X := {z : Z.1.Carrier // Z.1.mem z a}
  let Q := {z : Z.1.Carrier // Z.1.mem z q}
  have hEquiv : Equivalence (fun x y : X => InternalRelation Z.1 relation x.val y.val) := by
    constructor
    · intro x
      exact (hRelation x x).mpr (s.iseqv.refl (decode x))
    · intro x y hxy
      exact (hRelation y x).mpr (s.iseqv.symm ((hRelation x y).mp hxy))
    · intro x y z hxy hyz
      exact (hRelation x z).mpr (s.iseqv.trans ((hRelation x y).mp hxy) ((hRelation y z).mp hyz))
  have hValueExists (x : X) : ∃ c : Q, InternalFunctionValue Z.1 projection x.val c.val := by
    obtain ⟨c, entry, he, hPair⟩ := hProj.1.2.1 x.val x.property
    have hc : InternalFunctionValue Z.1 projection x.val c := ⟨entry, he, hPair⟩
    have hcMem := (hCarrier c).mpr ⟨x.val, (hProj.2 x.val c).mp hc⟩
    exact ⟨⟨c, hcMem⟩, hc⟩
  choose project hProject using hValueExists
  have hProjectValue (x : X) (c : Q) (hc : InternalFunctionValue Z.1 projection x.val c.val) :
      project x = c := by
    apply Subtype.ext
    exact graphValue_unique Z.1 hProj.1 (hProject x) hc
  let toClass (x : A) : Q := project (decode.symm x)
  have hToClassEq (x y : A) : toClass x = toClass y ↔ s.r x y := by
    have hEq := internalQuotientProjection_value_eq_iff Z a relation projection hProj hEquiv
      (decode.symm x) (decode.symm y) (hProject (decode.symm x)) (hProject (decode.symm y))
    calc
      toClass x = toClass y ↔ (toClass x).val = (toClass y).val := Subtype.ext_iff
      _ ↔ InternalRelation Z.1 relation (decode.symm x).val (decode.symm y).val := hEq
      _ ↔ s.r x y := by
        simpa only [decode.apply_symm_apply] using (hRelation (decode.symm x) (decode.symm y))
  let forward : Quotient s → Q := Quotient.lift toClass fun x y h => (hToClassEq x y).mpr h
  have hForwardValue (x : X) (c : Q) (hc : InternalFunctionValue Z.1 projection x.val c.val) :
      forward (Quotient.mk s (decode x)) = c := by
    change project (decode.symm (decode x)) = c
    rw [decode.symm_apply_apply]
    exact hProjectValue x c hc
  have hBijective : Function.Bijective forward := by
    constructor
    · intro u v
      refine Quotient.inductionOn₂ u v fun x y hxy => ?_
      exact Quotient.sound ((hToClassEq x y).mp hxy)
    · intro c
      obtain ⟨x, hx, hFiber⟩ := (hCarrier c.val).mp c.property
      have hc : InternalFunctionValue Z.1 projection x c.val :=
        (hProj.2 x c.val).mpr ⟨hx, hFiber⟩
      exact ⟨Quotient.mk s (decode ⟨x, hx⟩), hForwardValue ⟨x, hx⟩ c hc⟩
  let e := Equiv.ofBijective forward hBijective
  refine ⟨e.symm, fun x c hc => ?_⟩
  apply e.injective
  rw [e.apply_symm_apply]
  exact (hForwardValue x c hc).symm

end Papers.DixmierSpectra260926319v2.Certificate
