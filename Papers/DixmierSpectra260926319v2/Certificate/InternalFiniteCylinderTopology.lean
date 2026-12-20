module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalOmegaInduction
public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteSequenceSuccessor
public import Papers.DixmierSpectra260926319v2.Certificate.InternalTopologyFromRepresentedBasis
public import Papers.DixmierSpectra260926319v2.Certificate.InternalFunctionSpace

/-!
# Finite range unions in a model's omega

A first-order induction on the length of the second sequence combines the
ranges. The step restricts that sequence to its predecessor length, then
appends the last value to the sequence obtained from the induction
hypothesis. This supplies the binary intersection property of the
represented finite-cylinder basis.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion

private abbrev SequenceHasValue (M : MembershipModel) (n graph a : M.Carrier) : Prop :=
  ∃ i : M.Carrier, M.mem i n ∧ InternalFunctionValue M graph i a

private noncomputable def rangeAt {α : Type*}
    (n graph a : α) : MembershipLanguage.Formula α :=
  exOne fun i index => memAt index (i n) ⊓ valueAt (i graph) index (i a)

private theorem realize_rangeAt {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (n graph a : α) :
    (rangeAt n graph a).Realize v ↔ SequenceHasValue M (v n) (v graph) (v a) := by
  simp only [rangeAt, SequenceHasValue, realize_exOne M, Formula.realize_inf,
    realize_memAt M, realize_valueAt M, Sum.elim_inl, Sum.elim_inr]

private noncomputable def rangeUnionAt {α : Type*}
    (k graph n left m right : α) : MembershipLanguage.Formula α :=
  allOne fun i a => (rangeAt (i k) (i graph) a).iff
    (rangeAt (i n) (i left) a ⊔ rangeAt (i m) (i right) a)

private theorem realize_rangeUnionAt {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (k graph n left m right : α) :
    (rangeUnionAt k graph n left m right).Realize v ↔
      ∀ a : M.Carrier, SequenceHasValue M (v k) (v graph) a ↔
        SequenceHasValue M (v n) (v left) a ∨ SequenceHasValue M (v m) (v right) a := by
  simp only [rangeUnionAt, realize_allOne M, Formula.realize_iff, Formula.realize_sup,
    realize_rangeAt M, Sum.elim_inl, Sum.elim_inr]

private noncomputable def rangeUnionExtension {α : Type*}
    (omega cylinders n left m : α) : MembershipLanguage.Formula α :=
  allOne fun i right => (internalFunctionGraphIntoFormula (i m) (i cylinders) right).imp
    (exOne fun j k => memAt k (j (i omega)) ⊓
      exOne fun q graph =>
        internalFunctionGraphIntoFormula (q k) (q (j (i cylinders))) graph ⊓
        rangeUnionAt (q k) graph (q (j (i n))) (q (j (i left))) (q (j (i m))) (q (j right)))

private theorem realize_rangeUnionExtension {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega cylinders n left m : α) :
    (rangeUnionExtension omega cylinders n left m).Realize v ↔
      ∀ right : M.Carrier, IsInternalSequenceIn M (v m) (v cylinders) right →
        ∃ k graph : M.Carrier, M.mem k (v omega) ∧ IsInternalSequenceIn M k (v cylinders) graph ∧
          ∀ a : M.Carrier, SequenceHasValue M k graph a ↔
            SequenceHasValue M (v n) (v left) a ∨ SequenceHasValue M (v m) right a := by
  simp only [rangeUnionExtension, realize_allOne M, Formula.realize_imp, realize_exOne M,
    Formula.realize_inf, realize_memAt M, internalFunctionGraphIntoFormula_realizes M,
    realize_rangeUnionAt M, Sum.elim_inl, Sum.elim_inr, IsInternalFunctionGraphInto,
    IsInternalSequenceIn, exists_and_left]

/-- The model contains a finite sequence enumerating the union of two finite ranges. -/
theorem zfcModel_internalFiniteCylinderRangeUnion (Z : ZFCModel)
    (omega cylinders : Z.1.Carrier) (hOmega : IsInternalOmega Z.1 omega) :
    HasInternalFiniteCylinderRangeUnion Z.1 omega cylinders := by
  intro n m left right hn hm hLeft hRight
  let formula : MembershipLanguage.Formula (Fin 5) := rangeUnionExtension 0 1 2 3 4
  let params : Fin 4 → Z.1.Carrier := ![omega, cylinders, n, left]
  have hAt (length : Z.1.Carrier) :
      formula.Realize (Fin.snoc params length) ↔
        ∀ g : Z.1.Carrier, IsInternalSequenceIn Z.1 length cylinders g →
          ∃ k h : Z.1.Carrier, Z.1.mem k omega ∧ IsInternalSequenceIn Z.1 k cylinders h ∧
            ∀ a : Z.1.Carrier, SequenceHasValue Z.1 k h a ↔
              SequenceHasValue Z.1 n left a ∨ SequenceHasValue Z.1 length g a :=
    realize_rangeUnionExtension Z.1 (Fin.snoc params length) 0 1 2 3 4
  have hBase (e : Z.1.Carrier) (hEmpty : Z.1.IsEmptySet e) :
      formula.Realize (Fin.snoc params e) := by
    apply (hAt e).mpr
    intro g _
    refine ⟨n, left, hn, hLeft, fun a => ⟨Or.inl, ?_⟩⟩
    rintro (h | ⟨i, hi, _⟩)
    · exact h
    · exact (hEmpty i hi).elim
  have hStep (l s : Z.1.Carrier) (_hl : Z.1.mem l omega) (hs : Z.1.IsSuccessor l s)
      (hPrev : formula.Realize (Fin.snoc params l)) : formula.Realize (Fin.snoc params s) := by
    apply (hAt s).mpr
    intro g hG
    obtain ⟨initial, hInitial, hInitialValue⟩ :=
      zfcModel_internalSequence_restrictSuccessor Z hs hG
    have hlInS : Z.1.mem l s := (hs l).mpr (Or.inr rfl)
    obtain ⟨last, entry, hEntry, hLast⟩ := hG.1.2.1 l hlInS
    have hLastValue : InternalFunctionValue Z.1 g l last := ⟨entry, hEntry, hLast⟩
    have hRightRange (a : Z.1.Carrier) :
        SequenceHasValue Z.1 s g a ↔ SequenceHasValue Z.1 l initial a ∨ a = last := by
      constructor
      · rintro ⟨i, hi, hValue⟩
        rcases (hs i).mp hi with hiL | hIndex
        · exact Or.inl ⟨i, hiL, (hInitialValue i a).mpr ⟨hiL, hValue⟩⟩
        · subst i
          obtain ⟨e, he, hp⟩ := hValue
          exact Or.inr (hG.1.2.2 l a last e entry he hEntry hp hLast)
      · rintro (⟨i, hi, hValue⟩ | hValue)
        · exact ⟨i, (hs i).mpr (Or.inl hi), ((hInitialValue i a).mp hValue).2⟩
        · subst a
          exact ⟨l, hlInS, hLastValue⟩
    obtain ⟨k, h, hk, hH, hUnion⟩ := (hAt l).mp hPrev initial hInitial
    obtain ⟨k', hkSucc, hk'⟩ := hOmega.1.2 k hk
    obtain ⟨grown, hGrown, hGrownValue⟩ := zfcModel_internalSequence_appendSuccessor Z
      hkSucc (zfcModel_internalMem_irrefl Z k) hH (hG.2 l last hLastValue)
    have hGrownRange (a : Z.1.Carrier) :
        SequenceHasValue Z.1 k' grown a ↔ SequenceHasValue Z.1 k h a ∨ a = last := by
      constructor
      · rintro ⟨i, hi, hValue⟩
        rcases (hGrownValue i a).mp hValue with hOld | ⟨_, hSame⟩
        · obtain ⟨e, he, hp⟩ := hOld
          obtain ⟨j, b, hj, hp'⟩ := hH.1.1 e he
          have hIndex : j = i :=
            (ForcingSemantics.NameRankFormula.zfcModel_kuratowskiPair_injective Z hp' hp).1
          exact Or.inl ⟨i, hIndex ▸ hj, ⟨e, he, hp⟩⟩
        · exact Or.inr hSame
      · rintro (⟨i, hi, hValue⟩ | hValue)
        · exact ⟨i, (hkSucc i).mpr (Or.inl hi), (hGrownValue i a).mpr (Or.inl hValue)⟩
        · subst a
          exact ⟨k, (hkSucc k).mpr (Or.inr rfl), (hGrownValue k last).mpr (Or.inr ⟨rfl, rfl⟩)⟩
    refine ⟨k', grown, hk', hGrown, fun a => ?_⟩
    rw [hGrownRange a, hUnion a, hRightRange a, or_assoc]
  exact (hAt m).mp (zfcModel_internalOmega_induction Z hOmega formula params hBase hStep m hm)
    right hRight

/-- The represented finite-cylinder basis determines a topology inside the model. -/
theorem zfcModel_internalFiniteCylinderTopology_of_internalOmega (Z : ZFCModel)
    (omega x cylinders : Z.1.Carrier) (hOmega : IsInternalOmega Z.1 omega) :
    ∃ basis opens : Z.1.Carrier,
      IsInternalFiniteCylinderBasis Z.1 omega x cylinders basis ∧
      IsInternalOpensFromBasis Z.1 x basis opens ∧
      IsInternalBasisCover Z.1 x opens basis ∧ IsInternalTopology Z.1 x opens :=
  zfcModel_internalFiniteCylinderTopology Z omega x cylinders hOmega
    (zfcModel_internalFiniteCylinderRangeUnion Z omega cylinders hOmega)

end Papers.DixmierSpectra260926319v2.Certificate
