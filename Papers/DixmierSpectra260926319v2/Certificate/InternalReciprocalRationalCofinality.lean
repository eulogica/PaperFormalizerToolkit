module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalReciprocalFractionGraph

/-!
# Positive reciprocals are cofinal at zero in the represented fractions

For a positive representative `(a, b)`, use the reciprocal with denominator
the internal successor of `b`. Strict comparison uses only represented
multiplication and membership between model natural numbers.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation)
open ForcingSemantics.NameRankFormula (zfcModel_kuratowskiPair_injective)

private theorem reciprocalCofinality_crossLess_zero_iff (Z : ZFCModel)
    {omega zero one p q a b : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hOne : Z.1.IsSuccessor zero one)
    (hp : Z.1.IsKuratowskiPair zero one p) (hq : Z.1.IsKuratowskiPair a b q)
    (ha : Z.1.mem a omega) (hb : Z.1.mem b omega) (hbNe : b ≠ zero) :
    IsInternalNonnegativeFractionCrossLess Z.1 omega zero p q ↔ Z.1.mem zero a := by
  have hLeft := zfcModel_internalNaturalMultiplication_left_zero Z hOmega hZero hb
  have hRight : IsInternalNaturalMultiplication Z.1 omega zero a one a :=
    (zfcModel_internalNaturalMultiplication_right_one_iff Z hOmega hZero hOne ha).mpr rfl
  have hOneNe : one ≠ zero := by
    intro hEq
    have hMem : Z.1.mem zero one := (hOne zero).mpr (Or.inr rfl)
    exact hZero zero (hEq ▸ hMem)
  constructor
  · rintro ⟨n, d, n', d', hp', hq', _, _, left, right, hL, hR, hLess⟩
    obtain ⟨hn, hd⟩ := zfcModel_kuratowskiPair_injective Z hp' hp
    obtain ⟨hn', hd'⟩ := zfcModel_kuratowskiPair_injective Z hq' hq
    subst n
    subst d
    subst n'
    subst d'
    obtain ⟨_, _, hUnique⟩ :=
      zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hLeft.1 hb
    have hLeftEq : left = zero := (hUnique left hL).trans (hUnique zero hLeft).symm
    have hRightEq : right = a :=
      (zfcModel_internalNaturalMultiplication_right_one_iff Z hOmega hZero hOne ha).mp hR
    simpa only [hLeftEq, hRightEq] using hLess
  · intro hLess
    exact ⟨zero, one, a, b, hp, hq, hOneNe, hbNe, zero, a, hLeft, hRight, hLess⟩

/-- Each represented reciprocal is strictly above the projected zero. -/
theorem internalReciprocalFractionGraph_value_positive (Z : ZFCModel)
    {omega zero one denominators fractions equality projection graph zeroPair zeroClass d x :
      Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hOne : Z.1.IsSuccessor zero one)
    (hDenominators : IsInternalNonzeroNaturalCarrier Z.1 omega zero denominators)
    (hFractions : IsInternalCartesianProduct Z.1 omega denominators fractions)
    (hEquality : ∀ a b, InternalRelation Z.1 equality a b ↔
      IsInternalNonnegativeFractionCrossEquality Z.1 omega zero a b)
    (hEquiv : Equivalence (fun a b : {z : Z.1.Carrier // Z.1.mem z fractions} ↦
      InternalRelation Z.1 equality a.val b.val))
    (hProjection : IsInternalQuotientProjection Z.1 fractions equality projection)
    (hLookup : ∀ a b, InternalFunctionValue Z.1 graph a b ↔
      IsInternalReciprocalFractionValue Z.1 one projection a b)
    (hZeroPair : Z.1.IsKuratowskiPair zero one zeroPair)
    (hZeroProjection : InternalFunctionValue Z.1 projection zeroPair zeroClass)
    (hx : InternalFunctionValue Z.1 graph d x) :
    IsInternalNonnegativeFractionClassLess Z.1 omega zero projection zeroClass x := by
  have hValue := (hLookup d x).mp hx
  obtain ⟨hd, hdNe⟩ := (hDenominators d).mp
    (internalReciprocalFractionValue_mem_denominators Z hFractions hProjection hValue)
  obtain ⟨p, hp, hpx⟩ := hValue
  have hOneMem := (zfcModel_internalNaturalMultiplication_left_one Z hOmega hZero hOne hd).1
  have hZeroInOne : Z.1.mem zero one := (hOne zero).mpr (Or.inr rfl)
  have hCross := (reciprocalCofinality_crossLess_zero_iff Z hOmega hZero hOne
    hZeroPair hp hOneMem hd hdNe).mpr hZeroInOne
  exact (internalNonnegativeFractionClassLess_iff_crossLess Z hOmega hZero hEquality hEquiv
    hProjection hZeroProjection hpx).mpr hCross

/-- A represented reciprocal lies strictly between zero and each positive class. -/
theorem internalReciprocalFractionGraph_exists_positive_below (Z : ZFCModel)
    {omega zero one denominators fractions equality quotient projection graph zeroPair zeroClass x :
      Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hOne : Z.1.IsSuccessor zero one)
    (hDenominators : IsInternalNonzeroNaturalCarrier Z.1 omega zero denominators)
    (hFractions : IsInternalCartesianProduct Z.1 omega denominators fractions)
    (hEquality : ∀ a b, InternalRelation Z.1 equality a b ↔
      IsInternalNonnegativeFractionCrossEquality Z.1 omega zero a b)
    (hEquiv : Equivalence (fun a b : {z : Z.1.Carrier // Z.1.mem z fractions} ↦
      InternalRelation Z.1 equality a.val b.val))
    (hProjection : IsInternalQuotientProjection Z.1 fractions equality projection)
    (hGraph : IsInternalFunctionGraphInto Z.1 denominators quotient graph)
    (hLookup : ∀ a b, InternalFunctionValue Z.1 graph a b ↔
      IsInternalReciprocalFractionValue Z.1 one projection a b)
    (hZeroPair : Z.1.IsKuratowskiPair zero one zeroPair)
    (hZeroProjection : InternalFunctionValue Z.1 projection zeroPair zeroClass)
    (hPositive : IsInternalNonnegativeFractionClassLess Z.1 omega zero projection zeroClass x) :
    ∃ k y : Z.1.Carrier, Z.1.mem k denominators ∧ InternalFunctionValue Z.1 graph k y ∧
      Z.1.mem y quotient ∧
      IsInternalNonnegativeFractionClassLess Z.1 omega zero projection zeroClass y ∧
      IsInternalNonnegativeFractionClassLess Z.1 omega zero projection y x := by
  obtain ⟨p, q, hp, hqx, hLess⟩ := hPositive
  have hZeroLess : IsInternalNonnegativeFractionCrossLess Z.1 omega zero zeroPair q :=
    (internalNonnegativeFractionClassLess_iff_crossLess Z hOmega hZero hEquality hEquiv
      hProjection hZeroProjection hqx).mp ⟨p, q, hp, hqx, hLess⟩
  have hqMem := ((hProjection.2 q x).mp hqx).1
  obtain ⟨a, b, ha, hb, hq⟩ := (hFractions q).mp hqMem
  obtain ⟨hbOmega, hbNe⟩ := (hDenominators b).mp hb
  have hAPos : Z.1.mem zero a :=
    (reciprocalCofinality_crossLess_zero_iff Z hOmega hZero hOne
      hZeroPair hq ha hbOmega hbNe).mp hZeroLess
  have hOneB := zfcModel_internalNaturalMultiplication_left_one Z hOmega hZero hOne hbOmega
  have hOneOrMem : one = a ∨ Z.1.mem one a := by
    rcases zfcModel_membershipOrdinal_compare Z
        (zfcModel_internalOmega_member_ordinal_subset Z hOmega hOneB.1).1
        (zfcModel_internalOmega_member_ordinal_subset Z hOmega ha).1 with heq | hlt | hgt
    · exact Or.inl heq
    · exact Or.inr hlt
    · rcases (hOne a).mp hgt with hInZero | hIsZero
      · exact (hZero a hInZero).elim
      · subst a
        exact (hZero zero hAPos).elim
  obtain ⟨k, hkSucc, hkOmega⟩ := hOmega.1.2 b hbOmega
  have hbK : Z.1.mem b k := (hkSucc b).mpr (Or.inr rfl)
  have hkNe : k ≠ zero := by
    intro heq
    exact hZero b (heq ▸ hbK)
  have hk := (hDenominators k).mpr ⟨hkOmega, hkNe⟩
  obtain ⟨result, hAK, _⟩ :=
    zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero ha hkOmega
  have hOneK := zfcModel_internalNaturalMultiplication_left_one Z hOmega hZero hOne hkOmega
  have hBound : Z.1.mem b result := by
    rcases hOneOrMem with heq | hOneA
    · have hResult : IsInternalNaturalMultiplication Z.1 omega zero one k result :=
        heq.symm ▸ hAK
      obtain ⟨_, _, hUnique⟩ :=
        zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hOneK.1 hkOmega
      have hEq : result = k := (hUnique result hResult).trans (hUnique k hOneK).symm
      exact hEq.symm ▸ hbK
    · have hkResult : Z.1.mem k result :=
        zfcModel_internalNaturalMultiplication_right_strict Z hOmega hZero hkNe hOneA
          (zfcModel_internalNaturalMultiplication_comm Z hOmega hZero hOneK)
          (zfcModel_internalNaturalMultiplication_comm Z hOmega hZero hAK)
      exact (zfcModel_internalOmega_member_ordinal_subset Z hOmega hAK.2.2.1).1.1
        k hkResult b hbK
  obtain ⟨y, hy⟩ : ∃ y, InternalFunctionValue Z.1 graph k y := hGraph.1.2.1 k hk
  have hYPos := internalReciprocalFractionGraph_value_positive Z hOmega hZero hOne
    hDenominators hFractions hEquality hEquiv hProjection hLookup hZeroPair hZeroProjection hy
  obtain ⟨r, hr, hry⟩ := (hLookup k y).mp hy
  have hYX : IsInternalNonnegativeFractionClassLess Z.1 omega zero projection y x :=
    (internalNonnegativeFractionClassLess_iff_crossLess Z hOmega hZero hEquality hEquiv
      hProjection hry hqx).mpr
        ⟨one, k, a, b, hr, hq, hkNe, hbNe, b, result, hOneB, hAK, hBound⟩
  exact ⟨k, y, hk, hy, hGraph.2 k y hy, hYPos, hYX⟩

end Papers.DixmierSpectra260926319v2.Certificate
