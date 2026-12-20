module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalCartesianProduct
public import Papers.DixmierSpectra260926319v2.Certificate.InternalRealUpperCuts
public import Mathlib.Data.Complex.Basic
public import Mathlib.Logic.Equiv.Prod

/-!
# Decoding represented Cartesian products

A represented Cartesian product is equivalent to the ordinary product of
the two represented factor subtypes. Its decoding reads exactly the
coordinates of the Kuratowski pair. For two real-code factors, a supplied
decoding into the reals gives an equivalence of the complex-pair carrier
with the ambient complex numbers.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory
open ForcingSemantics.NameRankFormula
  (zfcModel_kuratowskiPair_exists zfcModel_kuratowskiPair_unique zfcModel_kuratowskiPair_injective)

private theorem internalCartesianProduct_encode_exists (Z : ZFCModel)
    {a b product : Z.1.Carrier} (hProduct : IsInternalCartesianProduct Z.1 a b product)
    (xy : {x : Z.1.Carrier // Z.1.mem x a} × {y : Z.1.Carrier // Z.1.mem y b}) :
    ∃ p : {p : Z.1.Carrier // Z.1.mem p product}, Z.1.IsKuratowskiPair xy.1.val xy.2.val p.val := by
  obtain ⟨p, hp⟩ := zfcModel_kuratowskiPair_exists Z xy.1.val xy.2.val
  exact ⟨⟨p, (hProduct p).mpr ⟨xy.1.val, xy.2.val, xy.1.property, xy.2.property, hp⟩⟩, hp⟩

private noncomputable def internalCartesianProduct_encode (Z : ZFCModel)
    {a b product : Z.1.Carrier} (hProduct : IsInternalCartesianProduct Z.1 a b product)
    (xy : {x : Z.1.Carrier // Z.1.mem x a} × {y : Z.1.Carrier // Z.1.mem y b}) :
    {p : Z.1.Carrier // Z.1.mem p product} :=
  Classical.choose (internalCartesianProduct_encode_exists Z hProduct xy)

private theorem internalCartesianProduct_encode_spec (Z : ZFCModel)
    {a b product : Z.1.Carrier} (hProduct : IsInternalCartesianProduct Z.1 a b product)
    (xy : {x : Z.1.Carrier // Z.1.mem x a} × {y : Z.1.Carrier // Z.1.mem y b}) :
    Z.1.IsKuratowskiPair xy.1.val xy.2.val (internalCartesianProduct_encode Z hProduct xy).val :=
  Classical.choose_spec (internalCartesianProduct_encode_exists Z hProduct xy)

private theorem internalCartesianProduct_encode_bijective (Z : ZFCModel)
    {a b product : Z.1.Carrier} (hProduct : IsInternalCartesianProduct Z.1 a b product) :
    Function.Bijective (internalCartesianProduct_encode Z hProduct) := by
  constructor
  · intro xy xy' h
    have hPair := internalCartesianProduct_encode_spec Z hProduct xy
    have hPair' := internalCartesianProduct_encode_spec Z hProduct xy'
    rw [← h] at hPair'
    obtain ⟨hx, hy⟩ := zfcModel_kuratowskiPair_injective Z hPair hPair'
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
  · intro p
    obtain ⟨x, y, hx, hy, hp⟩ := (hProduct p.val).mp p.property
    let xy : {x : Z.1.Carrier // Z.1.mem x a} × {y : Z.1.Carrier // Z.1.mem y b} :=
      (⟨x, hx⟩, ⟨y, hy⟩)
    refine ⟨xy, Subtype.ext ?_⟩
    exact zfcModel_kuratowskiPair_unique Z (internalCartesianProduct_encode_spec Z hProduct xy) hp

/-- Decode each represented pair to its two represented coordinates. -/
@[no_expose] noncomputable def internalCartesianProductEquiv (Z : ZFCModel)
    {a b product : Z.1.Carrier} (hProduct : IsInternalCartesianProduct Z.1 a b product) :
    {p : Z.1.Carrier // Z.1.mem p product} ≃
      {x : Z.1.Carrier // Z.1.mem x a} × {y : Z.1.Carrier // Z.1.mem y b} :=
  (Equiv.ofBijective (internalCartesianProduct_encode Z hProduct)
    (internalCartesianProduct_encode_bijective Z hProduct)).symm

/-- Encoding a pair of factor elements gives their represented Kuratowski pair. -/
theorem internalCartesianProductEquiv_symm_spec (Z : ZFCModel)
    {a b product : Z.1.Carrier} (hProduct : IsInternalCartesianProduct Z.1 a b product)
    (xy : {x : Z.1.Carrier // Z.1.mem x a} × {y : Z.1.Carrier // Z.1.mem y b}) :
    Z.1.IsKuratowskiPair xy.1.val xy.2.val ((internalCartesianProductEquiv Z hProduct).symm xy).val :=
  internalCartesianProduct_encode_spec Z hProduct xy

/-- The decoded coordinates are exactly the coordinates in the pair predicate. -/
theorem internalCartesianProductEquiv_apply_eq_iff (Z : ZFCModel)
    {a b product : Z.1.Carrier} (hProduct : IsInternalCartesianProduct Z.1 a b product)
    (p : {p : Z.1.Carrier // Z.1.mem p product})
    (x : {x : Z.1.Carrier // Z.1.mem x a}) (y : {y : Z.1.Carrier // Z.1.mem y b}) :
    internalCartesianProductEquiv Z hProduct p = (x, y) ↔ Z.1.IsKuratowskiPair x.val y.val p.val := by
  rw [← (internalCartesianProductEquiv Z hProduct).eq_symm_apply]
  have hp := internalCartesianProductEquiv_symm_spec Z hProduct (x, y)
  exact ⟨fun h ↦ h.symm ▸ hp, fun h ↦ Subtype.ext (zfcModel_kuratowskiPair_unique Z h hp)⟩

/-- A real-code decoding gives a complex-carrier decoding by taking real and imaginary parts. -/
noncomputable def internalComplexPairCarrierEquiv (Z : ZFCModel)
    {reals pairs : Z.1.Carrier} (hPairs : IsInternalComplexPairCarrier Z.1 reals pairs)
    (decodeReal : {x : Z.1.Carrier // Z.1.mem x reals} ≃ ℝ) :
    {p : Z.1.Carrier // Z.1.mem p pairs} ≃ ℂ :=
  (internalCartesianProductEquiv Z (a := reals) (b := reals) hPairs).trans
    ((Equiv.prodCongr decodeReal decodeReal).trans Complex.equivRealProd.symm)

/-- The complex decoding reads the first coordinate as real and the second as imaginary. -/
theorem internalComplexPairCarrierEquiv_apply_eq_iff (Z : ZFCModel)
    {reals pairs : Z.1.Carrier} (hPairs : IsInternalComplexPairCarrier Z.1 reals pairs)
    (decodeReal : {x : Z.1.Carrier // Z.1.mem x reals} ≃ ℝ)
    (p : {p : Z.1.Carrier // Z.1.mem p pairs})
    (x y : {x : Z.1.Carrier // Z.1.mem x reals}) :
    internalComplexPairCarrierEquiv Z hPairs decodeReal p = Complex.mk (decodeReal x) (decodeReal y) ↔
      Z.1.IsKuratowskiPair x.val y.val p.val := by
  let toComplex := (Equiv.prodCongr decodeReal decodeReal).trans Complex.equivRealProd.symm
  change toComplex (internalCartesianProductEquiv Z (a := reals) (b := reals) hPairs p) =
    toComplex (x, y) ↔ Z.1.IsKuratowskiPair x.val y.val p.val
  have hPair := internalCartesianProductEquiv_apply_eq_iff Z
    (a := reals) (b := reals) hPairs p x y
  exact ⟨fun h ↦ hPair.mp (toComplex.injective h), fun h ↦ congrArg toComplex (hPair.mpr h)⟩

end Papers.DixmierSpectra260926319v2.Certificate
