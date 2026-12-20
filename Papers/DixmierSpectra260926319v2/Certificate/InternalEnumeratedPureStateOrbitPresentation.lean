module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalEnumeratedPointwiseBorel
public import Papers.DixmierSpectra260926319v2.Certificate.InternalEnumerationRange
public import Papers.DixmierSpectra260926319v2.Certificate.InternalEnumeratedMetricBalls
public import Papers.DixmierSpectra260926319v2.Certificate.InternalPureStateInnerOrbit
public import Papers.DixmierSpectra260926319v2.Certificate.InternalUnitaryCarrier

/-!
# An enumerated pure-state orbit presentation in a model

Starting with represented algebra and scalar data and a represented
pure-state subset, construct the inverse-conjugacy relation, the
pointwise Borel presentation, and the induced measurable family of
fibers. The coordinates, centers, and radii come from supplied
internal sequences.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation)
open ForcingSemantics.NameRankFormula
  (zfcModel_kuratowskiPair_exists zfcModel_kuratowskiPair_injective)

/-- The represented data determine an enumerated pointwise Borel presentation and its
inverse-conjugacy fibers. Identifying it with a particular dual spectrum requires interpretation
of the supplied carrier and operation graphs. -/
theorem zfcModel_internalEnumeratedPureStateOrbitPresentation (Z : ZFCModel)
    {omega algebra scalar positiveRadii adjoint mul one distance strictLess pure
      coordEnum centerEnum radiusEnum : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega)
    (hCoords : IsInternalSequenceIn Z.1 omega algebra coordEnum)
    (hCenters : IsInternalSequenceIn Z.1 omega scalar centerEnum)
    (hRadii : IsInternalSequenceIn Z.1 omega positiveRadii radiusEnum) :
    ∃ coordinates centers radii scalarOpens scalarOpenEnum unitaries relation
      basis opens basisEnum family quotient projection quotientFamily : Z.1.Carrier,
      IsInternalBasisEnumeration Z.1 omega coordinates coordEnum ∧
      IsInternalBasisEnumeration Z.1 omega centers centerEnum ∧
      IsInternalBasisEnumeration Z.1 omega radii radiusEnum ∧
      IsInternalMetricBallFamily Z.1 scalar distance strictLess centers radii scalarOpens ∧
      IsInternalBasisEnumeration Z.1 omega scalarOpens scalarOpenEnum ∧
      IsInternalUnitaryCarrier Z.1 algebra adjoint mul one unitaries ∧
      (∀ f g : Z.1.Carrier, InternalRelation Z.1 relation f g ↔
        Z.1.mem f pure ∧ Z.1.mem g pure ∧
        IsInternalPureStateInverseConjugate Z.1 algebra unitaries adjoint mul f g) ∧
      IsInternalPointwiseTopologyPresentation Z.1 omega pure coordinates scalarOpens opens ∧
      IsInternalTopology Z.1 pure opens ∧ IsInternalBasisCover Z.1 pure opens basis ∧
      IsInternalBasisEnumeration Z.1 omega basis basisEnum ∧
      IsInternalBorelQuotientPresentation Z.1 omega pure relation opens
        family quotient projection quotientFamily := by
  obtain ⟨coordinates, hCoordEnum, _⟩ := zfcModel_internalEnumeration_range Z hCoords
  obtain ⟨centers, hCenterEnum, _⟩ := zfcModel_internalEnumeration_range Z hCenters
  obtain ⟨radii, hRadiusEnum, _⟩ := zfcModel_internalEnumeration_range Z hRadii
  obtain ⟨zero, hZero, _⟩ := hOmega.1.1
  obtain ⟨pairs, hPairs⟩ := zfcModel_internalNaturalPairEnumeration Z hOmega hZero
  obtain ⟨scalarOpens, scalarOpenEnum, hBalls, hScalarOpenEnum, _⟩ :=
    zfcModel_internalEnumeratedMetricBalls Z (scalar := scalar) (distance := distance)
      (strictLess := strictLess) hPairs hCenterEnum hRadiusEnum
  obtain ⟨unitaries, hUnitary⟩ := zfcModel_internalUnitaryCarrier Z algebra adjoint mul one
  obtain ⟨relation, hRelation⟩ :=
    zfcModel_internalPureStateInnerOrbitGraph Z algebra unitaries adjoint mul pure
  have hConjugacy (f g : Z.1.Carrier) : InternalRelation Z.1 relation f g ↔
      Z.1.mem f pure ∧ Z.1.mem g pure ∧
      IsInternalPureStateInverseConjugate Z.1 algebra unitaries adjoint mul f g := by
    constructor
    · rintro ⟨p, hp, hfPair⟩
      obtain ⟨f', g', hf, hg, hfPair', h⟩ := (hRelation p).mp hp
      obtain ⟨hF, hG⟩ := zfcModel_kuratowskiPair_injective Z hfPair hfPair'
      subst f'
      subst g'
      exact ⟨hf, hg, h⟩
    · rintro ⟨hf, hg, h⟩
      obtain ⟨p, hp⟩ := zfcModel_kuratowskiPair_exists Z f g
      exact ⟨p, (hRelation p).mpr ⟨f, g, hf, hg, hp, h⟩, hp⟩
  obtain ⟨basis, opens, basisEnum, family, hPointwise, hTopology, hCover,
    hBasisEnum, _, hBorel⟩ := zfcModel_internalEnumeratedPointwiseBorel Z
      (states := pure) hOmega hCoordEnum hScalarOpenEnum
  obtain ⟨quotient, projection, hQuotient, hProjection⟩ :=
    zfcModel_internalQuotientPresentation Z pure relation
  obtain ⟨quotientFamily, hQuotientFamily⟩ :=
    zfcModel_internalQuotientMeasurableFamily Z pure quotient projection family
  exact ⟨coordinates, centers, radii, scalarOpens, scalarOpenEnum, unitaries, relation,
    basis, opens, basisEnum, family, quotient, projection, quotientFamily,
    hCoordEnum, hCenterEnum, hRadiusEnum, hBalls, hScalarOpenEnum, hUnitary, hConjugacy,
    hPointwise, hTopology, hCover, hBasisEnum, hBorel, hQuotient, hProjection, hQuotientFamily⟩

end Papers.DixmierSpectra260926319v2.Certificate
