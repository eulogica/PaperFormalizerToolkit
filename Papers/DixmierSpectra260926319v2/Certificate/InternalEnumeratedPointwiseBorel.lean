module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteNaturalSequenceCoding
public import Papers.DixmierSpectra260926319v2.Certificate.InternalPointwiseTopologyInitial
public import Papers.DixmierSpectra260926319v2.Certificate.InternalLeastEnumerationSection

/-!
# Countable bases for represented pointwise topologies

Enumerations of the evaluation coordinates and of the scalar open basis
give an enumeration of all finite-cylinder intersections. The resulting
basis and the represented topology generate the same Borel family.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory

/-- The represented pointwise topology has an enumerated basis on the model's own omega. -/
theorem zfcModel_internalEnumeratedPointwiseBorel (Z : ZFCModel)
    {omega states coordinates scalarOpens coordEnum openEnum : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega)
    (hCoords : IsInternalBasisEnumeration Z.1 omega coordinates coordEnum)
    (hScalar : IsInternalBasisEnumeration Z.1 omega scalarOpens openEnum) :
    ∃ basis opens basisEnumeration family : Z.1.Carrier,
      IsInternalPointwiseTopologyPresentation Z.1 omega states coordinates scalarOpens opens ∧
      IsInternalTopology Z.1 states opens ∧
      IsInternalBasisCover Z.1 states opens basis ∧
      IsInternalBasisEnumeration Z.1 omega basis basisEnumeration ∧
      IsInternalGeneratedSigmaFamily Z.1 omega states basis family ∧
      IsInternalGeneratedSigmaFamily Z.1 omega states opens family := by
  obtain ⟨zero, hZero, _⟩ := hOmega.1.1
  obtain ⟨pairs, hPairs⟩ := zfcModel_internalNaturalPairEnumeration Z hOmega hZero
  obtain ⟨cylinders, hCylinders⟩ :=
    zfcModel_internalEvaluationCylinderFamily Z states coordinates scalarOpens
  obtain ⟨cylinderEnum, hCylinderEnum, _⟩ :=
    zfcModel_internalEvaluationCylinderEnumeration Z hPairs hCoords hScalar hCylinders
  obtain ⟨naturalEnum, hNaturalEnum⟩ := zfcModel_internalFiniteNaturalSequenceEnumeration Z hOmega
  obtain ⟨finiteEnum, hFiniteEnum⟩ :=
    zfcModel_internalFiniteCylinderSequences_of_naturalIndexEnumeration Z hOmega hCylinderEnum hNaturalEnum
  obtain ⟨basis, opens, hBasis, hOpens, hCover, hTopology⟩ :=
    zfcModel_internalFiniteCylinderTopology_of_internalOmega Z omega states cylinders hOmega
  obtain ⟨otherBasis, otherOpens, basisEnumeration, family, hOtherBasis, hOtherOpens,
    hBasisEnumeration, hBasisBorel, hOpensBorel⟩ :=
    zfcModel_internalCylinderBasisBorelFamily Z omega states cylinders finiteEnum hFiniteEnum
  have hBasisEq : otherBasis = basis :=
    Z.2.extensionality otherBasis basis fun b => (hOtherBasis b).trans (hBasis b).symm
  subst otherBasis
  have hOpensEq : otherOpens = opens :=
    Z.2.extensionality otherOpens opens fun u => (hOtherOpens u).trans (hOpens u).symm
  subst otherOpens
  exact ⟨basis, opens, basisEnumeration, family, ⟨cylinders, basis, hCylinders, hBasis, hOpens⟩,
    hTopology, hCover, hBasisEnumeration, hBasisBorel, hOpensBorel⟩

end Papers.DixmierSpectra260926319v2.Certificate
