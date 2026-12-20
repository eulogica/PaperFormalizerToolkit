module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalPointwiseTopologyMinimality

/-!
# The least represented topology containing the evaluation cylinders

Each cylinder is the intersection of a represented sequence of length one.
Thus the pointwise presentation contains its generators. The internal
minimality theorem characterizes the presentation among represented topologies.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory

/-- Every cylinder indexed by a represented coordinate and scalar open is in `opens`. -/
def ContainsInternalEvaluationCylinders (M : MembershipModel)
    (states coordinates scalarOpens opens : M.Carrier) : Prop :=
  ∀ a scalarOpen c : M.Carrier,
    M.mem a coordinates → M.mem scalarOpen scalarOpens →
      IsInternalEvaluationCylinder M states a scalarOpen c → M.mem c opens

/-- Every represented pointwise presentation contains its evaluation cylinders. -/
theorem zfcModel_internalPointwiseTopology_containsEvaluationCylinders (Z : ZFCModel)
    {omega states coordinates scalarOpens opens : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega)
    (hPointwise : IsInternalPointwiseTopologyPresentation Z.1 omega states coordinates
      scalarOpens opens) :
    ContainsInternalEvaluationCylinders Z.1 states coordinates scalarOpens opens := by
  intro a scalarOpen c ha hScalar hCylinder
  obtain ⟨cylinders, basis, hCylinders, hBasis, hOpens⟩ := hPointwise
  have hc : Z.1.mem c cylinders := (hCylinders c).mpr ⟨a, ha, scalarOpen, hScalar, hCylinder⟩
  have hContained : InternalSubset Z.1 c states := fun y hy => ((hCylinder y).mp hy).1
  obtain ⟨zero, hZero, hZeroMem⟩ := hOmega.1.1
  obtain ⟨one, hSuccessor, hOneMem⟩ := hOmega.1.2 zero hZeroMem
  have hEmptyGraph : IsInternalSequenceIn Z.1 zero cylinders zero := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro entry hEntry
      exact (hZero entry hEntry).elim
    · intro i hi
      exact (hZero i hi).elim
    · intro _ _ _ entry _ hEntry _ _ _
      exact (hZero entry hEntry).elim
    · rintro _ _ ⟨entry, hEntry, _⟩
      exact (hZero entry hEntry).elim
  obtain ⟨graph, hGraph, hValue⟩ :=
    zfcModel_internalSequence_appendSuccessor Z hSuccessor (hZero zero) hEmptyGraph hc
  have hIntersection : IsInternalSequenceIntersection Z.1 one states graph c := by
    intro y
    constructor
    · intro hy
      refine ⟨hContained y hy, ?_⟩
      intro i _ b hb
      rcases (hValue i b).mp hb with ⟨entry, hEntry, _⟩ | ⟨_, hEq⟩
      · exact (hZero entry hEntry).elim
      · exact hEq.symm ▸ hy
    · rintro ⟨_, hAll⟩
      exact hAll zero ((hSuccessor zero).mpr (Or.inr rfl)) c
        ((hValue zero c).mpr (Or.inr ⟨rfl, rfl⟩))
  have hBasic : Z.1.mem c basis := (hBasis c).mpr ⟨one, hOneMem, graph, hGraph, hIntersection⟩
  exact (hOpens c).mpr ⟨hContained, fun y hy => ⟨c, hBasic, fun _ hz => hz, hy⟩⟩

/-- The pointwise presentation is exactly the least represented topology containing the
evaluation cylinders. -/
theorem zfcModel_internalPointwiseTopologyPresentation_iff_least (Z : ZFCModel)
    {omega states coordinates scalarOpens opens : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) :
    IsInternalPointwiseTopologyPresentation Z.1 omega states coordinates scalarOpens opens ↔
      IsInternalTopology Z.1 states opens ∧
      ContainsInternalEvaluationCylinders Z.1 states coordinates scalarOpens opens ∧
      ∀ candidate : Z.1.Carrier, IsInternalTopology Z.1 states candidate →
        ContainsInternalEvaluationCylinders Z.1 states coordinates scalarOpens candidate →
        InternalSubset Z.1 opens candidate := by
  obtain ⟨other, hOther, hOtherTop⟩ :=
    zfcModel_internalPointwiseTopology Z omega states coordinates scalarOpens hOmega
  constructor
  · intro hPointwise
    have hEq : opens = other :=
      zfcModel_internalPointwiseTopologyPresentation_unique Z hPointwise hOther
    refine ⟨hEq.symm ▸ hOtherTop,
      zfcModel_internalPointwiseTopology_containsEvaluationCylinders Z hOmega hPointwise, ?_⟩
    intro candidate hCandidate hCylinders
    exact zfcModel_internalPointwiseTopology_least Z hOmega hPointwise hCandidate hCylinders
  · rintro ⟨hTop, hCylinders, hLeast⟩
    have hOtherCylinders :=
      zfcModel_internalPointwiseTopology_containsEvaluationCylinders Z hOmega hOther
    have hInOther := hLeast other hOtherTop hOtherCylinders
    have hInOpens := zfcModel_internalPointwiseTopology_least Z hOmega hOther hTop hCylinders
    have hEq : opens = other :=
      Z.2.extensionality opens other fun u => ⟨hInOther u, hInOpens u⟩
    exact hEq.symm ▸ hOther

end Papers.DixmierSpectra260926319v2.Certificate
