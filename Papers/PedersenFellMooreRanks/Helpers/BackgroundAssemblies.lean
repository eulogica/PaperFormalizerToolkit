module
public import Papers.PedersenFellMooreRanks.Helpers.PrimitiveKernelTopology
public import Papers.PedersenFellMooreRanks.Helpers.SectionEstimate
public import Papers.PedersenFellMooreRanks.Helpers.GroupRanks
public import Papers.PedersenFellMooreRanks.Helpers.OpenRestriction
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Background assemblies for the whole-paper coverage audit
New local proofs against the existing definitions and permitted source leaves.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks.BackgroundAssemblies

open Set

section PrimitiveKernel
variable (A : Type u) [NonUnitalCStarAlgebra A]

-- @node: primitiveKernel_isOpenMap
/-- [The map sending an irreducible representation class to its kernel sends open sets
in the unitary dual to open sets in the primitive spectrum](goal). -/
theorem primitiveKernel_isOpenMap : IsOpenMap (primitiveKernel A) := by
  intro U hU
  change IsOpen ((primitiveKernel A) ⁻¹' ((primitiveKernel A) '' U))
  have he : (primitiveKernel A) ⁻¹' ((primitiveKernel A) '' U) = U := by
    ext q
    constructor
    · rintro ⟨r, hr, he⟩
      have hk : algebraKernel r = algebraKernel q := by
        rw [← PrimitiveSpectrumBridge.kernel_carrier A r,
          ← PrimitiveSpectrumBridge.kernel_carrier A q, he]
      exact (inseparable_iff_forall_isOpen.mp
        (PrimitiveSpectrumBridge.inseparable_of_kernel_eq A hk) U hU).mp hr
    · intro hq
      exact ⟨q, hq, rfl⟩
  simpa only [he] using hU

-- @node: primitiveKernel_continuous_surjective_open
/-- [The kernel map from the unitary dual onto the primitive spectrum is continuous,
surjective, and open](goal). -/
theorem primitiveKernel_continuous_surjective_open :
    Continuous (primitiveKernel A) ∧ Function.Surjective (primitiveKernel A) ∧
      IsOpenMap (primitiveKernel A) :=
  ⟨(show Topology.IsCoinducing (primitiveKernel A) from ⟨rfl⟩).continuous,
    PrimitiveSpectrumBridge.kernel_surjective A, primitiveKernel_isOpenMap A⟩

-- @node: primitiveKernel_mem_closure_iff
/-- [A primitive ideal belongs to the closure of a set of primitive ideals exactly when
it contains every algebra element common to all ideals in that set](goal). -/
theorem primitiveKernel_mem_closure_iff (P : PrimitiveSpectrum A)
    (S : Set (PrimitiveSpectrum A)) :
    P ∈ closure S ↔ ∀ a : A,
      (∀ Q ∈ S, a ∈ (Q.1.ideal : Set A)) → a ∈ (P.1.ideal : Set A) := by
  obtain ⟨q, rfl⟩ := PrimitiveSpectrumBridge.kernel_surjective A P
  have hc : Continuous (primitiveKernel A) :=
    (primitiveKernel_continuous_surjective_open A).1
  have he := (primitiveKernel_isOpenMap A).preimage_closure_eq_closure_preimage hc S
  change q ∈ (primitiveKernel A) ⁻¹' closure S ↔ _
  rw [he, ← weaklyContained_iff_mem_closure A q ((primitiveKernel A) ⁻¹' S)]
  constructor
  · intro h a ha
    rw [PrimitiveSpectrumBridge.kernel_carrier]
    apply h a
    intro r hr
    rw [← PrimitiveSpectrumBridge.kernel_carrier A r]
    exact ha (primitiveKernel A r) hr
  · intro h a ha
    rw [← PrimitiveSpectrumBridge.kernel_carrier A q]
    apply h a
    intro Q hQ
    obtain ⟨r, rfl⟩ := PrimitiveSpectrumBridge.kernel_surjective A Q
    rw [PrimitiveSpectrumBridge.kernel_carrier]
    exact ha r hQ

end PrimitiveKernel

section Fell
variable {X : Type u} [TopologicalSpace X]

-- @node: fellSpace_of_locallyCompact_polish
/-- [Every locally compact Polish space is a Fell space: it is topologically distinguishable,
second countable, locally compact, and every closed subspace is a Baire space](goal). -/
theorem fellSpace_of_locallyCompact_polish [LocallyCompactSpace X] [PolishSpace X] :
    FellSpace X := by
  refine ⟨(inferInstance : T0Space X), (inferInstance : SecondCountableTopology X),
    (inferInstance : LocallyCompactSpace X), ?_⟩
  intro C hC
  let : PolishSpace C := hC.polishSpace
  infer_instance

-- @node: fellSpace_closed
/-- If [the ambient space is a Fell space](hyp:F) and [a subset is closed](hyp:hU),
then [that subset with its inherited topology is a Fell space](goal). -/
theorem fellSpace_closed (F : FellSpace X) (U : Set X) (hU : IsClosed U) :
    FellSpace U := by
  let : T0Space X := F.t0
  let : SecondCountableTopology X := F.secondCountable
  let : LocallyCompactSpace X := F.locallyCompact
  refine ⟨(inferInstance : T0Space U), (inferInstance : SecondCountableTopology U),
    hU.locallyCompactSpace, ?_⟩
  intro C hC
  have hImage : IsClosed ((Subtype.val : U → X) '' C) :=
    hU.isClosedEmbedding_subtypeVal.isClosedMap C hC
  let : BaireSpace ((Subtype.val : U → X) '' C) := F.hereditarilyBaire _ hImage
  exact (Topology.IsEmbedding.subtypeVal.homeomorphImage C).isOpenEmbedding.baireSpace

-- @node: preliminary_closed
/-- If [a space is preliminary for a given natural-number weight](hyp:hX) and
[a subset is closed](hyp:hU), then [the subset is preliminary for the restricted weight](goal). -/
theorem preliminary_closed (w : X → ℕ) (hX : PreliminarySpace X w)
    (U : Set X) (hU : IsClosed U) : PreliminarySpace U (fun x ↦ w x.1) := by
  obtain ⟨F, hw, hpos⟩ := hX.qualification
  let FU := fellSpace_closed F U hU
  exact ⟨⟨FU, ⟨weight_inequality_subtype _ hw.inequality U⟩, fun x ↦ hpos x.1⟩⟩

end Fell

section Moore
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

-- @node: moore_of_groupAlgebra_preliminary
/-- If [every irreducible representation of the full group C-star algebra is
finite-dimensional](hyp:hA), then [the group is a Moore group, meaning that every irreducible
unitary representation of the group is finite-dimensional](goal). -/
theorem moore_of_groupAlgebra_preliminary (hA : IsPreliminaryAlgebra (GroupAlgebra G)) :
    IsMooreGroup G := by
  intro π
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have hirr : (groupIntegratedRepresentation G π.1).IsIrreducible := by
    simpa only [groupIntegratedRepresentation] using
      (blackadarFullGroupCStarRepresentationStatement.{u} G).2 π.1 |>.mp π.2
  have hfd := hA ⟨groupIntegratedRepresentation G π.1, hirr⟩
  change FiniteDimensional ℂ π.1.H at hfd
  exact hfd

-- @node: moore_iff_groupAlgebra_preliminary
/-- [A locally compact Hausdorff topological group is a Moore group exactly when every
irreducible representation of its full group C-star algebra is finite-dimensional](goal). -/
theorem moore_iff_groupAlgebra_preliminary :
    IsMooreGroup G ↔ IsPreliminaryAlgebra (GroupAlgebra G) :=
  ⟨groupAlgebra_preliminary G, moore_of_groupAlgebra_preliminary G⟩

end Moore

section Ideals
variable (A : Type u) [NonUnitalCStarAlgebra A]

/-- For [a complex C-star algebra](hyp:A) and [a closed star ideal](hyp:I), the
[associated primitive-spectrum subset](goal) consists of the primitive ideals that do not
contain that closed ideal. -/
def primitiveIdealOpen (I : ClosedStarIdeal A) : Set (PrimitiveSpectrum A) :=
  {P | ¬ (I.ideal : Set A) ⊆ (P.1.ideal : Set A)}

-- @node: primitiveIdealOpen_isOpen
/-- [The primitive ideals that do not contain a given closed star ideal form an open
subset of the primitive spectrum](goal). -/
theorem primitiveIdealOpen_isOpen (I : ClosedStarIdeal A) :
    IsOpen (primitiveIdealOpen A I) := by
  change IsOpen ((primitiveKernel A) ⁻¹' primitiveIdealOpen A I)
  have he : (primitiveKernel A) ⁻¹' primitiveIdealOpen A I =
      ⋃ a : {a : A // a ∈ I.ideal}, kernelOpen (A := A) a.1 := by
    ext q
    simp only [Set.mem_preimage, primitiveIdealOpen, Set.mem_ofPred_eq,
      PrimitiveSpectrumBridge.kernel_carrier, Set.mem_iUnion, kernelOpen,
      Set.subset_def, not_forall]
    aesop
  rw [he]
  apply isOpen_iUnion
  intro a
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨a.1, rfl⟩

-- @node: background_idealOfDualSet_hull_eq_compl
/-- If [a subset of the unitary dual is open](hyp:hU), then [the representation classes
whose kernels contain its associated closed ideal are exactly the classes outside that
subset](goal). -/
theorem background_idealOfDualSet_hull_eq_compl
    (U : Set (AlgebraDual.{u, u} A)) (hU : IsOpen U) :
    {q | ((idealOfDualSet A U).ideal : Set A) ⊆ algebraKernel q} = Uᶜ := by
  have hcarrier := Classical.choose_spec (idealOfDualSet_exists A U)
  change ((idealOfDualSet A U).ideal : Set A) = _ at hcarrier
  ext q
  change (((idealOfDualSet A U).ideal : Set A) ⊆ algebraKernel q) ↔ q ∈ Uᶜ
  rw [hcarrier]
  change WeaklyContained q Uᶜ ↔ q ∈ Uᶜ
  rw [weaklyContained_iff_mem_closure A q Uᶜ, hU.isClosed_compl.closure_eq]

-- @node: primitiveIdealOpen_idealOfDualSet
/-- For any open subset of the primitive spectrum, [forming the closed ideal associated
with its inverse image in the unitary dual and then taking the corresponding primitive
open subset recovers the original open subset](goal). -/
theorem primitiveIdealOpen_idealOfDualSet (U : TopologicalSpace.Opens (PrimitiveSpectrum A)) :
    primitiveIdealOpen A (idealOfDualSet A ((primitiveKernel A) ⁻¹' (U : Set _))) = U := by
  ext P
  obtain ⟨q, rfl⟩ := PrimitiveSpectrumBridge.kernel_surjective A P
  have hc : Continuous (primitiveKernel A) :=
    (primitiveKernel_continuous_surjective_open A).1
  have hHull := background_idealOfDualSet_hull_eq_compl A
    ((primitiveKernel A) ⁻¹' (U : Set _)) (U.isOpen.preimage hc)
  have hq := congrArg (fun S : Set (AlgebraDual.{u, u} A) ↦ q ∈ S) hHull
  have hq' : ((idealOfDualSet A ((primitiveKernel A) ⁻¹' (U : Set _))).ideal : Set A) ⊆
      algebraKernel q ↔ primitiveKernel A q ∉ (U : Set (PrimitiveSpectrum A)) := by
    simpa only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage]
      using eq_iff_iff.mp hq
  change ¬ ((idealOfDualSet A ((primitiveKernel A) ⁻¹' (U : Set _))).ideal : Set A) ⊆
      ((primitiveKernel A q).1.ideal : Set A) ↔ primitiveKernel A q ∈ U
  rw [PrimitiveSpectrumBridge.kernel_carrier]
  simpa only [not_not, SetLike.mem_coe] using not_congr hq'

-- @node: idealOfDualSet_primitiveIdealOpen
/-- For any closed star ideal, [taking its corresponding primitive open subset, pulling
that subset back to the unitary dual, and forming the associated closed ideal recovers
the original ideal](goal). -/
theorem idealOfDualSet_primitiveIdealOpen (I : ClosedStarIdeal A) :
    idealOfDualSet A ((primitiveKernel A) ⁻¹' primitiveIdealOpen A I) = I := by
  apply PrimitiveSpectrumBridge.closedStarIdeal_ext A
  have hcarrier := Classical.choose_spec
    (idealOfDualSet_exists A ((primitiveKernel A) ⁻¹' primitiveIdealOpen A I))
  change ((idealOfDualSet A ((primitiveKernel A) ⁻¹' primitiveIdealOpen A I)).ideal : Set A) = _
    at hcarrier
  rw [hcarrier]
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, primitiveIdealOpen,
    PrimitiveSpectrumBridge.kernel_carrier, not_not]
  exact (blackadarClosedIdealHullKernelStatement A I a).symm

-- @node: closedIdealsEquivPrimitiveOpens
/-- For [a complex C-star algebra](hyp:A), the [bijection between closed star ideals and
open subsets of the primitive spectrum](goal) sends an ideal to the primitive ideals
that do not contain it; its inverse forms the closed ideal associated with the open
subset's inverse image in the unitary dual. -/
noncomputable def closedIdealsEquivPrimitiveOpens :
    ClosedStarIdeal A ≃ TopologicalSpace.Opens (PrimitiveSpectrum A) where
  toFun I := ⟨primitiveIdealOpen A I, primitiveIdealOpen_isOpen A I⟩
  invFun U := idealOfDualSet A ((primitiveKernel A) ⁻¹' (U : Set (PrimitiveSpectrum A)))
  left_inv I := idealOfDualSet_primitiveIdealOpen A I
  right_inv U := by
    apply TopologicalSpace.Opens.ext
    exact primitiveIdealOpen_idealOfDualSet A U

end Ideals

end Papers.PedersenFellMooreRanks.BackgroundAssemblies
