module

public import Papers.DixmierSpectra260926319v2.Certificate.SmoothHullJoin
public import Papers.DixmierSpectra260926319v2.Certificate.ClopenResidualClosure
public import Mathlib.Topology.LocallyClosed

/-!
# The residual at a countable limit

The topology is the join of the retained topologies. Every earlier
core is open in the join, so the complement of their union is a closed
Polish invariant subspace. The smooth-hull join identity excludes
locally closed orbits from that subspace.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Topology TopologicalSpace

variable {G X : Type*} [Group G] [MulAction G X] [tG : TopologicalSpace G]
  [tBase : TopologicalSpace X] [PolishSpace X]
  [mX : MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]

/-- The joined residual of an increasing collection of earlier cores,
each captured by a later clopen test, carries the restricted closed
orbit cover and has no locally closed orbit. -/
theorem countableJoin_residual_withoutLocallyClosedOrbits
    (P : BorelQuotientPresentation X) (K : ClosedOrbitCover G X)
    (hOrbit : ∀ (g : G) x, P.relation.r x (g • x))
    (t : ℕ → TopologicalSpace X) (hPolish : ∀ n, @PolishSpace X (t n))
    (hRefines : ∀ n, t n ≤ tBase) (hIncreasing : Antitone t)
    (hAction : ∀ n, @ContinuousSMul G X (inferInstance : SMul G X) tG (t n))
    (H : ℕ → Set (Quotient P.relation))
    (hClopen : ∀ n, ∃ m, @IsClopen X (t m) (P.quotientMap ⁻¹' H n))
    (hCaptured : ∀ n x, x ∈ @locallyClosedOrbitLocus G X _ _ (t n) →
      P.quotientMap x ∈ ⋃ k, H k) :
    let U := activeResidualSubMulAction P (⋃ n, H n) hOrbit
    let tU := TopologicalSpace.induced (Subtype.val : U → X) (iInf t)
    iInf t ≤ tBase ∧ @PolishSpace X (iInf t) ∧ @BorelSpace X (iInf t) mX ∧
      @ContinuousSMul G X (inferInstance : SMul G X) tG (iInf t) ∧
      @IsClosed X (iInf t) (P.quotientMap ⁻¹' (⋃ n, H n)ᶜ) ∧
      @PolishSpace U tU ∧ @BorelSpace U tU inferInstance ∧
      @ContinuousSMul G U (inferInstance : SMul G U) tG tU ∧
      ∃ KU : @ClosedOrbitCover G U _ _ tU,
        (∀ n, @ClosedOrbitCover.piece G U _ _ tU KU n =
          (fun p : U × U => (p.1.val, p.2.val)) ⁻¹' (@ClosedOrbitCover.piece G X _ _ tBase K n)) ∧
        @locallyClosedOrbitLocus G U _ _ tU = ∅ := by
  obtain ⟨hRefine, hJoinPolish, hBorelEq, hJoinAction, hLocusEq⟩ :=
    smoothHull_countable_join tBase t (inferInstance : @PolishSpace X tBase)
      hPolish hRefines hIncreasing hAction K
  have hBaseBorel : mX = @borel X tBase := @BorelSpace.measurable_eq X tBase mX inferInstance
  have hBorel : @BorelSpace X (iInf t) mX :=
    @BorelSpace.mk X (iInf t) mX (hBaseBorel.trans hBorelEq.symm)
  let K' := K.refine hRefine
  letI : TopologicalSpace X := iInf t
  letI : PolishSpace X := hJoinPolish
  letI : BorelSpace X := hBorel
  letI : ContinuousSMul G X := hJoinAction
  let U := activeResidualSubMulAction P (⋃ n, H n) hOrbit
  have hOpen : IsOpen (P.quotientMap ⁻¹' (⋃ n, H n)) := by
    rw [preimage_iUnion]
    refine isOpen_iUnion fun n => ?_
    obtain ⟨m, h⟩ := hClopen n
    exact @IsOpen.mono X (iInf t) (t m) (P.quotientMap ⁻¹' H n) h.2 (iInf_le t m)
  have hClosed : IsClosed (P.quotientMap ⁻¹' (⋃ n, H n)ᶜ) := by
    simpa only [preimage_compl] using hOpen.isClosed_compl
  letI : PolishSpace U := hClosed.polishSpace
  letI : ContinuousSMul G U := continuousSMul_subMulAction U
  let KU := K'.restrictToSubMulAction U
  refine ⟨hRefine, hJoinPolish, hBorel, hJoinAction, hClosed, inferInstance, inferInstance,
    inferInstance, KU, fun _ => rfl, ?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hImage : (Subtype.val : U → X) '' MulAction.orbit G x = MulAction.orbit G x.val := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (mem_orbit_subMulAction_iff U x z).mp hz
    · intro hy
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hy
      exact ⟨g • x, MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩, rfl⟩
  have hRangeEq : range (Subtype.val : U → X) = P.quotientMap ⁻¹' (⋃ n, H n)ᶜ := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact z.property
    · intro hy
      exact ⟨⟨y, hy⟩, rfl⟩
  have hRange : IsClosed (range (Subtype.val : U → X)) := by
    rw [hRangeEq]
    exact hClosed
  have hX : x.val ∈ locallyClosedOrbitLocus G := by
    change IsLocallyClosed (MulAction.orbit G x.val)
    rw [← hImage]
    exact (show IsLocallyClosed (MulAction.orbit G x) from hx).image
      IsInducing.subtypeVal hRange.isLocallyClosed
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hLocusEq ▸ hX)
  exact x.property (hCaptured n x.val hn)

end Papers.DixmierSpectra260926319v2.Certificate
