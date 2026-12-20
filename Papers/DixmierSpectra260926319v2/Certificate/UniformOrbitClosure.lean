module

public import Papers.DixmierSpectra260926319v2.Certificate.UniformOrbitFusionReduction
public import Papers.DixmierSpectra260926319v2.Certificate.GoodOrbitClosureRecognition
public import Papers.DixmierSpectra260926319v2.Certificate.GoodOrbitClosureStandardBorel

/-!
# Uniform reductions on orbit closures

The branch limits give the representative injection of TeX 3600–3718. The
target is the complement of the locally closed orbit locus. The countable
source relation supplies the quotient embedding and its measurable inverse.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Topology TopologicalSpace

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [SeparableSpace G]
  [t : TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X] [MeasurableSpace X] [BorelSpace X]

local notation "𝒟" => GoodOrbitClosure G t
local notation "𝒴" => ((locallyClosedOrbitLocus G : Set X)ᶜ : Set X)

/-- The orbit relation restricted to the nonsmooth locus used by the fusion. -/
def nonlocalOrbitPresentation (K : ClosedOrbitCover G X) :
    letI : StandardBorelSpace 𝒴 := (measurableSet_locallyClosedOrbitLocus K).compl.standardBorel
    BorelQuotientPresentation 𝒴 := by
  letI : StandardBorelSpace 𝒴 := (measurableSet_locallyClosedOrbitLocus K).compl.standardBorel
  refine { relation := ⟨fun x y ↦ y.val ∈ MulAction.orbit G x.val, ?_⟩
           relation_measurable := ?_ }
  · constructor
    · intro x
      exact MulAction.mem_orbit_self x.val
    · intro x y h
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 h
      exact MulAction.mem_orbit_iff.2 ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
    · intro x y z hxy hyz
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 hxy
      obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.1 hyz
      exact MulAction.mem_orbit_iff.2 ⟨h * g, by rw [mul_smul, hg, hh]⟩
  · let pieces (n : ℕ) : Set (𝒴 × 𝒴) := {p | (p.1.val, p.2.val) ∈ K.piece n}
    have hPieces : {p : 𝒴 × 𝒴 | p.2.val ∈ MulAction.orbit G p.1.val} = ⋃ n, pieces n := by
      ext p
      change p.2.val ∈ MulAction.orbit G p.1.val ↔ p ∈ ⋃ n, pieces n
      rw [Set.mem_iUnion]
      exact K.covers p.1.val p.2.val
    change MeasurableSet {p : 𝒴 × 𝒴 | p.2.val ∈ MulAction.orbit G p.1.val}
    rw [hPieces]
    have hPair : Measurable (fun p : 𝒴 × 𝒴 ↦ (p.1.val, p.2.val)) :=
      (measurable_subtype_coe.comp measurable_fst).prodMk
        (measurable_subtype_coe.comp measurable_snd)
    exact MeasurableSet.iUnion fun n ↦ hPair (K.closed_piece n).measurableSet

/-- The closed-set recognition, the Borel representative injection, and the
classwise Borel embedding for the uniform orbit-closure lemma. -/
theorem uniformOrbitClosure (K : ClosedOrbitCover G X) :
    letI : StandardBorelSpace 𝒟 := standardBorelSpace_goodOrbitClosure K
    letI : StandardBorelSpace 𝒴 := (measurableSet_locallyClosedOrbitLocus K).compl.standardBorel
    MeasurableSet (goodEffrosClosures G : Set (Closeds X)) ∧
    ∃ f : 𝒟 × (ℕ → Bool) → 𝒴, Measurable f ∧ Function.Injective f ∧
      (∀ C, Continuous (fun a ↦ (f (C, a)).val)) ∧
      (∀ C a, closure (MulAction.orbit G (f (C, a)).val) = C.val) ∧
      (∀ p q, (p.1 = q.1 ∧ beckerKechrisE0 p.2 q.2) ↔
        (nonlocalOrbitPresentation K).relation.r (f p) (f q)) ∧
      ∃ e : ClasswiseBorelEmbedding (parametrizedEventualEqualityPresentation 𝒟)
        (nonlocalOrbitPresentation K), e.forwardLift = f := by
  letI : StandardBorelSpace 𝒟 := standardBorelSpace_goodOrbitClosure K
  letI : StandardBorelSpace 𝒴 := (measurableSet_locallyClosedOrbitLocus K).compl.standardBorel
  letI := upgradeIsCompletelyMetrizable X
  obtain ⟨F, hF, hCont, hInj, hClosure, hReduce⟩ := exists_uniformOrbitFusionReduction K
  have hNonlocal (p : 𝒟 × (ℕ → Bool)) : F p ∈ 𝒴 := by
    intro hLocal
    obtain ⟨x, hx, hC⟩ := p.1.property
    have hOrbit := orbit_eq_of_closure_eq_of_isLocallyClosed
      (show IsLocallyClosed (MulAction.orbit G (F p)) from hLocal)
      ((hClosure p.1 p.2).trans hC)
    apply hx
    change IsLocallyClosed (MulAction.orbit G x)
    exact hOrbit ▸ (show IsLocallyClosed (MulAction.orbit G (F p)) from hLocal)
  let f (p : 𝒟 × (ℕ → Bool)) : 𝒴 := ⟨F p, hNonlocal p⟩
  have hf : Measurable f := hF.subtype_mk
  have hinj : Function.Injective f := by
    rintro ⟨C, a⟩ ⟨D, b⟩ h
    have hEq : F (C, a) = F (D, b) := congrArg Subtype.val h
    have hOrbits : closure (MulAction.orbit G (F (C, a))) =
        closure (MulAction.orbit G (F (D, b))) := by rw [hEq]
    have hParam : C = D := Subtype.ext ((hClosure C a).symm.trans (hOrbits.trans (hClosure D b)))
    subst D
    exact Prod.ext rfl (hInj C hEq)
  have hRel (p q : 𝒟 × (ℕ → Bool)) :
      (p.1 = q.1 ∧ beckerKechrisE0 p.2 q.2) ↔
        (nonlocalOrbitPresentation K).relation.r (f p) (f q) := hReduce p q
  exact ⟨measurableSet_goodEffrosClosures K, f, hf, hinj, hCont, hClosure, hRel,
    classwiseBorelEmbedding_with_forwardLift_of_countable_reduction
      (parametrizedEventualEqualityPresentation 𝒟) (nonlocalOrbitPresentation K)
      f hf hRel (countable_parametrizedEventualEquality_class 𝒟)⟩

/-- Two outputs over the same orbit closure have equal values under any
continuous invariant coordinate. -/
theorem uniformOrbitClosure_preservesInvariant {Z : Type*} [TopologicalSpace Z] [T1Space Z]
    {a b : X} (hClosure : closure (MulAction.orbit G a) = closure (MulAction.orbit G b))
    (z : X → Z) (hz : Continuous z) (hInv : ∀ (g : G) (x : X), z (g • x) = z x) :
    z a = z b :=
  invariantContinuous_eq_on_orbitClosure z hz hInv
    (hClosure ▸ subset_closure (MulAction.mem_orbit_self a))

end Papers.DixmierSpectra260926319v2.Certificate

end
