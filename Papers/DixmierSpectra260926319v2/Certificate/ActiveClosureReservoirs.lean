module

public import Papers.DixmierSpectra260926319v2.Certificate.UniformOrbitClosure
public import Papers.DixmierSpectra260926319v2.Certificate.ReservoirComparison

/-!
# Two canonical reservoirs in the active good closures

Fix complementary even-bit patterns in the uniform sampler. Each
resulting family has a classwise Borel embedding into the actual
orbit quotient. Their Borel ranges are disjoint and avoid the smooth
locally closed locus.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [SeparableSpace G]
  [tX : TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X]
  [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]

local notation "𝒟" => GoodOrbitClosure G tX
local notation "P₀" => parametrizedEventualEqualityPresentation

/-- The two tagged families in every good closure, viewed as classwise
embeddings into the active orbit quotient. -/
theorem exists_activeClosureReservoirs
    (P : BorelQuotientPresentation X) (K : ClosedOrbitCover G X)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x) :
    letI : StandardBorelSpace 𝒟 := standardBorelSpace_goodOrbitClosure K
    ∃ J₀ J₁ : ClasswiseBorelEmbedding (P₀ 𝒟) P,
      Disjoint (range J₀.map) (range J₁.map) ∧
      (∀ C a, closure (MulAction.orbit G (J₀.forwardLift (C, a))) = C.val) ∧
      (∀ C a, closure (MulAction.orbit G (J₁.forwardLift (C, a))) = C.val) ∧
      Disjoint (P.quotientMap '' locallyClosedOrbitLocus G) (range J₀.map) ∧
      Disjoint (P.quotientMap '' locallyClosedOrbitLocus G) (range J₁.map) := by
  letI : StandardBorelSpace 𝒟 := standardBorelSpace_goodOrbitClosure K
  obtain ⟨_, f, hf, _, _, hClosure, hReduce, _⟩ := uniformOrbitClosure K
  let tag (b : Bool) (p : 𝒟 × (ℕ → Bool)) := (p.1, fixedEvenBits b p.2)
  let g (b : Bool) (p : 𝒟 × (ℕ → Bool)) : X := (f (tag b p)).val
  have hg (b : Bool) : Measurable (g b) :=
    measurable_subtype_coe.comp (hf.comp (measurable_fst.prodMk
      ((measurable_fixedEvenBits b).comp measurable_snd)))
  have hSame (b : Bool) (p q : 𝒟 × (ℕ → Bool)) :
      (P₀ 𝒟).relation.r p q ↔ P.relation.r (g b p) (g b q) := by
    refine Iff.trans ?_ ((hReduce (tag b p) (tag b q)).trans (hOrbit _ _).symm)
    change (p.1 = q.1 ∧ beckerKechrisE0 p.2 q.2) ↔
      (p.1 = q.1 ∧ beckerKechrisE0 (fixedEvenBits b p.2) (fixedEvenBits b q.2))
    simp only [fixedEvenBits_eventualEquality, eq_self, true_and]
  obtain ⟨J₀, hJ₀⟩ := classwiseBorelEmbedding_with_forwardLift_of_countable_reduction
    (P₀ 𝒟) P (g false) (hg false) (hSame false) (countable_parametrizedEventualEquality_class 𝒟)
  obtain ⟨J₁, hJ₁⟩ := classwiseBorelEmbedding_with_forwardLift_of_countable_reduction
    (P₀ 𝒟) P (g true) (hg true) (hSame true) (countable_parametrizedEventualEquality_class 𝒟)
  have hAvoid (b : Bool) (J : ClasswiseBorelEmbedding (P₀ 𝒟) P)
      (hJ : J.forwardLift = g b) :
      Disjoint (P.quotientMap '' locallyClosedOrbitLocus G) (range J.map) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨q, hq⟩
    obtain ⟨p, rfl⟩ := (P₀ 𝒟).quotientMap_surjective q
    have hRel : x ∈ MulAction.orbit G (g b p) := (hOrbit _ _).mp
      (P.quotientMap_eq_iff.mp ((congrArg P.quotientMap (congrFun hJ p)).symm.trans
        ((J.forwardLift_quotient p).trans hq)))
    obtain ⟨u, rfl⟩ := MulAction.mem_orbit_iff.mp hRel
    exact (f (tag b p)).property ((smul_mem_locallyClosedOrbitLocus_iff u (g b p)).mp hx)
  refine ⟨J₀, J₁, ?_, ?_, ?_, hAvoid false J₀ hJ₀, hAvoid true J₁ hJ₁⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨q, hq⟩ ⟨q', hq'⟩
    obtain ⟨p, rfl⟩ := (P₀ 𝒟).quotientMap_surjective q
    obtain ⟨p', rfl⟩ := (P₀ 𝒟).quotientMap_surjective q'
    have hEq : P.quotientMap (g false p) = P.quotientMap (g true p') := by
      rw [← hJ₀, ← hJ₁, J₀.forwardLift_quotient, J₁.forwardLift_quotient, hq, hq']
    have h := (hReduce (tag false p) (tag true p')).mpr
      ((hOrbit _ _).mp (P.quotientMap_eq_iff.mp hEq))
    exact Bool.false_ne_true ((fixedEvenBits_eventualEquality _ _ _ _).mp h.2).1
  · intro C a
    rw [hJ₀]
    exact hClosure C (fixedEvenBits false a)
  · intro C a
    rw [hJ₁]
    exact hClosure C (fixedEvenBits true a)

end Papers.DixmierSpectra260926319v2.Certificate
