module

public import Papers.DixmierSpectra260926319v2.Certificate.PublishedResults
public import Papers.DixmierSpectra260926319v2.PaperCantorBernsteinLifts
public import Toolkit.Foundations.Topology.FeldmanMoore
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.Instances.Nat

/-!
# Topological realizations of countable Borel equivalence relations

The Feldman–Moore theorem supplies a Borel action on the existing representative space. The
subsequent proof equips its countable group with the discrete Polish topology, applies the theorem
of Becker and Kechris, and shows that the original relation is a countable union of closed sets.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

/--
A countable group acting Borelly on the given carrier, with orbit relation `E`.
The group is given the discrete σ-algebra. Its carrier can be taken in `Type` because a
countable group can be transported to a subset of the natural numbers.
-/
structure CountableBorelActionPresentation
    (X : Type*) [MeasurableSpace X] (E : Setoid X) where
  G : Type
  group : Group G
  countable : Countable G
  action : letI : Group G := group
           MulAction G X
  borel_action : letI : Group G := group
                 letI : MulAction G X := action
                 letI : MeasurableSpace G := ⊤
                 Measurable (fun gx : G × X ↦ gx.1 • gx.2)
  orbit_iff : letI : Group G := group
              letI : MulAction G X := action
              ∀ x y : X, E.r x y ↔ beckerKechrisOrbitRelation (G := G) x y

/--
The Feldman–Moore theorem as stated in A. S. Kechris, *The Theory of Countable Borel
Equivalence Relations*, Cambridge Tracts in Mathematics 234, §2.2, Theorem 2.3,
printed p. 5, DOI 10.1017/9781009562256.

A countable Borel equivalence relation on a standard Borel space is the orbit relation
of a Borel action of a countable group. The paper uses this at TeX 4337–4340. It is proved in
`Toolkit.Foundations.Topology.FeldmanMoore`.
-/
theorem kechrisCBER_theorem_2_3_feldmanMoore
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (P : BorelQuotientPresentation X)
    (hCountable : ∀ x : X, Set.Countable {y | P.relation.r x y}) :
    Nonempty (CountableBorelActionPresentation X P.relation) := by
  obtain ⟨φ, hφ, h⟩ := Toolkit.Foundations.Topology.exists_freeGroup_action_of_countable_classes
    P.relation P.relation_measurable hCountable
  let action : MulAction (FreeGroup ℕ) X := MulAction.compHom X φ
  have : Countable (FreeGroup ℕ) :=
    Function.Surjective.countable (f := FreeGroup.mk (α := ℕ))
      Quot.mk_surjective
  exact ⟨{
    G := FreeGroup ℕ
    group := inferInstance
    countable := this
    action := action
    borel_action := by
      let _ : MeasurableSpace (FreeGroup ℕ) := ⊤
      exact measurable_from_prod_countable_right fun w ↦ hφ w
    orbit_iff := h }⟩

private theorem polishSpace_of_countable_discrete (A : Type*)
    [Countable A] [TopologicalSpace A] [DiscreteTopology A] : PolishSpace A := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat A
  have hClosed : Topology.IsClosedEmbedding f :=
    .of_continuous_injective_isClosedMap continuous_of_discreteTopology hf
      (fun s _ ↦ isClosed_discrete (f '' s))
  exact hClosed.polishSpace

/--
The realization step in the CH corollary, TeX 4337–4346. The same setoid is a countable
union of closed sets in a Polish topology inducing the given Borel structure. The quotient
σ-algebra obtained from that topology agrees with the original quotient σ-algebra.
-/
theorem countableBorelRelation_exists_compatiblePolish_closedUnion
    {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
    (P : BorelQuotientPresentation X)
    (hCountable : ∀ x : X, Set.Countable {y | P.relation.r x y}) :
    ∃ tX : TopologicalSpace X,
      @PolishSpace X tX ∧ @borel X tX = mX ∧
      @Quotient.instMeasurableSpace X P.relation (@borel X tX) =
        @Quotient.instMeasurableSpace X P.relation mX ∧
      (letI : TopologicalSpace X := tX
       ∃ C : Set (Set (X × X)), C.Countable ∧ (∀ s ∈ C, IsClosed s) ∧
         {p : X × X | P.relation.r p.1 p.2} = ⋃₀ C) := by
  obtain ⟨R⟩ := kechrisCBER_theorem_2_3_feldmanMoore P hCountable
  letI : Group R.G := R.group
  letI : Countable R.G := R.countable
  letI : MulAction R.G X := R.action
  letI : TopologicalSpace R.G := ⊥
  letI : DiscreteTopology R.G := discreteTopology_bot R.G
  letI : PolishSpace R.G := polishSpace_of_countable_discrete R.G
  letI : MeasurableSpace R.G := ⊤
  letI : BorelSpace R.G := ⟨borel_eq_top_of_discrete.symm⟩
  obtain ⟨tX, hPolish, hBorel, _, hCover⟩ :=
    countableBorelOrbitRelation_polishClosedUnion (G := R.G) R.borel_action
  refine ⟨tX, hPolish, hBorel,
    congrArg (fun m ↦ @Quotient.instMeasurableSpace X P.relation m) hBorel, ?_⟩
  letI : TopologicalSpace X := tX
  obtain ⟨C, hC, hClosed, hUnion⟩ := hCover
  have hRelation : {p : X × X | P.relation.r p.1 p.2} =
      {p : X × X | beckerKechrisOrbitRelation (G := R.G) p.1 p.2} :=
    Set.ext fun p ↦ R.orbit_iff p.1 p.2
  exact ⟨C, hC, hClosed, hRelation.trans hUnion⟩

end Papers.DixmierSpectra260926319v2.Certificate

end
