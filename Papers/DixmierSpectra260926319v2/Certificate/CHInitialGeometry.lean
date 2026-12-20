module

public import Papers.DixmierSpectra260926319v2.Certificate.CHStageGeometry
public import Papers.DixmierSpectra260926319v2.Certificate.CHInitialStage
public import Papers.DixmierSpectra260926319v2.Certificate.CHStageRelabeling

/-!
# The geometric initial stage

The initial core and its reservoir use a singleton label. Relabel it
with a singleton in the universe of the history and retain exactly the
two supplied action topologies.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

universe u

/-- Start the history of two nonsmooth orbit quotients with singleton
labels and the original action topologies and covers. -/
theorem exists_CHInitialGeometry
    {G J : Type*} {X Y : Type u}
    [Group G] [MulAction G X] [TopologicalSpace G] [TopologicalSpace.SeparableSpace G]
    [Group J] [MulAction J Y] [TopologicalSpace J] [TopologicalSpace.SeparableSpace J]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y)
    (left : CHRetainedActionTopology G X) (right : CHRetainedActionTopology J Y)
    (hP : ¬ QuotientHasBorelClassifier P) (hR : ¬ QuotientHasBorelClassifier R)
    (hOrbitP : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    (hOrbitR : ∀ x y : Y, R.relation.r x y ↔ y ∈ MulAction.orbit J x) :
    ∃ a : CHStagePackage P R, ∃ geo : CHStageGeometry (G := G) (J := J) a,
      geo.left = left ∧ geo.right = right ∧ Subsingleton a.labels := by
  letI : TopologicalSpace X := left.topology
  letI : PolishSpace X := left.polish
  letI : ContinuousSMul G X := left.action
  letI : BorelSpace X := left.borel
  letI : TopologicalSpace Y := right.topology
  letI : PolishSpace Y := right.polish
  letI : ContinuousSMul J Y := right.action
  letI : BorelSpace Y := right.borel
  obtain ⟨initial⟩ := exists_initialCHQuotientStage P R left.cover right.cover hP hR hOrbitP hOrbitR
  let e : PUnit.{1} ≃ᵐ PUnit.{u + 1} := MeasurableEquiv.ofUniqueOfUnique _ _
  let a := CHStagePackage.ofStage (initial.relabel e)
  exact ⟨a, CHStageGeometry.ofActions a left right, rfl, rfl,
    inferInstanceAs (Subsingleton PUnit.{u + 1})⟩

end Papers.DixmierSpectra260926319v2.Certificate
