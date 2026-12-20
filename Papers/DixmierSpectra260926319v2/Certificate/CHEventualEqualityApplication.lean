module

public import Papers.DixmierSpectra260926319v2.Certificate.CHCountableOrdinaryQuotientEquivalence

/-!
# Normalization of an Fσ Polish orbit quotient under CH

The original continuous action and its closed orbit cover give the
packaged realization used by the existing eventual-equality theorem.
The conclusion concerns the original quotient Borel sigma-algebras.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

universe u

/-- Theorem E and the normalization clause of the quotient-Borel isomorphism
theorem (TeX 252–262 and 3914–3923), applied to a continuous Polish action
with nonsmooth Fσ orbit relation on its original Borel presentation. -/
theorem nonempty_measurableQuotientEquiv_eventualEquality_of_CH_fsigma
    {G X : Type u} [Group G] [MulAction G X]
    [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X]
    [MeasurableSpace X] [BorelSpace X]
    (P : BorelQuotientPresentation X) (hP : ¬ QuotientHasBorelClassifier P)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    (hFσ : ∃ C : Set (Set (X × X)), C.Countable ∧ (∀ A ∈ C, IsClosed A) ∧
      {p : X × X | p.2 ∈ MulAction.orbit G p.1} = ⋃₀ C)
    (hCH : (Cardinal.continuum : Cardinal.{u}) = Cardinal.aleph 1) :
    Nonempty (Quotient P.relation ≃ᵐ Quotient eventualEqualityPresentation.relation) := by
  obtain ⟨C, hCount, hClosed, hUnion⟩ := hFσ
  have hCover (x y : X) : y ∈ MulAction.orbit G x ↔ (x, y) ∈ ⋃₀ C := by
    change (x, y) ∈ {p : X × X | p.2 ∈ MulAction.orbit G p.1} ↔ (x, y) ∈ ⋃₀ C
    rw [hUnion]
  obtain ⟨cover⟩ := nonempty_closedOrbitCover_of_countable_closedUnion C hCount hClosed hCover
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let realization : CHPolishOrbitRealization P :=
    ⟨G, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, CHRetainedActionTopology.ofCover cover,
      hOrbit⟩
  exact realization.nonempty_quotientEquiv_eventualEquality_of_CH hP hCH

end Papers.DixmierSpectra260926319v2.Certificate
