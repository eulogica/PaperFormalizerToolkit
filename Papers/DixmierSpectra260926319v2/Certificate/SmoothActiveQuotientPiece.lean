module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelQuotientRestriction
public import Papers.DixmierSpectra260926319v2.Certificate.SmoothHullWitness

/-!
# The smooth piece of the active quotient

The locally closed orbit locus is saturated and Borel. Its quotient image
inherits a measurable injective classifier from the basis-hit classifier
on its representatives.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
  [MeasurableSpace X] [StandardBorelSpace X]

/-- The locally closed orbit locus is saturated for the active relation. -/
theorem locallyClosedOrbitLocus_saturated (P : BorelQuotientPresentation X)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x) :
    ∀ ⦃x y : X⦄, P.relation.r x y →
      x ∈ (locallyClosedOrbitLocus G : Set X) → y ∈ locallyClosedOrbitLocus G := by
  intro x y hxy hx
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp ((hOrbit x y).mp hxy)
  exact (smul_mem_locallyClosedOrbitLocus_iff g x).mpr hx

/-- The preimage of the smooth quotient piece is exactly the original locus. -/
theorem locallyClosedOrbitLocus_quotientImage_preimage (P : BorelQuotientPresentation X)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x) :
    P.quotientMap ⁻¹' (P.quotientMap '' (locallyClosedOrbitLocus G : Set X)) =
      locallyClosedOrbitLocus G := by
  ext x
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact locallyClosedOrbitLocus_saturated P hOrbit (P.quotientMap_eq_iff.mp hyx) hy
  · intro hx
    exact ⟨x, hx, rfl⟩

variable [TopologicalSpace G] [SeparableSpace G] [PolishSpace X]
  [ContinuousSMul G X] [BorelSpace X]

/-- The smooth locus in the actual active quotient is measurable and has
a measurable injection into the standard Borel space of basis-hit codes. -/
theorem locallyClosedOrbitLocus_quotientImage_has_borel_classifier
    (P : BorelQuotientPresentation X) (K : ClosedOrbitCover G X)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x) :
    let L := P.quotientMap '' (locallyClosedOrbitLocus G : Set X)
    MeasurableSet L ∧ StandardBorelSpace (countableBasis X → Bool) ∧
      ∃ classifier : L → (countableBasis X → Bool),
        Measurable classifier ∧ Function.Injective classifier := by
  let L := P.quotientMap '' (locallyClosedOrbitLocus G : Set X)
  have hS := measurableSet_locallyClosedOrbitLocus K
  have hL : MeasurableSet L :=
    P.measurableSet_quotient_iff.mpr
      (by rw [show P.quotientMap ⁻¹' L = locallyClosedOrbitLocus G from
            locallyClosedOrbitLocus_quotientImage_preimage P hOrbit]
          exact hS)
  obtain ⟨_, hCode, f, hf, hClassifies⟩ := locallyClosedOrbitLocus_has_borel_classifier K
  let R := P.restrict hS
  let F : Quotient R.relation → (countableBasis X → Bool) :=
    Quotient.lift f (fun x y h =>
      (hClassifies x y).mp ((hOrbit x.val y.val).mp ((P.restrict_rel_iff hS x y).mp h)))
  have hEval (x : (locallyClosedOrbitLocus G : Set X)) : F (R.quotientMap x) = f x := rfl
  have hF : Measurable F := by
    intro B hB
    apply R.measurableSet_quotient_iff.mpr
    change MeasurableSet ((F ∘ R.quotientMap) ⁻¹' B)
    rw [show F ∘ R.quotientMap = f from funext hEval]
    exact hf hB
  have hInj : Function.Injective F := by
    intro a b hab
    obtain ⟨x, rfl⟩ := R.quotientMap_surjective a
    obtain ⟨y, rfl⟩ := R.quotientMap_surjective b
    have hEq : f x = f y := (hEval x).symm.trans (hab.trans (hEval y))
    exact R.quotientMap_eq_iff.mpr ((P.restrict_rel_iff hS x y).mpr
      ((hOrbit x.val y.val).mpr ((hClassifies x y).mpr hEq)))
  let e : Quotient R.relation ≃ᵐ L :=
    P.restrictQuotientEquiv hS (locallyClosedOrbitLocus_saturated P hOrbit)
  exact ⟨hL, hCode, F ∘ e.symm, hF.comp e.symm.measurable, hInj.comp e.symm.injective⟩

end Papers.DixmierSpectra260926319v2.Certificate
