module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelQuotientRestriction
public import Papers.DixmierSpectra260926319v2.Certificate.OrbitClosureSelector
public import Papers.DixmierSpectra260926319v2.Certificate.GoodOrbitClosureCategory
public import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# The retained residual action and its closure labels

The active residual carries the subspace action of the refined whole
presentation. Its closed orbit cover is the restriction of the retained
cover. A continuous old label on the residual then descends to the good
orbit closures by evaluating at a Borel dense-orbit representative.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

variable {G X : Type*} [Group G] [MulAction G X]

theorem mem_orbit_subMulAction_iff (U : SubMulAction G X) (x y : U) :
    y ∈ MulAction.orbit G x ↔ y.val ∈ MulAction.orbit G x.val := by
  simp only [MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g, h⟩ => ⟨g, congrArg Subtype.val h⟩,
    fun ⟨g, h⟩ => ⟨g, Subtype.ext h⟩⟩

/-- Restrict every piece of the same closed cover to the invariant subspace. -/
def ClosedOrbitCover.restrictToSubMulAction [TopologicalSpace X]
    (K : ClosedOrbitCover G X) (U : SubMulAction G X) : ClosedOrbitCover G U where
  piece n := (fun p : U × U => (p.1.val, p.2.val)) ⁻¹' K.piece n
  closed_piece n := (K.closed_piece n).preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  covers x y := (mem_orbit_subMulAction_iff U x y).trans (K.covers x.val y.val)

theorem continuousSMul_subMulAction [TopologicalSpace G] [TopologicalSpace X]
    [ContinuousSMul G X] (U : SubMulAction G X) : ContinuousSMul G U := by
  refine ⟨?_⟩
  have h : Continuous (fun p : G × U => p.1 • p.2.val) :=
    continuous_smul.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  exact h.subtype_mk (fun p => U.smul_mem' p.1 p.2.property)

section Residual

variable [MeasurableSpace X] [StandardBorelSpace X]
    (P : BorelQuotientPresentation X) (H : Set (Quotient P.relation))
    (hOrbit : ∀ (g : G) (x : X), P.relation.r x (g • x))

/-- The preimage of the quotient residual as an invariant subspace. -/
def activeResidualSubMulAction : SubMulAction G X where
  carrier := P.quotientMap ⁻¹' Hᶜ
  smul_mem' g {x} hx := by
    change P.quotientMap (g • x) ∈ Hᶜ
    exact P.quotientMap_eq_iff.mpr (hOrbit g x) ▸ hx

theorem activeResidual_polish [TopologicalSpace X] [PolishSpace X]
    (hRes : IsClopen (P.quotientMap ⁻¹' Hᶜ)) :
    PolishSpace (activeResidualSubMulAction P H hOrbit) :=
  hRes.isClosed.polishSpace

theorem activeResidual_quotientOrbit (hH : MeasurableSet H)
    (hRel : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    (x y : activeResidualSubMulAction P H hOrbit) :
    letI : StandardBorelSpace (P.quotientMap ⁻¹' Hᶜ : Set X) :=
      (P.measurable_quotientMap hH.compl).standardBorel
    (P.restrict (P.measurable_quotientMap hH.compl)).relation.r x y ↔
      y ∈ MulAction.orbit G x := by
  letI : StandardBorelSpace (P.quotientMap ⁻¹' Hᶜ : Set X) :=
    (P.measurable_quotientMap hH.compl).standardBorel
  exact (P.restrict_rel_iff _ x y).trans ((hRel x.val y.val).trans
    (mem_orbit_subMulAction_iff (activeResidualSubMulAction P H hOrbit) x y).symm)

end Residual

/-- Descend the continuous invariant old label to each good closure.
The factor takes the same value at every point of the closed carrier. -/
theorem exists_measurable_goodClosureLabelFactor
    {T : Type*} [TopologicalSpace G] [tX : TopologicalSpace X] [PolishSpace X]
    [ContinuousSMul G X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace T] [T1Space T] [MeasurableSpace T] [BorelSpace T]
    (label : X → T) (hc : Continuous label)
    (hInv : ∀ (g : G) (x : X), label (g • x) = label x) :
    ∃ r : GoodOrbitClosure G tX → T, Measurable r ∧
      ∀ (C : GoodOrbitClosure G tX) (x : X), x ∈ C.val → r C = label x := by
  obtain ⟨rep, hRep, hClosure⟩ := exists_measurable_denseOrbitRepresentative (G := G) (X := X)
  refine ⟨label ∘ rep, hc.measurable.comp hRep, ?_⟩
  intro C x hx
  exact (invariantContinuous_eq_on_orbitClosure label hc hInv ((hClosure C).symm ▸ hx)).symm

end Papers.DixmierSpectra260926319v2.Certificate
