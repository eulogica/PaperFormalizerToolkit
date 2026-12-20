module

public import Papers.DixmierSpectra260926319v2.Certificate.ActiveClosureReservoirs
public import Papers.DixmierSpectra260926319v2.Certificate.ReceivingResidualReservoir
public import Papers.DixmierSpectra260926319v2.Certificate.ReservoirComparison

/-!
# Fresh reservoirs over the common limit path

Once a side's joined closure space has been identified with the common
limit label space, reparameterize both canonical closure copies. Their
representative lifts still have the closures prescribed by the labels.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

local notation "P₀" => parametrizedEventualEqualityPresentation

/-- Given the closure identification over the common label space, the
two disjoint copies and both representative lifts are indexed by that space. -/
theorem exists_limitLabelReservoirs
    {G X T : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [TopologicalSpace.SeparableSpace G]
    [tX : TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X]
    [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
    [MeasurableSpace T] [StandardBorelSpace T]
    (P : BorelQuotientPresentation X) (K : ClosedOrbitCover G X)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    (e : T ≃ᵐ GoodOrbitClosure G tX) :
    ∃ F W : ClasswiseBorelEmbedding (P₀ T) P,
      Disjoint (range F.map) (range W.map) ∧
      (∀ t a, closure (MulAction.orbit G (F.forwardLift (t, a))) = (e t).val) ∧
      ∀ t a, closure (MulAction.orbit G (W.forwardLift (t, a))) = (e t).val := by
  let C := GoodOrbitClosure G tX
  letI : StandardBorelSpace C := standardBorelSpace_goodOrbitClosure K
  obtain ⟨J₀, J₁, hDisjoint, hJ₀, hJ₁, _, _⟩ := exists_activeClosureReservoirs P K hOrbit
  obtain ⟨E, hForward, _⟩ := parametrizedEventualEquality_change_parameter
    (fun t : T => e t) (fun c : C => e.symm c) e.measurable e.symm.measurable e.apply_symm_apply
  let B := ClasswiseBorelEmbedding.ofClasswiseEquivalence E
  have hParam (p : T × (ℕ → Bool)) : (B.forwardLift p).1 = e p.1 := by
    have h := hForward ((P₀ T).quotientMap p)
    change parametrizedE0Label C (B.map ((P₀ T).quotientMap p)) =
      e (parametrizedE0Label T ((P₀ T).quotientMap p)) at h
    rw [← B.forwardLift_quotient] at h
    exact (parametrizedE0Label_quotientMap C (B.forwardLift p)).symm.trans
      (h.trans (congrArg (fun t : T => e t) (parametrizedE0Label_quotientMap T p)))
  have hClosure (J : ClasswiseBorelEmbedding (P₀ C) P)
      (hJ : ∀ c a, closure (MulAction.orbit G (J.forwardLift (c, a))) = c.val)
      (t : T) (a : ℕ → Bool) :
      closure (MulAction.orbit G ((J.comp B).forwardLift (t, a))) = (e t).val := by
    change closure (MulAction.orbit G (J.forwardLift (B.forwardLift (t, a)))) = _
    exact (hJ (B.forwardLift (t, a)).1 (B.forwardLift (t, a)).2).trans
      (congrArg (fun c : C => c.val) (hParam (t, a)))
  refine ⟨J₀.comp B, J₁.comp B, ?_, hClosure J₀ hJ₀, hClosure J₁ hJ₁⟩
  apply Set.disjoint_left.mpr
  rintro y ⟨q, hq⟩ ⟨q', hq'⟩
  exact Set.disjoint_left.mp hDisjoint ⟨B.map q, hq⟩ ⟨B.map q', hq'⟩

end Papers.DixmierSpectra260926319v2.Certificate
