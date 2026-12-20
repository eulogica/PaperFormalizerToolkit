module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelQuotientRestriction
public import Papers.DixmierSpectra260926319v2.Certificate.SuccessorCoreKernels
public import Papers.DixmierSpectra260926319v2.Certificate.ZeroOneQuotientRetraction

/-!
# The active successor fixes the prescribed test

The preimage of the test is clopen in the retained presentation. The
test has a constant value on each orbit closure, and the sampler at a
new residual point stays in that point's closure.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

/-- Restricting and then extending the prescribed quotient test with the
active successor's core law recovers the original test. -/
theorem extend_preimage_eq_of_clopenTest_and_closureSampler
    {G X T : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace T]
    (P : BorelQuotientPresentation X)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    {M A : Set (Quotient P.relation)} (hA : MeasurableSet A)
    (hClopen : IsClopen (P.quotientMap ⁻¹' A))
    (label : (Mᶜ : Set (Quotient P.relation)) → T) (C : T → Set X)
    (hLabelClosure : ∀ (x : X) (hx : P.quotientMap x ∉ M),
      C (label ⟨P.quotientMap x, hx⟩) = closure (MulAction.orbit G x))
    (κ : T × (ℕ → Bool) → (P.quotientMap ⁻¹' M : Set X)) (hκ : Measurable κ)
    (hSamplerClosure : ∀ t a, closure (MulAction.orbit G (κ (t, a)).val) = C t) :
    QuotientRetraction.extend (coreCantorLaw P M κ) label
      ((Subtype.val : M → Quotient P.relation) ⁻¹' A) = A := by
  have hMem {x y : X} (he : closure (MulAction.orbit G x) = closure (MulAction.orbit G y))
      (hx : P.quotientMap x ∈ A) : P.quotientMap y ∈ A := by
    have hIn : MulAction.orbit G x ⊆ P.quotientMap ⁻¹' A := by
      intro z hz
      change P.quotientMap z ∈ A
      rw [← P.quotientMap_eq_iff.mpr ((hOrbit x z).mpr hz)]
      exact hx
    exact closure_minimal hIn hClopen.isClosed
      (he.symm ▸ subset_closure (MulAction.mem_orbit_self y))
  have hf : Measurable (pieceQuotientMap P M ∘ κ) :=
    (measurable_pieceQuotientMap P M).comp hκ
  have hEvent : MeasurableSet ((Subtype.val : M → Quotient P.relation) ⁻¹' A) :=
    measurable_subtype_coe hA
  apply QuotientRetraction.extend_preimage_eq_of_law
  rintro ⟨q, hq⟩
  obtain ⟨x, rfl⟩ := P.quotientMap_surjective q
  let t := label ⟨P.quotientMap x, hq⟩
  change cantorFiberLaw (pieceQuotientMap P M ∘ κ) t
    ((Subtype.val : M → Quotient P.relation) ⁻¹' A) = 1 ↔ P.quotientMap x ∈ A
  refine cantorFiberLaw_eq_one_iff hf hEvent t ?_
  intro a
  change P.quotientMap (κ (t, a)).val ∈ A ↔ P.quotientMap x ∈ A
  have hEq := (hSamplerClosure t a).trans (hLabelClosure x hq)
  exact ⟨hMem hEq, hMem hEq.symm⟩

end Papers.DixmierSpectra260926319v2.Certificate
