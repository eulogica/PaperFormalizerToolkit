module

public import Papers.DixmierSpectra260926319v2.Certificate.CHPolishOrbitRealization
public import Papers.DixmierSpectra260926319v2.Certificate.EventualEqualityNonsmooth

/-!
# Applications of the CH theorem to countable Borel quotients

The quotient sigma-algebras come from the original presentations.
For eventual equality we may lift the Cantor carrier to the universe
of the other quotient and then return to the original Cantor quotient.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2

open Set

universe u

namespace BorelQuotientPresentation

open Certificate

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]

/-- Transport the representing relation along a measurable equivalence. -/
def reindex (P : BorelQuotientPresentation X) (e : Y ≃ᵐ X) : BorelQuotientPresentation Y where
  relation := Setoid.comap e P.relation
  relation_measurable :=
    ((e.measurable.comp measurable_fst).prodMk (e.measurable.comp measurable_snd))
      P.relation_measurable

/-- Transport of the representatives induces an ordinary measurable
equivalence of the corresponding quotient sigma-algebras. -/
def reindexQuotientEquiv (P : BorelQuotientPresentation X) (e : Y ≃ᵐ X) :
    Quotient (P.reindex e).relation ≃ᵐ Quotient P.relation where
  toFun := Quotient.map e fun _ _ h => h
  invFun := Quotient.map e.symm fun a b h => by
    change P.relation.r (e (e.symm a)) (e (e.symm b))
    simpa only [e.apply_symm_apply] using h
  left_inv := by
    intro q
    refine Quotient.inductionOn q fun y => ?_
    change (P.reindex e).quotientMap (e.symm (e y)) = (P.reindex e).quotientMap y
    rw [e.symm_apply_apply]
  right_inv := by
    intro q
    refine Quotient.inductionOn q fun x => ?_
    change P.quotientMap (e (e.symm x)) = P.quotientMap x
    rw [e.apply_symm_apply]
  measurable_toFun :=
    measurable_from_quotient.mpr (P.measurable_quotientMap.comp e.measurable)
  measurable_invFun :=
    measurable_from_quotient.mpr ((P.reindex e).measurable_quotientMap.comp e.symm.measurable)

/-- Reindexing preserves and reflects smoothness of the presenting relation. -/
theorem hasBorelClassifier_reindex_iff (P : BorelQuotientPresentation X) (e : Y ≃ᵐ X) :
    QuotientHasBorelClassifier (P.reindex e) ↔ QuotientHasBorelClassifier P := by
  constructor
  · rintro ⟨c, hc, hClass⟩
    refine ⟨c ∘ e.symm, hc.comp e.symm.measurable, fun x y => ?_⟩
    have h := hClass (e.symm x) (e.symm y)
    change P.relation.r (e (e.symm x)) (e (e.symm y)) ↔
      c (e.symm x) = c (e.symm y) at h
    simpa only [e.apply_symm_apply, Function.comp_apply] using h
  · rintro ⟨c, hc, hClass⟩
    exact ⟨c ∘ e, hc.comp e.measurable, fun x y => hClass (e x) (e y)⟩

end BorelQuotientPresentation

namespace Certificate

/-- The pairwise assertion of the countable-Borel-quotient corollary,
TeX 4330–4346. The representing spaces and sigma-algebras are unchanged. -/
theorem nonempty_measurableQuotientEquiv_of_CH_countable
    {X Y : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y)
    (hP : ¬ QuotientHasBorelClassifier P) (hR : ¬ QuotientHasBorelClassifier R)
    (hCountP : ∀ x : X, Set.Countable {y | P.relation.r x y})
    (hCountR : ∀ x : Y, Set.Countable {y | R.relation.r x y})
    (hCH : (Cardinal.continuum : Cardinal.{u}) = Cardinal.aleph 1) :
    Nonempty (Quotient P.relation ≃ᵐ Quotient R.relation) := by
  obtain ⟨left⟩ := nonempty_CHPolishOrbitRealization_of_countable P hCountP
  obtain ⟨right⟩ := nonempty_CHPolishOrbitRealization_of_countable R hCountR
  exact left.nonempty_quotientEquiv_of_CH right hP hR hCH

/-- The eventual-equality conclusion of the quotient-Borel isomorphism
theorem, with the original quotient of Cantor space as the target. -/
theorem CHPolishOrbitRealization.nonempty_quotientEquiv_eventualEquality_of_CH
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {P : BorelQuotientPresentation X} (realization : CHPolishOrbitRealization P)
    (hP : ¬ QuotientHasBorelClassifier P)
    (hCH : (Cardinal.continuum : Cardinal.{u}) = Cardinal.aleph 1) :
    Nonempty (Quotient P.relation ≃ᵐ Quotient eventualEqualityPresentation.relation) := by
  let CantorLift := ULift.{u} (ℕ → Bool)
  let e : CantorLift ≃ᵐ (ℕ → Bool) := MeasurableEquiv.ulift
  obtain ⟨τ, hBorel, hPolish⟩ := (inferInstance : StandardBorelSpace (ℕ → Bool)).polish
  letI : TopologicalSpace (ℕ → Bool) := τ
  letI : BorelSpace (ℕ → Bool) := hBorel
  letI : PolishSpace (ℕ → Bool) := hPolish
  letI : TopologicalSpace CantorLift := TopologicalSpace.induced e τ
  letI : PolishSpace CantorLift := e.toEquiv.polishSpace_induced
  letI : BorelSpace CantorLift := e.measurableEmbedding.borelSpace ⟨rfl⟩
  let R := eventualEqualityPresentation.reindex e
  have hCount (x : CantorLift) : Set.Countable {y | R.relation.r x y} :=
    (countable_beckerKechrisE0_class (e x)).preimage e.injective
  have hNS : ¬ QuotientHasBorelClassifier R := fun h =>
    not_quotientHasBorelClassifier_eventualEquality
      ((eventualEqualityPresentation.hasBorelClassifier_reindex_iff e).mp h)
  obtain ⟨right⟩ := nonempty_CHPolishOrbitRealization_of_countable R hCount
  obtain ⟨equivalence⟩ := realization.nonempty_quotientEquiv_of_CH right hP hNS hCH
  exact ⟨equivalence.trans (eventualEqualityPresentation.reindexQuotientEquiv e)⟩

end Certificate

end Papers.DixmierSpectra260926319v2
