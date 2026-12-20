module

public import Papers.DixmierSpectra260926319v2.Certificate.PublishedBorelResults
public import Papers.DixmierSpectra260926319v2.PaperCantorBernsteinLifts

/-!
# Borel inverse lifts from countable source relations

The inverse-incidence relation of a Borel reduction has countable sections over
the target. The named Lusin–Novikov axiom gives the Borel saturation and a
representative-level inverse lift. This yields the classwise Borel embedding
used by the paper's quotient Cantor–Bernstein argument.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]

/-- For any Borel set of source representatives, the saturation of its image is Borel
and has a Borel choice of input representative from that set. The target classes
themselves can be uncountable. -/
theorem measurableSaturation_and_inverseLift
    (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y)
    (f : X → Y) (hf : Measurable f)
    (hReduce : ∀ x x', P.relation.r x x' ↔ R.relation.r (f x) (f x'))
    (hCount : ∀ x : X, Set.Countable {x' | P.relation.r x x'})
    (S : Set X) (hS : MeasurableSet S) :
    let T : Set Y := {y | ∃ x ∈ S, R.relation.r (f x) y}
    MeasurableSet T ∧
      ∃ v : T → X, Measurable v ∧ ∀ y : T, v y ∈ S ∧ R.relation.r (f (v y)) y.val := by
  classical
  let A : Set (Y × X) := {p | p.2 ∈ S ∧ R.relation.r (f p.2) p.1}
  have hRelation : MeasurableSet {p : Y × X | R.relation.r (f p.2) p.1} :=
    ((hf.comp measurable_snd).prodMk measurable_fst) R.relation_measurable
  have hA : MeasurableSet A := (measurable_snd hS).inter hRelation
  have hSections (y : Y) : Set.Countable {x : X | (y, x) ∈ A} := by
    let fiber : Set X := {x | (y, x) ∈ A}
    by_cases h : fiber.Nonempty
    · obtain ⟨x₀, hx₀⟩ := h
      exact (hCount x₀).mono fun x hx ↦ (hReduce x₀ x).2
        (R.relation.iseqv.trans (show x₀ ∈ S ∧ R.relation.r (f x₀) y from hx₀).2
          (R.relation.iseqv.symm (show x ∈ S ∧ R.relation.r (f x) y from hx).2))
    · have hEmpty : fiber = ∅ := Set.not_nonempty_iff_eq_empty.1 h
      change fiber.Countable
      rw [hEmpty]
      exact Set.countable_empty
  obtain ⟨hT, ⟨v, hv, hLift⟩, _⟩ := kechris1995_theorem_18_10_lusin_novikov A hA hSections
  exact ⟨hT, v, hv, hLift⟩

/-- A Borel reduction of a countable Borel equivalence relation induces a classwise
Borel embedding with the specified forward lift. -/
theorem classwiseBorelEmbedding_with_forwardLift_of_countable_reduction
    (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y)
    (f : X → Y) (hf : Measurable f)
    (hReduce : ∀ x x', P.relation.r x x' ↔ R.relation.r (f x) (f x'))
    (hCount : ∀ x : X, Set.Countable {x' | P.relation.r x x'}) :
    ∃ e : ClasswiseBorelEmbedding P R, e.forwardLift = f := by
  let q : Quotient P.relation → Quotient R.relation :=
    Quotient.lift (fun x ↦ R.quotientMap (f x))
      (fun x x' h ↦ Quotient.sound ((hReduce x x').1 h))
  have hQ (x : X) : q (P.quotientMap x) = R.quotientMap (f x) := rfl
  have hSurj : Function.Surjective P.quotientMap := by
    intro z
    exact Quotient.inductionOn z fun x ↦ ⟨x, rfl⟩
  have hInj : Function.Injective q := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x x' h
    exact Quotient.sound ((hReduce x x').2 (Quotient.exact h))
  have hMeas : Measurable q := by
    intro V hV
    apply P.measurableSet_quotient_iff.2
    exact (R.measurable_quotientMap.comp hf) hV
  have hImagePreimage (U : Set (Quotient P.relation)) :
      R.quotientMap ⁻¹' (q '' U) =
        {y : Y | ∃ x ∈ P.quotientMap ⁻¹' U, R.relation.r (f x) y} := by
    ext y
    constructor
    · rintro ⟨z, hz, hzy⟩
      obtain ⟨x, rfl⟩ := hSurj z
      exact ⟨x, hz, Quotient.exact ((hQ x).symm.trans hzy)⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨P.quotientMap x, hx, (hQ x).trans (Quotient.sound hxy)⟩
  have hEmb : MeasurableEmbedding q := by
    refine ⟨hInj, hMeas, ?_⟩
    intro U hU
    apply R.measurableSet_quotient_iff.2
    rw [hImagePreimage U]
    exact (measurableSaturation_and_inverseLift P R f hf hReduce hCount
      (P.quotientMap ⁻¹' U) (P.measurableSet_quotient_iff.1 hU)).1
  obtain ⟨_, v, hv, hLift⟩ :=
    measurableSaturation_and_inverseLift P R f hf hReduce hCount univ MeasurableSet.univ
  let D : Set Y := R.quotientMap ⁻¹' range q
  have hDomain : D = {y : Y | ∃ x ∈ (univ : Set X), R.relation.r (f x) y} := by
    simpa only [D, image_univ, preimage_univ] using
      hImagePreimage (univ : Set (Quotient P.relation))
  have hInc (y : D) : ∃ x ∈ (univ : Set X), R.relation.r (f x) y.val := by
    change y.val ∈ {z : Y | ∃ x ∈ (univ : Set X), R.relation.r (f x) z}
    rw [← hDomain]
    exact y.property
  let inc (y : D) : {z : Y // ∃ x ∈ (univ : Set X), R.relation.r (f x) z} :=
    ⟨y.val, hInc y⟩
  let inv : D → X := v ∘ inc
  have hInv : Measurable inv := hv.comp (measurable_subtype_coe.subtype_mk (h := hInc))
  refine ⟨{ map := q
            map_embedding := hEmb
            forwardLift := f
            measurable_forwardLift := hf
            forwardLift_quotient := fun x ↦ (hQ x).symm
            inverseLift := inv
            measurable_inverseLift := hInv
            inverseLift_quotient := ?_ }, rfl⟩
  intro y
  apply hInj
  have hRel : R.relation.r (f (inv y)) y.val := (hLift (inc y)).2
  exact ((hQ (inv y)).trans (Quotient.sound hRel)).trans
    (MeasurableCantorBernstein.map_equivRange_symm hEmb y.property).symm

/-- A Borel reduction of a countable Borel equivalence relation induces a classwise
Borel embedding. -/
theorem classwiseBorelEmbedding_of_countable_reduction
    (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y)
    (f : X → Y) (hf : Measurable f)
    (hReduce : ∀ x x', P.relation.r x x' ↔ R.relation.r (f x) (f x'))
    (hCount : ∀ x : X, Set.Countable {x' | P.relation.r x x'}) :
    Nonempty (ClasswiseBorelEmbedding P R) := by
  obtain ⟨e, _⟩ :=
    classwiseBorelEmbedding_with_forwardLift_of_countable_reduction P R f hf hReduce hCount
  exact ⟨e⟩

end Papers.DixmierSpectra260926319v2.Certificate

end
