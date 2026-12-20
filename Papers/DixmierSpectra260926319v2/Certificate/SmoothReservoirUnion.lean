module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelQuotientSum
public import Papers.DixmierSpectra260926319v2.Certificate.BorelQuotientRestriction

/-!
# A smooth piece joined to a canonical eventual-equality reservoir

The smooth classifier and the representative inverse lift on the
reservoir give reductions on the two pieces. The tagged parameter code
combines them without identifying classes across the two pieces.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

local notation "Cantor" => (ℕ → Bool)
local notation "P₀" => parametrizedEventualEqualityPresentation

/-- The saturated representatives of the union of a smooth
quotient piece and an embedded parameterized eventual-equality quotient
admit a Borel reduction to eventual equality. -/
theorem exists_reduction_smoothReservoirUnion
    {X Z D : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace D] [StandardBorelSpace D]
    (P : BorelQuotientPresentation X) {L : Set (Quotient P.relation)}
    (hL : MeasurableSet L) (classifier : L → Z)
    (hClassifier : Measurable classifier) (hInj : Function.Injective classifier)
    (J : ClasswiseBorelEmbedding (P₀ D) P) :
    ∃ f : (P.quotientMap ⁻¹' (L ∪ range J.map) : Set X) → Cantor,
      Measurable f ∧ ∀ x y, P.relation.r x.val y.val ↔ beckerKechrisE0 (f x) (f y) := by
  classical
  let U : Set X := P.quotientMap ⁻¹' (L ∪ range J.map)
  let A : Set U := (fun x : U => P.quotientMap x.val) ⁻¹' L
  have hA : MeasurableSet A := (P.measurable_quotientMap.comp measurable_subtype_coe) hL
  let toL (x : A) : L := ⟨P.quotientMap x.val.val, x.property⟩
  let toJ (x : (Aᶜ : Set U)) : (P.quotientMap ⁻¹' range J.map : Set X) :=
    ⟨x.val.val, x.val.property.resolve_left x.property⟩
  have hToL : Measurable toL :=
    (P.measurable_quotientMap.comp (measurable_subtype_coe.comp measurable_subtype_coe)).subtype_mk
  have hToJ : Measurable toJ := (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  let p₀ (x : A) : (Z ⊕ D) × Cantor := (Sum.inl (classifier (toL x)), fun _ => false)
  let p₁ (x : (Aᶜ : Set U)) : (Z ⊕ D) × Cantor :=
    let u := J.inverseLift (toJ x)
    (Sum.inr u.1, u.2)
  have hp₀ : Measurable p₀ := (measurable_inl.comp (hClassifier.comp hToL)).prodMk measurable_const
  have hp₁ : Measurable p₁ := ((measurable_inr.comp measurable_fst).prodMk measurable_snd).comp
    (J.measurable_inverseLift.comp hToJ)
  let p (x : U) : (Z ⊕ D) × Cantor :=
    if hx : x ∈ A then p₀ ⟨x, hx⟩ else p₁ ⟨x, hx⟩
  have hp : Measurable p := Measurable.dite hp₀ hp₁ hA
  have hBack (x y : (P.quotientMap ⁻¹' range J.map : Set X)) :
      P.relation.r x.val y.val ↔ (P₀ D).relation.r (J.inverseLift x) (J.inverseLift y) := by
    rw [← P.quotientMap_eq_iff, ← (P₀ D).quotientMap_eq_iff]
    rw [← J.map_quotientMap_inverseLift x, ← J.map_quotientMap_inverseLift y]
    exact J.map_embedding.injective.eq_iff
  have hPair (x y : U) : P.relation.r x.val y.val ↔
      (p x).1 = (p y).1 ∧ beckerKechrisE0 (p x).2 (p y).2 := by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · have hSame : P.relation.r x.val y.val ↔ classifier (toL ⟨x, hx⟩) = classifier (toL ⟨y, hy⟩) :=
        ⟨fun h => congrArg classifier (Subtype.ext (P.quotientMap_eq_iff.mpr h)),
          fun h => P.quotientMap_eq_iff.mp (congrArg (fun q : L => q.val) (hInj h))⟩
      have hConstant : beckerKechrisE0 (fun _ => false) (fun _ => false) :=
        ⟨0, fun _ _ => rfl⟩
      simpa only [p, dif_pos hx, dif_pos hy, p₀, Sum.inl.injEq, hConstant, and_true] using hSame
    · have hNot : ¬ P.relation.r x.val y.val := by
        intro h
        apply hy
        change P.quotientMap y.val ∈ L
        rw [← P.quotientMap_eq_iff.mpr h]
        exact hx
      simp [p, hx, hy, p₀, p₁, hNot]
    · have hNot : ¬ P.relation.r x.val y.val := by
        intro h
        apply hx
        change P.quotientMap x.val ∈ L
        rw [P.quotientMap_eq_iff.mpr h]
        exact hy
      simp [p, hx, hy, p₀, p₁, hNot]
    · let x' := J.inverseLift (toJ ⟨x, hx⟩)
      let y' := J.inverseLift (toJ ⟨y, hy⟩)
      have hBack' : P.relation.r x.val y.val ↔
          x'.1 = y'.1 ∧ beckerKechrisE0 x'.2 y'.2 :=
        hBack (toJ ⟨x, hx⟩) (toJ ⟨y, hy⟩)
      simpa only [p, dif_neg hx, dif_neg hy, p₁, Sum.inr.injEq, x', y'] using hBack'
  letI := standardBorelSpace_sum Z D
  obtain ⟨code, hCode, hCodeInj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (Z ⊕ D)
  exact ⟨encodeParametrizedE0 code ∘ p, (measurable_encodeParametrizedE0 hCode).comp hp,
    fun x y => (hPair x y).trans (encodeParametrizedE0_reduces hCodeInj _ _)⟩

end Papers.DixmierSpectra260926319v2.Certificate
