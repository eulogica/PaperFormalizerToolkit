module

public import Papers.DixmierSpectra260926319v2.Certificate.ClasswiseCorePasting
public import Papers.DixmierSpectra260926319v2.Certificate.ReservoirComparison

/-!
# Essential hyperfiniteness of quotient pieces

A piece is essentially hyperfinite when its saturated representatives
Borel-reduce to eventual equality. The reductions paste along finite
unions and transfer through classwise equivalences with Borel lifts.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

local notation "Cantor" => (ℕ → Bool)
local notation "P₀" => parametrizedEventualEqualityPresentation

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]

/-- The relation on the saturated preimage of a quotient piece Borel-reduces to eventual equality. -/
def EssentiallyHyperfinitePiece (P : BorelQuotientPresentation X)
    (H : Set (Quotient P.relation)) : Prop :=
  ∃ f : (P.quotientMap ⁻¹' H : Set X) → Cantor, Measurable f ∧
    ∀ x y, P.relation.r x.val y.val ↔ beckerKechrisE0 (f x) (f y)

namespace EssentiallyHyperfinitePiece

variable {P : BorelQuotientPresentation X} {H K : Set (Quotient P.relation)}

theorem empty (P : BorelQuotientPresentation X) : EssentiallyHyperfinitePiece P ∅ := by
  refine ⟨fun _ _ => false, measurable_const, ?_⟩
  intro x
  exact (notMem_empty (P.quotientMap x.val) x.property).elim

/-- Code each saturated branch with a distinct permanent even-bit tag. -/
theorem union (hEH : EssentiallyHyperfinitePiece P H) (hEK : EssentiallyHyperfinitePiece P K)
    (hH : MeasurableSet H) : EssentiallyHyperfinitePiece P (H ∪ K) := by
  classical
  obtain ⟨fH, hfH, hReduceH⟩ := hEH
  obtain ⟨fK, hfK, hReduceK⟩ := hEK
  let U : Set X := P.quotientMap ⁻¹' (H ∪ K)
  let A : Set U := (fun x : U => P.quotientMap x.val) ⁻¹' H
  have hA : MeasurableSet A := (P.measurable_quotientMap.comp measurable_subtype_coe) hH
  let toH (x : A) : (P.quotientMap ⁻¹' H : Set X) := ⟨x.val.val, x.property⟩
  let toK (x : (Aᶜ : Set U)) : (P.quotientMap ⁻¹' K : Set X) :=
    ⟨x.val.val, x.val.property.resolve_left x.property⟩
  have hToH : Measurable toH := (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  have hToK : Measurable toK := (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  let f₀ := fixedEvenBits false ∘ fH ∘ toH
  let f₁ := fixedEvenBits true ∘ fK ∘ toK
  have hf₀ : Measurable f₀ := (measurable_fixedEvenBits false).comp (hfH.comp hToH)
  have hf₁ : Measurable f₁ := (measurable_fixedEvenBits true).comp (hfK.comp hToK)
  let f (x : U) : Cantor := if hx : x ∈ A then f₀ ⟨x, hx⟩ else f₁ ⟨x, hx⟩
  refine ⟨f, Measurable.dite hf₀ hf₁ hA, ?_⟩
  intro x y
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · simpa only [f, dif_pos hx, dif_pos hy, f₀, Function.comp_apply,
      fixedEvenBits_eventualEquality, eq_self, true_and] using
      hReduceH (toH ⟨x, hx⟩) (toH ⟨y, hy⟩)
  · have hNot : ¬ P.relation.r x.val y.val := by
      intro h
      apply hy
      change P.quotientMap y.val ∈ H
      rw [← P.quotientMap_eq_iff.mpr h]
      exact hx
    simp only [f, dif_pos hx, dif_neg hy, f₀, f₁, Function.comp_apply,
      fixedEvenBits_eventualEquality]
    exact ⟨fun h => (hNot h).elim, fun h => (Bool.false_ne_true h.1).elim⟩
  · have hNot : ¬ P.relation.r x.val y.val := by
      intro h
      apply hx
      change P.quotientMap x.val ∈ H
      rw [P.quotientMap_eq_iff.mpr h]
      exact hy
    simp only [f, dif_neg hx, dif_pos hy, f₀, f₁, Function.comp_apply,
      fixedEvenBits_eventualEquality]
    exact ⟨fun h => (hNot h).elim, fun h => (Bool.false_ne_true h.1.symm).elim⟩
  · simpa only [f, dif_neg hx, dif_neg hy, f₁, Function.comp_apply,
      fixedEvenBits_eventualEquality, eq_self, true_and] using
      hReduceK (toK ⟨x, hx⟩) (toK ⟨y, hy⟩)

theorem biUnion_finite {ι : Type*} {A : ι → Set (Quotient P.relation)}
    (s : Set ι) (hs : s.Finite) (hMeas : ∀ i ∈ s, MeasurableSet (A i))
    (hEH : ∀ i ∈ s, EssentiallyHyperfinitePiece P (A i)) :
    EssentiallyHyperfinitePiece P (⋃ i ∈ s, A i) := by
  refine Set.Finite.induction_on
    (motive := fun t _ => (∀ i ∈ t, MeasurableSet (A i)) →
      (∀ i ∈ t, EssentiallyHyperfinitePiece P (A i)) →
      EssentiallyHyperfinitePiece P (⋃ i ∈ t, A i)) s hs ?_ ?_ hMeas hEH
  · intro _ _
    rw [Set.biUnion_empty]
    exact empty P
  · intro i t _ _ ih hMeas' hEH'
    rw [Set.biUnion_insert]
    exact (hEH' i (mem_insert i t)).union
      (ih (fun j hj => hMeas' j (mem_insert_of_mem i hj))
        (fun j hj => hEH' j (mem_insert_of_mem i hj)))
      (hMeas' i (mem_insert i t))

/-- The measurable inverse representative lift pulls back an eventual-equality reduction. -/
theorem transfer {R : BorelQuotientPresentation Y} {L : Set (Quotient R.relation)}
    (hEH : EssentiallyHyperfinitePiece P H) (e : ClasswiseBorelPieceEquivalence P R H L) :
    EssentiallyHyperfinitePiece R L := by
  obtain ⟨f, hf, hReduce⟩ := hEH
  refine ⟨f ∘ e.inverseLift, hf.comp e.measurable_inverseLift, ?_⟩
  intro x y
  have hRel : R.relation.r x.val y.val ↔
      P.relation.r (e.inverseLift x).val (e.inverseLift y).val := by
    rw [← R.quotientMap_eq_iff, ← P.quotientMap_eq_iff]
    calc
      _ ↔ pieceQuotientMap R L x = pieceQuotientMap R L y :=
        ⟨Subtype.ext, congrArg Subtype.val⟩
      _ ↔ pieceQuotientMap P H (e.inverseLift x) = pieceQuotientMap P H (e.inverseLift y) := by
        simp only [e.inverse_commutes, e.quotientEquiv.symm.injective.eq_iff]
      _ ↔ _ := ⟨congrArg Subtype.val, Subtype.ext⟩
  exact hRel.trans (hReduce (e.inverseLift x) (e.inverseLift y))

/-- A parametrized eventual-equality target reduces to eventual equality by repeating the
bits of an injective Borel code for the parameter. -/
theorem of_parametrizedE0Embedding {D : Type*} [MeasurableSpace D] [StandardBorelSpace D]
    (hH : MeasurableSet H) :
    letI : StandardBorelSpace (P.quotientMap ⁻¹' H : Set X) :=
      (P.measurable_quotientMap hH).standardBorel
    ∀ (F : ClasswiseBorelEmbedding (P.restrict (P.measurable_quotientMap hH)) (P₀ D)),
      EssentiallyHyperfinitePiece P H := by
  letI : StandardBorelSpace (P.quotientMap ⁻¹' H : Set X) :=
    (P.measurable_quotientMap hH).standardBorel
  intro F
  obtain ⟨code, hCode, hCodeInj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated D
  refine ⟨encodeParametrizedE0 code ∘ F.forwardLift,
    (measurable_encodeParametrizedE0 hCode).comp F.measurable_forwardLift, ?_⟩
  intro x y
  have hRel : (P.restrict (P.measurable_quotientMap hH)).relation.r x y ↔
      (P₀ D).relation.r (F.forwardLift x) (F.forwardLift y) := by
    rw [← (P.restrict (P.measurable_quotientMap hH)).quotientMap_eq_iff,
      ← (P₀ D).quotientMap_eq_iff]
    simp only [F.forwardLift_quotient, F.map_embedding.injective.eq_iff]
  exact (P.restrict_rel_iff (P.measurable_quotientMap hH) x y).symm.trans
    (hRel.trans (encodeParametrizedE0_reduces hCodeInj (F.forwardLift x) (F.forwardLift y)))

end EssentiallyHyperfinitePiece
end Papers.DixmierSpectra260926319v2.Certificate
