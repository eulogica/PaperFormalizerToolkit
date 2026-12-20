module
public import Papers.LiminaryCharacterization20261113.Helpers.Spectra
public import Papers.LiminaryCharacterization20261113.Helpers.RankCutoffs

/-! # Strict positivity and represented support projections -/

public section

universe u v

namespace Papers.LiminaryCharacterization20261113

open Set Helpers
open scoped CStarAlgebra Topology

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- For any star-preserving algebra action on a complex Hilbert space, if [an algebra
element is selfadjoint](hyp:hh) and [another element belongs to its hereditary
algebra](hyp:hb), [applying the second element to any vector gives a vector in the
closure of the range of the first element's operator](goal). -/
-- @node: hereditaryAlgebra_starAlgHom_range_le
lemma hereditaryAlgebra_starAlgHom_range_le {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    {h : A} (hh : IsSelfAdjoint h) {b : A} (hb : b ∈ hereditaryAlgebra h) (x : H) :
    ρ b x ∈ (LinearMap.range (ρ h).toLinearMap).topologicalClosure := by
  let W := (LinearMap.range (ρ h).toLinearMap).topologicalClosure
  have hgen (c : A) (y : H) : ρ (h * c * h) y ∈ W := by
    apply Submodule.le_topologicalClosure
    exact ⟨ρ c (ρ h y), by simp [map_mul, mul_assoc]⟩
  have hadjoin (c : A) (hc : c ∈ NonUnitalStarAlgebra.adjoin ℂ
      (Set.range fun d : A ↦ h * d * h)) :
      (∀ y, ρ c y ∈ W) ∧ (∀ y, ρ (star c) y ∈ W) := by
    induction hc using NonUnitalStarAlgebra.adjoin_induction with
    | mem c hc =>
      obtain ⟨d, rfl⟩ := hc
      constructor
      · exact hgen d
      · intro y
        simpa only [star_mul, hh.star_eq, mul_assoc] using hgen (star d) y
    | add c d hc hd ihc ihd =>
      constructor <;> intro y
      · simpa using W.add_mem (ihc.1 y) (ihd.1 y)
      · simpa only [star_add, map_add, add_apply] using
          W.add_mem (ihc.2 y) (ihd.2 y)
    | zero => simp [W.zero_mem]
    | mul c d hc hd ihc ihd =>
      constructor <;> intro y
      · simpa only [map_mul, mul_apply_eq_comp] using ihc.1 (ρ d y)
      · simpa only [star_mul, map_mul, mul_apply_eq_comp] using
          ihd.2 (ρ (star c) y)
    | smul r c hc ih =>
      constructor <;> intro y
      · simpa using W.smul_mem r (ih.1 y)
      · simpa only [star_smul, map_smul, smul_apply] using
          W.smul_mem (star r) (ih.2 y)
    | star c hc ih => simpa only [star_star] using And.intro ih.2 ih.1
  have hcont : Continuous (fun c : A ↦ ρ c x) := by
    have hρ : Continuous ρ := map_continuous ρ
    exact hρ.clm_apply continuous_const
  have hclosed : IsClosed {c : A | ρ c x ∈ W} :=
    (LinearMap.range (ρ h).toLinearMap).isClosed_topologicalClosure.preimage hcont
  exact (closure_minimal (fun c hc ↦ (hadjoin c hc).1 x) hclosed) hb

/-- In any irreducible Hilbert-space representation, if [an algebra element is
selfadjoint](hyp:hh) and [another element belongs to its hereditary algebra](hyp:hb),
[applying the second element to any vector gives a vector in the closure of the range
of the first element's operator](goal). -/
-- @node: hereditaryAlgebra_represented_range_le
lemma hereditaryAlgebra_represented_range_le (π : HilbertRepresentation.{u, v} A)
    {h : A} (hh : IsSelfAdjoint h) {b : A} (hb : b ∈ hereditaryAlgebra h) (x : π.H) :
    π.ρ b x ∈ (LinearMap.range (π.ρ h).toLinearMap).topologicalClosure := by
  exact hereditaryAlgebra_starAlgHom_range_le π.ρ hh hb x

/-- If [an algebra element is strictly positive](hyp:hh), [the closure of its operator's
range in any irreducible Hilbert-space representation is the entire representation
space](goal). -/
-- @node: strictlyPositive_represented_dense_range
lemma strictlyPositive_represented_dense_range (π : HilbertRepresentation.{u, v} A)
    {h : A} (hh : IsStrictlyPositiveCStar h) :
    (LinearMap.range (π.ρ h).toLinearMap).topologicalClosure = ⊤ := by
  have hself : IsSelfAdjoint h := by
    let := CStarAlgebra.spectralOrder A
    have := CStarAlgebra.spectralOrderedRing A
    exact IsSelfAdjoint.of_nonneg hh.1
  apply top_unique
  rw [← π.nondegenerate]
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨b, x⟩, rfl⟩
    apply hereditaryAlgebra_represented_range_le π hself
    rw [hh.2]
    trivial
  · exact Submodule.isClosed_topologicalClosure _

/-- If [an algebra element is strictly positive](hyp:hh), [applying its successive
represented rank cutoffs to any vector in an irreducible representation converges in
norm to that vector as the cutoff index tends to infinity](goal). -/
-- @node: strictlyPositive_representation_rankCutoffElement_apply_tendsto
lemma strictlyPositive_representation_rankCutoffElement_apply_tendsto
    (π : HilbertRepresentation.{u, v} A) {h : A} (hh : IsStrictlyPositiveCStar h) (x : π.H) :
    Filter.Tendsto (fun m ↦ π.ρ (rankCutoffElement h m) x) Filter.atTop (𝓝 x) := by
  apply representation_rankCutoffElement_apply_tendsto_on_closedRange π hh.1
  rw [strictlyPositive_represented_dense_range π hh]
  trivial

/-- If [an algebra element is strictly positive](hyp:hh), [its element weight equals the
dimension weight: at each irreducible representation class, the dimension of its
operator's closed range equals the dimension of the representation space](goal). -/
-- @node: elementWeight_eq_dimensionWeight_of_strictlyPositive
lemma elementWeight_eq_dimensionWeight_of_strictlyPositive {h : A}
    (hh : RepresentationWeightsStrictPositive h) : elementWeight h = dimensionWeight A := by
  funext t
  refine Quotient.inductionOn t ?_
  intro π
  change hilbertDimension ((LinearMap.range (π.ρ h).toLinearMap).topologicalClosure) =
    hilbertDimension π.H
  rw [strictlyPositive_represented_dense_range π hh]
  exact hilbertDimension_eq_of_equiv (Submodule.topEquiv : (⊤ : Submodule ℂ π.H) ≃ₗ[ℂ] π.H)

end Papers.LiminaryCharacterization20261113
