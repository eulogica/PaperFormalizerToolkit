module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseIntertwinerGraph
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseNormalizedChartSelection
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseFixedCarrierEndpoint
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2BorelGraphIntertwinerUnique

/-!
# Borel selection of fixed-carrier unitary intertwiners

A countable dense family of vectors detects a nonzero coefficient of
the image of one fixed nonzero vector. Each chart normalizes its chosen
coefficient to be positive real. The cited uniqueness and Borel-image
results then give a selector on the union of the chart domains.
-/

@[expose] public section

universe u w

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory Set TopologicalSpace
open scoped Topology
open Toolkit.Foundations.Operator.Schatten Toolkit.Tricks.Analysis.Normed
open CollapseS2StrongTopology CollapseS2ProjectiveAction
open CollapseS2BorelGraphIntertwinerUnique CollapseS2BorelGraphSelector

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]
variable {D : Type u} [NonUnitalCStarAlgebra D] [SeparableSpace D]
variable {P : Type w} [MeasurableSpace P] [StandardBorelSpace P]

local instance selectorHilbertBorel : MeasurableSpace H := borel _
local instance selectorHilbertBorelSpace : BorelSpace H := ⟨rfl⟩
noncomputable local instance selectorUnitaryTopology : TopologicalSpace (H ≃ₗᵢ[ℂ] H) :=
  TopologicalSpace.induced (fun U => strongUnitaryToPointwise U) inferInstance
noncomputable local instance selectorUnitaryBorel : MeasurableSpace (H ≃ₗᵢ[ℂ] H) := borel _
local instance selectorUnitaryBorelSpace : BorelSpace (H ≃ₗᵢ[ℂ] H) := ⟨rfl⟩

/-- The set of parameters for which the two representations are
unitarily equivalent. -/
def fixedCarrierEquivalentPairs
    (π ρ : P → D →⋆ₙₐ[ℂ] BoundedOperator H) : Set P :=
  {p | ∃ U : H ≃ₗᵢ[ℂ] H, (p, U) ∈ fixedCarrierIntertwinerGraph π ρ}

/-- On a parameter space of pairs of irreducible representations on a
fixed nonzero Hilbert carrier, equivalence is Borel and admits a Borel
unitary-intertwiner selector. -/
theorem exists_fixedCarrierBorelIntertwinerSelector
    (π ρ : P → D →⋆ₙₐ[ℂ] BoundedOperator H)
    (hπIrred : ∀ p, (fixedCollapseRepresentation (π p)).IsIrreducible)
    (hρIrred : ∀ p, (fixedCollapseRepresentation (ρ p)).IsIrreducible)
    (hπ : ∀ a v, Measurable (fun p => π p a v))
    (hρ : ∀ a v, Measurable (fun p => ρ p a v)) (η : H) (hη : η ≠ 0) :
    MeasurableSet (fixedCarrierEquivalentPairs π ρ) ∧
      ∃ U : fixedCarrierEquivalentPairs π ρ → (H ≃ₗᵢ[ℂ] H), Measurable U ∧
        ∀ p, (p.val, U p) ∈ fixedCarrierIntertwinerGraph π ρ := by
  classical
  letI : StandardBorelSpace (H ≃ₗᵢ[ℂ] H) := strongUnitary_standardBorelSpace
  obtain ⟨ξ, hDense⟩ := exists_dense_seq H
  let E := fixedCarrierEquivalentPairs π ρ
  let N (n : ℕ) : Set (P × (H ≃ₗᵢ[ℂ] H)) :=
    {z | z ∈ fixedCarrierIntertwinerGraph π ρ ∧
      0 < (inner ℂ (ξ n) (z.2 η)).re ∧ (inner ℂ (ξ n) (z.2 η)).im = 0}
  have hN (n : ℕ) : MeasurableSet (N n) := by
    have hEval := (strongUnitary_eval_continuous η).measurable.comp
      (measurable_snd : Measurable (Prod.snd : P × (H ≃ₗᵢ[ℂ] H) → (H ≃ₗᵢ[ℂ] H)))
    have hC : Measurable (fun z : P × (H ≃ₗᵢ[ℂ] H) => inner ℂ (ξ n) (z.2 η)) :=
      hEval.const_inner
    have hRe := Complex.continuous_re.measurable.comp hC
    have hIm := Complex.continuous_im.measurable.comp hC
    exact (measurableSet_fixedCarrierIntertwinerGraph π ρ hπ hρ).inter
      ((hRe isOpen_Ioi.measurableSet).inter (measurableSet_eq_fun hIm measurable_const))
  have hUnique (n : ℕ) (p : P) (U V : H ≃ₗᵢ[ℂ] H)
      (hU : (p, U) ∈ N n) (hV : (p, V) ∈ N n) : U = V :=
    normalizedUnitaryIntertwiner_unique
      ⟨fixedCollapseRepresentation (π p), hπIrred p⟩
      ⟨fixedCollapseRepresentation (ρ p), hρIrred p⟩
      U V hU.1 hV.1 (ξ n) η hU.2.1 hU.2.2 hV.2.1 hV.2.2
  have hCover (p : P) (hp : p ∈ E) : ∃ n U, (p, U) ∈ N n := by
    obtain ⟨U, hU⟩ := hp
    have hUη : U η ≠ 0 := by
      intro hz
      apply hη
      exact U.injective (hz.trans (map_zero U).symm)
    have hSome : ∃ n, inner ℂ (ξ n) (U η) ≠ 0 := by
      by_contra! hAll
      have hEq : (fun v : H => inner ℂ v (U η)) = fun _ => 0 :=
        Continuous.ext_on hDense (continuous_id.inner continuous_const) continuous_const (by
          rintro _ ⟨n, rfl⟩
          exact hAll n)
      exact hUη (inner_self_eq_zero.mp (congrFun hEq (U η)))
    obtain ⟨n, hn⟩ := hSome
    let b : ℂ := inner ℂ (ξ n) (U η)
    let c : ℂ := (‖b‖ : ℂ) / b
    have hb : 0 < ‖b‖ := norm_pos_iff.mpr hn
    have hc : ‖c‖ = 1 := by
      change ‖(‖b‖ : ℂ) / b‖ = 1
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg b)]
      exact div_self (ne_of_gt hb)
    let W := phaseMultiply c hc U
    have hW : (p, W) ∈ fixedCarrierIntertwinerGraph π ρ := by
      intro a v
      change c • U (π p a v) = ρ p a (c • U v)
      rw [hU a v, map_smul]
    have hC : inner ℂ (ξ n) (W η) = (‖b‖ : ℂ) := by
      change inner ℂ (ξ n) (c • U η) = (‖b‖ : ℂ)
      rw [inner_smul_right]
      exact div_mul_cancel₀ (‖b‖ : ℂ) hn
    exact ⟨n, W, hW, by simpa only [hC, Complex.ofReal_re] using hb,
      by rw [hC, Complex.ofReal_im]⟩
  let A (n : ℕ) := Set.range (normalizedGraphProjection (N n))
  have hA (n : ℕ) : MeasurableSet (A n) := by
    letI : StandardBorelSpace (NormalizedGraph (N n)) := (hN n).standardBorel
    exact (kechris1995_corollary_15_2_lusin_souslin _
      (measurable_normalizedGraphProjection (N n))
      (injective_normalizedGraphProjection (N n) (hUnique n))).measurableSet_range
  have hE : E = ⋃ n, A n := by
    ext p
    constructor
    · intro hp
      obtain ⟨n, U, hU⟩ := hCover p hp
      exact mem_iUnion.mpr ⟨n, ⟨⟨(p, U), hU⟩, rfl⟩⟩
    · intro hp
      obtain ⟨n, z, hz⟩ := mem_iUnion.mp hp
      change z.val.1 = p at hz
      exact ⟨z.val.2, hz ▸ z.property.1⟩
  have hEmeas : MeasurableSet E := hE ▸ MeasurableSet.iUnion hA
  letI : StandardBorelSpace E := hEmeas.standardBorel
  let M (n : ℕ) : Set (E × (H ≃ₗᵢ[ℂ] H)) :=
    (fun z => (z.1.val, z.2)) ⁻¹' N n
  have hM (n : ℕ) : MeasurableSet (M n) :=
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd) (hN n)
  have hMUnique (n : ℕ) (p : E) (U V : H ≃ₗᵢ[ℂ] H) :
      (p, U) ∈ M n → (p, V) ∈ M n → U = V := hUnique n p.val U V
  have hMCover (p : E) : ∃ n U, (p, U) ∈ M n := hCover p.val p.property
  obtain ⟨U, hU, hGraph⟩ :=
    exists_measurable_selector_of_normalized_graph_cover
      (1 : H ≃ₗᵢ[ℂ] H) M hM hMUnique hMCover
  exact ⟨hEmeas, U, hU, fun p => by
    obtain ⟨n, hn⟩ := hGraph p
    change (p.val, U p) ∈ N n at hn
    exact hn.1⟩

end Papers.DixmierSpectra260926319v2.Certificate
