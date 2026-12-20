module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseStrongUnitaryStandardBorel
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# The Borel intertwining graph on a fixed Hilbert space

Measurability of the strong-operator columns gives measurable evaluation
at varying vectors. Equality in the intertwining graph is then tested on
countable dense sets of observables and vectors.
-/

@[expose] public section

universe u w

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology
open CollapseS2StrongTopology
open Toolkit.Foundations.Operator.Schatten

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]
variable {P : Type w} [MeasurableSpace P]

local instance graphHilbertBorel : MeasurableSpace H := borel _
local instance graphHilbertBorelSpace : BorelSpace H := ⟨rfl⟩
noncomputable local instance graphUnitaryTopology : TopologicalSpace (H ≃ₗᵢ[ℂ] H) :=
  TopologicalSpace.induced (fun U => strongUnitaryToPointwise U) inferInstance
noncomputable local instance graphUnitaryBorel : MeasurableSpace (H ≃ₗᵢ[ℂ] H) := borel _
local instance graphUnitaryBorelSpace : BorelSpace (H ≃ₗᵢ[ℂ] H) := ⟨rfl⟩

/-- A field that is Borel on each operator column can be evaluated at a
varying Borel vector. -/
theorem collapse_measurable_operator_eval
    (A : P → BoundedOperator H) (hA : ∀ v, Measurable (fun p => A p v))
    (f : P → H) (hf : Measurable f) :
    Measurable (fun p => A p (f p)) := by
  have hs := hf.stronglyMeasurable
  have hApprox (n : ℕ) : Measurable (fun p => A p (hs.approx n p)) := by
    intro S hS
    exact SimpleFunc.measurableSet_cut (fun p v => A p v ∈ S) (hs.approx n)
      (fun v => hA v hS)
  refine measurable_of_tendsto_metrizable hApprox (tendsto_pi_nhds.mpr ?_)
  intro p
  exact ((A p).continuous.tendsto (f p)).comp (hs.tendsto_approx p)

variable {D : Type u} [NonUnitalCStarAlgebra D] [SeparableSpace D]

/-- The graph of unitary intertwiners between two representation fields. -/
def fixedCarrierIntertwinerGraph
    (π ρ : P → D →⋆ₙₐ[ℂ] BoundedOperator H) : Set (P × (H ≃ₗᵢ[ℂ] H)) :=
  {z | ∀ a v, z.2 (π z.1 a v) = ρ z.1 a (z.2 v)}

/-- The fixed-carrier intertwining graph in Lemma 2.6 is Borel for
representation fields with Borel strong-operator columns. -/
theorem measurableSet_fixedCarrierIntertwinerGraph
    (π ρ : P → D →⋆ₙₐ[ℂ] BoundedOperator H)
    (hπ : ∀ a v, Measurable (fun p => π p a v))
    (hρ : ∀ a v, Measurable (fun p => ρ p a v)) :
    MeasurableSet (fixedCarrierIntertwinerGraph π ρ) := by
  obtain ⟨a, hDenseA⟩ := exists_dense_seq D
  obtain ⟨v, hDenseV⟩ := exists_dense_seq H
  let E (n m : ℕ) : Set (P × (H ≃ₗᵢ[ℂ] H)) :=
    {z | z.2 (π z.1 (a n) (v m)) = ρ z.1 (a n) (z.2 (v m))}
  have hE (n m : ℕ) : MeasurableSet (E n m) := by
    have hLeft : Measurable (fun z : P × (H ≃ₗᵢ[ℂ] H) =>
        z.2 (π z.1 (a n) (v m))) :=
      strongUnitary_joint_eval_continuous.measurable2 measurable_snd
        ((hπ (a n) (v m)).comp measurable_fst)
    have hRight : Measurable (fun z : P × (H ≃ₗᵢ[ℂ] H) =>
        ρ z.1 (a n) (z.2 (v m))) :=
      collapse_measurable_operator_eval (fun z : P × (H ≃ₗᵢ[ℂ] H) => ρ z.1 (a n))
        (fun x => (hρ (a n) x).comp measurable_fst) _
        ((strongUnitary_eval_continuous (v m)).measurable.comp measurable_snd)
    exact measurableSet_eq_fun hLeft hRight
  have hGraph : fixedCarrierIntertwinerGraph π ρ = ⋂ n, ⋂ m, E n m := by
    ext z
    simp only [mem_iInter]
    constructor
    · intro h n m
      exact h (a n) (v m)
    · intro h
      have hVec (n : ℕ) (x : H) : z.2 (π z.1 (a n) x) = ρ z.1 (a n) (z.2 x) := by
        have hf : Continuous (fun x : H => z.2 (π z.1 (a n) x)) :=
          z.2.continuous.comp (π z.1 (a n)).continuous
        have hg : Continuous (fun x : H => ρ z.1 (a n) (z.2 x)) :=
          (ρ z.1 (a n)).continuous.comp z.2.continuous
        have hEq := Continuous.ext_on hDenseV hf hg (by
          rintro _ ⟨m, rfl⟩
          exact h n m)
        exact congrFun hEq x
      intro b x
      letI := NonUnitalStarAlgHom.instContinuousLinearMapClassComplex
        (F := D →⋆ₙₐ[ℂ] BoundedOperator H)
      have hπcont : Continuous (π z.1) := map_continuous _
      have hρcont : Continuous (ρ z.1) := map_continuous _
      have hf : Continuous (fun b : D => z.2 (π z.1 b x)) :=
        z.2.continuous.comp (hπcont.clm_apply continuous_const)
      have hg : Continuous (fun b : D => ρ z.1 b (z.2 x)) :=
        hρcont.clm_apply continuous_const
      have hEq := Continuous.ext_on hDenseA hf hg (by
        rintro _ ⟨n, rfl⟩
        exact hVec n x)
      exact congrFun hEq b
  rw [hGraph]
  exact MeasurableSet.iInter (fun n => MeasurableSet.iInter (hE n))

end Papers.DixmierSpectra260926319v2.Certificate
