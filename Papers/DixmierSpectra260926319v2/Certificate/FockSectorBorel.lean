module

public import Papers.DixmierSpectra260926319v2.Certificate.FockSectorWordIdentification
public import Toolkit.Foundations.Operator.OrthogonalIsometryVacuumProjection
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Toolkit.Foundations.Operator.WordToeplitzAlgebraAt

/-!
# The Borel nonzero-vacuum sector

Each finite projection sum is evaluated at fixed algebra elements.
The pointwise strong limit gives measurable evaluations of the vacuum
projection. A countable dense family detects when it is nonzero.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator
open CollapseS2FixedDimensionRepresentationSpace
open Filter
open scoped BigOperators CStarAlgebra Topology

universe u w

/-- Applying a fixed algebra element to a varying vector is jointly continuous for pointwise SOT. -/
theorem continuous_representation_joint_apply {D H : Type*} [CStarAlgebra D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (a : D) :
    let _ : TopologicalSpace (RepOn D H) := pointwiseSOTTopology D H
    Continuous (fun p : RepOn D H × H => p.1 a p.2) := by
  let _ : TopologicalSpace (RepOn D H) := pointwiseSOTTopology D H
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.tendsto_nhds.2
  intro ε hε
  let C : ℝ := ‖a‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hHalf : 0 < ε / 2 := by positivity
  have hVec : ∀ᶠ q in 𝓝 p, dist q.2 p.2 < ε / 2 / C :=
    Metric.tendsto_nhds.1 continuous_snd.continuousAt _ (div_pos hHalf hC)
  have hEval : Continuous (fun q : RepOn D H × H => q.1 a p.2) :=
    (continuous_pointwiseSOTEval D H a p.2).comp continuous_fst
  have hAt : ∀ᶠ q in 𝓝 p, dist (q.1 a p.2) (p.1 a p.2) < ε / 2 :=
    Metric.tendsto_nhds.1 hEval.continuousAt _ hHalf
  filter_upwards [hVec, hAt] with q hq ht
  have hChange : dist (q.1 a q.2) (q.1 a p.2) ≤ ε / 2 := by
    calc
      dist (q.1 a q.2) (q.1 a p.2) ≤ ‖a‖ * dist q.2 p.2 := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right
            (NonUnitalStarAlgHom.norm_apply_le q.1.toNonUnitalStarAlgHom a) (norm_nonneg _))
      _ ≤ C * dist q.2 p.2 :=
        mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) dist_nonneg
      _ ≤ C * (ε / 2 / C) := mul_le_mul_of_nonneg_left hq.le hC.le
      _ = ε / 2 := by rw [mul_comm, div_mul_cancel₀ _ hC.ne']
  calc
    dist (q.1 a q.2) (p.1 a p.2) ≤
        dist (q.1 a q.2) (q.1 a p.2) + dist (q.1 a p.2) (p.1 a p.2) :=
      dist_triangle _ _ _
    _ < ε := by linarith

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H]

variable (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 ℕ ℂ →L[ℂ] HilbertSumL2 ℕ ℂ))
  (hρ : Function.Injective ρ)

local notation "X" => wordToeplitzCorrespondence ρ hρ
local notation "D" => WordToeplitzAlgebraAt (I := ℕ) (A := A) H X
local notation "S" => wordToeplitzRepresentationLetter ρ hρ

def fockSectorVacuumProjection (σ : RepOn D H) : H →L[ℂ] H :=
  (orthogonalIsometryVacuum (S σ)).starProjection

local instance : TopologicalSpace (RepOn D H) := pointwiseSOTTopology D H
local instance : MeasurableSpace (RepOn D H) := borel _
local instance : BorelSpace (RepOn D H) := ⟨rfl⟩

theorem measurable_fockSectorVacuumProjection_apply
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] (v : H) :
    Measurable (fun σ : RepOn D H => fockSectorVacuumProjection ρ hρ σ v) := by
  let g (i : ℕ) : D := toeplitzCreationGenerator X (wordToeplitzColumn i 1)
  have hEval (i : ℕ) : Measurable (fun σ : RepOn D H => S σ i ((S σ i).adjoint v)) := by
    have h := (continuous_pointwiseSOTEval D H (g i * star (g i)) v).measurable
    simpa only [pointwiseSOTEval, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint,
      mul_apply_eq_comp, g, wordToeplitzRepresentationLetter] using h
  apply measurable_of_tendsto_metrizable
    (f := fun n σ => v - ∑ i ∈ Finset.range n, S σ i ((S σ i).adjoint v))
  · intro n
    exact measurable_const.sub ((Finset.range n).measurable_sum (fun i _ => hEval i))
  · exact tendsto_pi_nhds.2 fun σ =>
      tendsto_orthogonalIsometryVacuumProjection (S σ) (fockSector_letter_isometry ρ hρ σ)
        (fockSector_letters_orthogonal ρ hρ σ) v

theorem fockSector_vacuum_ne_bot_iff_exists_projection_ne_zero
    (v : ℕ → H) (hv : DenseRange v) (σ : RepOn D H) :
    orthogonalIsometryVacuum (S σ) ≠ ⊥ ↔
      ∃ n, fockSectorVacuumProjection ρ hρ σ (v n) ≠ 0 := by
  classical
  let V := orthogonalIsometryVacuum (S σ)
  let P := fockSectorVacuumProjection ρ hρ σ
  constructor
  · intro hV
    by_contra h
    have hZero : (fun x : H => P x) = fun _ => 0 := by
      refine Continuous.ext_on hv P.continuous continuous_const ?_
      rintro _ ⟨n, rfl⟩
      exact not_not.mp (not_exists.mp h n)
    apply hV
    apply le_antisymm _ bot_le
    intro x hx
    have hp : P x = x := (V.starProjection_eq_self_iff).2 hx
    exact (Submodule.mem_bot ℂ).mpr (hp.symm.trans (congrFun hZero x))
  · rintro ⟨n, hn⟩ hV
    apply hn
    have hP : P (v n) ∈ V := (V.orthogonalProjectionOnto (v n)).property
    exact (Submodule.mem_bot ℂ).mp (hV.le hP)

theorem measurableSet_fockSector_vacuum_ne_bot
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (v : ℕ → H) (hv : DenseRange v) :
    MeasurableSet {σ : RepOn D H | orthogonalIsometryVacuum (S σ) ≠ ⊥} := by
  have hset : {σ : RepOn D H | orthogonalIsometryVacuum (S σ) ≠ ⊥} =
      ⋃ n : ℕ, {σ : RepOn D H | fockSectorVacuumProjection ρ hρ σ (v n) ≠ 0} := by
    ext σ
    simpa only [Set.mem_ofPred_eq, Set.mem_iUnion] using
      fockSector_vacuum_ne_bot_iff_exists_projection_ne_zero ρ hρ v hv σ
  rw [hset]
  exact MeasurableSet.iUnion fun n =>
    (measurableSet_eq_fun (measurable_fockSectorVacuumProjection_apply ρ hρ (v n))
      measurable_const).compl

/-- Applying a fixed algebra element to a varying vector is jointly continuous for pointwise SOT. -/
theorem continuous_fockSector_representation_joint_apply (a : D) :
    Continuous (fun p : RepOn D H × H => p.1 a p.2) :=
  @continuous_representation_joint_apply (D) H _ _ _ _ a

/-- A fixed dense sequence projects to a dense sequence in the exact vacuum. -/
theorem denseRange_fockSector_projectedSequence
    (σ : RepOn D H) (v : ℕ → H) (hv : DenseRange v) :
    DenseRange
      (fun n => (orthogonalIsometryVacuum (S σ)).orthogonalProjectionOnto (v n)) := by
  let P := (orthogonalIsometryVacuum (S σ)).orthogonalProjectionOnto
  have hP : Function.Surjective P := fun z =>
    ⟨z, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z⟩
  exact hP.denseRange.comp hv P.continuous

/-- The projected sequence has measurable Gram entries, including with a coefficient insertion. -/
theorem measurable_fockSector_projected_coefficient
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (v : ℕ → H) (a : D) (i j : ℕ) :
    Measurable (fun σ : RepOn D H =>
      inner ℂ (fockSectorVacuumProjection ρ hρ σ (v i))
        (σ a (fockSectorVacuumProjection ρ hρ σ (v j)))) := by
  have hi := measurable_fockSectorVacuumProjection_apply ρ hρ (v i)
  have hj := measurable_fockSectorVacuumProjection_apply ρ hρ (v j)
  have hEval : Measurable (fun σ : RepOn D H =>
      σ a (fockSectorVacuumProjection ρ hρ σ (v j))) :=
    (continuous_fockSector_representation_joint_apply (ρ := ρ) (hρ := hρ) (H := H) a).measurable.comp
      (measurable_id.prodMk hj)
  exact (continuous_inner (𝕜 := ℂ) (E := H)).measurable.comp (hi.prodMk hEval)
#print axioms measurable_fockSector_projected_coefficient
#print axioms denseRange_fockSector_projectedSequence
#print axioms measurable_fockSectorVacuumProjection_apply
#print axioms fockSector_vacuum_ne_bot_iff_exists_projection_ne_zero
#print axioms measurableSet_fockSector_vacuum_ne_bot

end Papers.DixmierSpectra260926319v2.Certificate