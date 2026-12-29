module

public import Papers.DixmierSpectra260926319v2.Certificate.FockSectorBorel
public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSGramRows
public import Toolkit.Foundations.Operator.WordToeplitzAlgebraAt

/-!
# Scalar Borel coordinates for vacuum compression

The existing Gram–Schmidt row calculus applies to the projected dense
sequence. Its normalized rows yield measurable matrix entries after
inserting a fixed algebra element between two residual vectors.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator
open CollapseS2FixedDimensionRepresentationSpace
open InnerProductSpace
open scoped CStarAlgebra

universe u w

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H]

variable (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 ℕ ℂ →L[ℂ] HilbertSumL2 ℕ ℂ))
  (hρ : Function.Injective ρ)

local notation "D" => WordToeplitzAlgebraAt (I := ℕ) (A := A) H (wordToeplitzCorrespondence ρ hρ)

variable (v : ℕ → H)

local notation "projectionVector" => fun (σ : RepOn D H) (i : ℕ) => fockSectorVacuumProjection ρ hρ σ (v i)

def fockSectorProjectionGram (σ : RepOn D H) (i j : ℕ) : ℂ :=
  inner ℂ (projectionVector σ i) (projectionVector σ j)

def fockSectorResidualCoefficient (σ : RepOn D H) (a : D) (i j : ℕ) : ℂ :=
  gramRowPair (fun k l => inner ℂ (projectionVector σ k) (σ a (projectionVector σ l))) (i + 1) (j + 1)
    (gramSchmidtNormalizedRow (fockSectorProjectionGram ρ hρ v σ) i)
    (gramSchmidtNormalizedRow (fockSectorProjectionGram ρ hρ v σ) j)

local instance : TopologicalSpace (RepOn D H) := pointwiseSOTTopology D H
local instance : MeasurableSpace (RepOn D H) := borel _

set_option synthInstance.maxHeartbeats 200000 in
-- The word Toeplitz algebra is a deeply nested type, so instance search needs more steps.
theorem measurable_fockSectorResidualCoefficient
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (a : D) (i j : ℕ) :
    Measurable (fun σ : RepOn D H => fockSectorResidualCoefficient ρ hρ v σ a i j) := by
  have hK (k l : ℕ) : Measurable (fun σ : RepOn D H => fockSectorProjectionGram ρ hρ v σ k l) := by
    simpa only [fockSectorProjectionGram, map_one, one_apply_eq_self] using
      measurable_fockSector_projected_coefficient ρ hρ v (1 : D) k l
  exact measurable_gramRowPair (measurable_fockSector_projected_coefficient ρ hρ v a)
    (measurable_gramSchmidtNormalizedRow hK i)
    (measurable_gramSchmidtNormalizedRow hK j) (i + 1) (j + 1)

theorem fockSectorResidualCoefficient_eq_inner (σ : RepOn D H) (a : D) (i j : ℕ) :
    fockSectorResidualCoefficient ρ hρ v σ a i j =
      inner ℂ (gramSchmidtNormed ℂ (projectionVector σ) i) (σ a (gramSchmidtNormed ℂ (projectionVector σ) j)) := by
  let z : ℕ → H := projectionVector σ
  let K := fockSectorProjectionGram ρ hρ v σ
  let c := gramSchmidtNormalizedRow K i
  let d := gramSchmidtNormalizedRow K j
  have hK (k l : ℕ) : K k l = inner ℂ (z k) (z l) := rfl
  have hmap : gramRowEval (fun k => σ a (z k)) (j + 1) d =
      σ a (gramRowEval z (j + 1) d) := by
    simp only [gramRowEval_apply, map_sum, map_smul]
  calc
    _ = inner ℂ (gramRowEval z (i + 1) c)
          (gramRowEval (fun k => σ a (z k)) (j + 1) d) :=
      gramRowPair_eq_inner z (fun k => σ a (z k)) (fun _ _ => rfl) (i + 1) (j + 1) c d
    _ = _ := by
      rw [hmap]
      exact congrArg₂ (fun x y : H => inner ℂ x (σ a y))
        (gramRowEval_gramSchmidtNormalizedRow z hK i)
        (gramRowEval_gramSchmidtNormalizedRow z hK j)

#print axioms measurable_fockSectorResidualCoefficient
#print axioms fockSectorResidualCoefficient_eq_inner

end Papers.DixmierSpectra260926319v2.Certificate