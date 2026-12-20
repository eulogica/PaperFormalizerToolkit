module

public import Papers.DixmierSpectra260926319v2.Certificate.FockSectorCompressionBasis
public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSCoefficientMeasurability
public import Toolkit.Foundations.Operator.WordToeplitzAlgebraAt

/-!
# Vacuum compression on fixed Hilbert models

A rank equivalence transfers the selected Hilbert basis to a fixed
space. The resulting unital representation has the Borel scalar
coordinates of the compressed coefficient action.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator
open CollapseS2FixedDimensionRepresentationSpace CollapseS2IrreducibleRepresentationGDelta
open scoped CStarAlgebra

universe u w

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H]

variable (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 ℕ ℂ →L[ℂ] HilbertSumL2 ℕ ℂ))
  (hρ : Function.Injective ρ)

local notation "X₀" => wordToeplitzCorrespondence ρ hρ
local notation "D" => WordToeplitzAlgebraAt (I := ℕ) (A := A) H X₀

variable (v : ℕ → H)

local notation "q" => fockSectorResidualTest ρ hρ v

def fockSectorRankIndex (k : ℕ) (s : nonzeroGramRowRankDomain q k) :
    FockSectorResidualIndex ρ hρ v s.val :=
  ⟨nonzeroGramRowIndex q k s, (nonzeroGramRowIndex_spec q k s).1⟩

def fockSectorResidualRankEquiv (σ : RepOn D H) :
    FockSectorResidualIndex ρ hρ v σ ≃ {k : ℕ // σ ∈ nonzeroGramRowRankDomain q k} where
  toFun i := ⟨nonzeroGramRowRank q σ i.val, ⟨i.val, i.property, rfl⟩⟩
  invFun k := fockSectorRankIndex ρ hρ v k.val ⟨σ, k.property⟩
  left_inv i := Subtype.ext ((nonzeroGramRowIndex_eq_iff _ _ _ _).2 ⟨i.property, rfl⟩)
  right_inv k := Subtype.ext ((nonzeroGramRowIndex_spec q k.val ⟨σ, k.property⟩).2)

def fockSectorFiniteRankEquiv {d : ℕ} (s : nonzeroGramRowFiniteDomain q d) :
    FockSectorResidualIndex ρ hρ v s.val ≃ Fin d :=
  (fockSectorResidualRankEquiv ρ hρ v s.val).trans
    { toFun := fun k => ⟨k.val, (s.property k.val).1 k.property⟩
      invFun := fun i => ⟨i.val, (s.property i.val).2 i.isLt⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Fin.ext rfl }

def fockSectorInfiniteRankEquiv (s : nonzeroGramRowInfiniteDomain q) :
    FockSectorResidualIndex ρ hρ v s.val ≃ ℕ :=
  (fockSectorResidualRankEquiv ρ hρ v s.val).trans
    { toFun := Subtype.val
      invFun := fun i => ⟨i, Set.mem_iInter.mp s.property i⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }

variable (hv : DenseRange v)

def fockSectorFixedCompression {ι : Type*} (σ : RepOn D H)
    (e : FockSectorResidualIndex ρ hρ v σ ≃ ι) : RepOn A (GNSModel ι) :=
  (reindexGNSHilbertBasis (fockSectorResidualHilbertBasis ρ hρ v σ hv) e).repr
    |>.conjStarAlgEquiv.toStarAlgHom.comp (fockSectorVacuumRepresentation ρ hρ σ)

theorem fockSectorFixedCompression_entry {ι : Type*} [DecidableEq ι] (σ : RepOn D H)
    (e : FockSectorResidualIndex ρ hρ v σ ≃ ι) (a : A) (i j : ι) :
    (fockSectorFixedCompression ρ hρ v hv σ e a (lp.single 2 j 1)) i =
      fockSectorResidualCoefficient ρ hρ v σ (toeplitzCoefficientGenerator X₀ a)
        (e.symm i).val (e.symm j).val := by
  let B := reindexGNSHilbertBasis (fockSectorResidualHilbertBasis ρ hρ v σ hv) e
  change (B.repr.conjStarAlgEquiv (fockSectorVacuumRepresentation ρ hρ σ a)
    (lp.single 2 j 1)) i = _
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, HilbertBasis.repr_symm_single,
    HilbertBasis.repr_apply_apply,
    fockSectorResidualCoefficient_eq_compressed ρ hρ v σ a (e.symm i) (e.symm j)]
  simp only [B, reindexGNSHilbertBasis_apply, fockSectorResidualHilbertBasis, HilbertBasis.coe_mk]

local instance : TopologicalSpace (RepOn D H) := pointwiseSOTTopology D H
local instance : MeasurableSpace (RepOn D H) := borel _

theorem measurable_fockSectorFixedCompression_of_ranks
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {ι T : Type*} [DecidableEq ι] [Countable ι] [MeasurableSpace T]
    (a : ℕ → A) (ha : DenseRange a) (σ : T → RepOn D H) (hσ : Measurable σ)
    (e : ∀ t, FockSectorResidualIndex ρ hρ v (σ t) ≃ ι) (rank : ι → ℕ)
    (hRank : ∀ t i, σ t ∈ nonzeroGramRowRankDomain q (rank i))
    (hIndex : ∀ t i, (e t).symm i = fockSectorRankIndex ρ hρ v (rank i) ⟨σ t, hRank t i⟩) :
    letI : TopologicalSpace (RepOn A (GNSModel ι)) := pointwiseSOTTopology A (GNSModel ι)
    letI : MeasurableSpace (RepOn A (GNSModel ι)) := borel _
    Measurable (fun t => fockSectorFixedCompression ρ hρ v hv (σ t) (e t)) := by
  letI : TopologicalSpace (RepOn A (GNSModel ι)) := pointwiseSOTTopology A (GNSModel ι)
  letI : MeasurableSpace (RepOn A (GNSModel ι)) := borel _
  apply measurable_gnsModelRep_of_coordinates a ha
  intro n i j
  let P := (nonzeroGramRowRankDomain q (rank i) ∩ nonzeroGramRowRankDomain q (rank j) :
    Set (RepOn D H))
  let toPair (t : T) : P := ⟨σ t, hRank t i, hRank t j⟩
  have hm : Measurable toPair := hσ.subtype_mk
  have hEntry := (measurable_fockSectorRankedResidualCoefficient ρ hρ v
    (toeplitzCoefficientGenerator X₀ (a n)) (rank i) (rank j)).comp hm
  have hEq (t : T) :
      gnsModelRepCoordinates a (fockSectorFixedCompression ρ hρ v hv (σ t) (e t)) n i j =
        fockSectorResidualCoefficient ρ hρ v (toPair t).val
          (toeplitzCoefficientGenerator X₀ (a n))
          (nonzeroGramRowIndex q (rank i) ⟨(toPair t).val, (toPair t).property.1⟩)
          (nonzeroGramRowIndex q (rank j) ⟨(toPair t).val, (toPair t).property.2⟩) := by
    unfold gnsModelRepCoordinates
    rw [fockSectorFixedCompression_entry, hIndex t i, hIndex t j] <;> rfl
  rw [funext hEq]
  exact hEntry

def fockSectorFiniteCompression (d : ℕ) (s : nonzeroGramRowFiniteDomain q d) :
    RepOn A (GNSModel (Fin d)) :=
  fockSectorFixedCompression ρ hρ v hv s.val (fockSectorFiniteRankEquiv ρ hρ v s)

def fockSectorInfiniteCompression (s : nonzeroGramRowInfiniteDomain q) :
    RepOn A (GNSModel ℕ) :=
  fockSectorFixedCompression ρ hρ v hv s.val (fockSectorInfiniteRankEquiv ρ hρ v s)

theorem measurable_fockSectorFiniteCompression
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (a : ℕ → A) (ha : DenseRange a) (d : ℕ) :
    letI : TopologicalSpace (RepOn A (GNSModel (Fin d))) :=
      pointwiseSOTTopology A (GNSModel (Fin d))
    letI : MeasurableSpace (RepOn A (GNSModel (Fin d))) := borel _
    Measurable (fockSectorFiniteCompression ρ hρ v hv d) := by
  let F := nonzeroGramRowFiniteDomain q d
  have hRank (s : F) (i : Fin d) : s.val ∈ nonzeroGramRowRankDomain q i.val :=
    (s.property i.val).2 i.isLt
  exact measurable_fockSectorFixedCompression_of_ranks ρ hρ v hv a ha
    (Subtype.val : F → RepOn D H) measurable_subtype_coe
    (fockSectorFiniteRankEquiv ρ hρ v) Fin.val hRank (fun _ _ => rfl)

theorem measurable_fockSectorInfiniteCompression
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (a : ℕ → A) (ha : DenseRange a) :
    letI : TopologicalSpace (RepOn A (GNSModel ℕ)) := pointwiseSOTTopology A (GNSModel ℕ)
    letI : MeasurableSpace (RepOn A (GNSModel ℕ)) := borel _
    Measurable (fockSectorInfiniteCompression ρ hρ v hv) := by
  let F := nonzeroGramRowInfiniteDomain q
  have hRank (s : F) (i : ℕ) : s.val ∈ nonzeroGramRowRankDomain q i :=
    Set.mem_iInter.mp s.property i
  exact measurable_fockSectorFixedCompression_of_ranks ρ hρ v hv a ha
    (Subtype.val : F → RepOn D H) measurable_subtype_coe
    (fockSectorInfiniteRankEquiv ρ hρ v) id hRank (fun _ _ => rfl)

theorem isIrreducibleRep_fockSectorFixedCompression
    {ι : Type*} [Nontrivial (GNSModel ι)] (σ : RepOn D H) (hσ : IsIrreducibleRep σ)
    (hV : orthogonalIsometryVacuum (wordToeplitzRepresentationLetter ρ hρ σ) ≠ ⊥)
    (e : FockSectorResidualIndex ρ hρ v σ ≃ ι) :
    IsIrreducibleRep (fockSectorFixedCompression ρ hρ v hv σ e) := by
  let V := orthogonalIsometryVacuum (wordToeplitzRepresentationLetter ρ hρ σ)
  letI : Nontrivial V := nontrivial_fockSectorVacuum_of_ne_bot ρ hρ σ hV
  let U := (reindexGNSHilbertBasis (fockSectorResidualHilbertBasis ρ hρ v σ hv) e).repr
  let P := fockSectorVacuumRepresentation ρ hρ σ
  exact isIrreducibleRep_of_unitaryIntertwiner P _ U
    (transportRepresentation_intertwines U P)
    (fockSectorVacuumRepresentation_irreducible ρ hρ σ U hσ hV)
#print axioms measurable_fockSectorFiniteCompression
#print axioms measurable_fockSectorInfiniteCompression
#print axioms isIrreducibleRep_fockSectorFixedCompression
#print axioms fockSectorFixedCompression_entry
#print axioms measurable_fockSectorFixedCompression_of_ranks

end Papers.DixmierSpectra260926319v2.Certificate