module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSCoefficientMeasurability

/-!
# Borel GNS maps on the fixed-dimension strata

The finite and countably infinite strata carry the ranked basis on the
fixed coordinate Hilbert spaces. On each stratum the actual transported
representation is Borel for the pointwise strong operator topology.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed
open CollapseS2FixedDimensionRepresentationSpace

universe u

variable {A : Type u} [CStarAlgebra A]

local notation "Pure" => {f : WeakDual ℂ A // IsPureState f}

/-- Conjugating the GNS action along a basis with specified ranks gives a
Borel representation whenever the varying states are Borel. -/
theorem measurable_pureStateGNSFixedRep_of_ranks {ι X : Type*} [Countable ι]
    [DecidableEq ι] [MeasurableSpace X] [MeasurableSpace Pure] [BorelSpace Pure]
    (a : ℕ → A) (ha : DenseRange a) (F : X → Pure) (hF : Measurable F)
    (e : ∀ x, PureStateGNSResidualIndex a (F x) ≃ ι) (rank : ι → ℕ)
    (hRank : ∀ x i, F x ∈ nonzeroGramRowRankDomain (pureStateGNSGramDiagonal a) (rank i))
    (hIndex : ∀ x i, (e x).symm i =
      pureStateGNSRankIndex a (rank i) ⟨F x, hRank x i⟩) :
    letI : TopologicalSpace (RepOn A (GNSModel ι)) := pointwiseSOTTopology A (GNSModel ι)
    letI : MeasurableSpace (RepOn A (GNSModel ι)) := borel (RepOn A (GNSModel ι))
    Measurable (fun x => pureStateGNSFixedRep (pureStateGNS (F x)) a ha (e x)) := by
  letI : TopologicalSpace (RepOn A (GNSModel ι)) := pointwiseSOTTopology A (GNSModel ι)
  letI : MeasurableSpace (RepOn A (GNSModel ι)) := borel (RepOn A (GNSModel ι))
  apply measurable_gnsModelRep_of_coordinates a ha
  intro n i j
  let toPair (x : X) : pureStateGNSTwoRankDomain a (rank i) (rank j) :=
    ⟨F x, hRank x i, hRank x j⟩
  have hPair : Measurable toPair := hF.subtype_mk (h := fun x => ⟨hRank x i, hRank x j⟩)
  have hEntry :
      (fun x => gnsModelRepCoordinates a (pureStateGNSFixedRep (pureStateGNS (F x)) a ha (e x))
        n i j) =
      fun x => pureStateGNSRankedMatrixEntry a (a n) (rank i) (rank j) (toPair x) := by
    funext x
    unfold gnsModelRepCoordinates
    rw [pureStateGNSFixedRep_entry, hIndex x i, hIndex x j]
    exact (pureStateGNSRankedMatrixEntry_eq_inner a (a n) (rank i) (rank j)
      (toPair x) (pureStateGNS (F x)) ha).symm
  rw [hEntry]
  exact (measurable_pureStateGNSRankedMatrixEntry a (a n) (rank i) (rank j)).comp hPair

/-- The representation on the fixed finite-dimensional model. -/
noncomputable def pureStateGNSFiniteRep (a : ℕ → A) (ha : DenseRange a) (d : ℕ)
    (f : nonzeroGramRowFiniteDomain (pureStateGNSGramDiagonal a) d) :
    RepOn A (GNSModel (Fin d)) :=
  pureStateGNSFixedRep (pureStateGNS f.val) a ha (pureStateGNSFiniteRankEquiv a f.val f.property)

/-- The representation on the fixed countably infinite model. -/
noncomputable def pureStateGNSInfiniteRep (a : ℕ → A) (ha : DenseRange a)
    (f : nonzeroGramRowInfiniteDomain (pureStateGNSGramDiagonal a)) :
    RepOn A (GNSModel ℕ) :=
  pureStateGNSFixedRep (pureStateGNS f.val) a ha (pureStateGNSInfiniteRankEquiv a f.val f.property)

/-- The finite-dimensional GNS representation map is Borel on its dimension stratum. -/
theorem measurable_pureStateGNSFiniteRep [MeasurableSpace Pure] [BorelSpace Pure]
    (a : ℕ → A) (ha : DenseRange a) (d : ℕ) :
    letI : TopologicalSpace (RepOn A (GNSModel (Fin d))) :=
      pointwiseSOTTopology A (GNSModel (Fin d))
    letI : MeasurableSpace (RepOn A (GNSModel (Fin d))) := borel (RepOn A (GNSModel (Fin d)))
    Measurable (pureStateGNSFiniteRep a ha d) := by
  let D := nonzeroGramRowFiniteDomain (pureStateGNSGramDiagonal a) d
  have hRank (f : D) (i : Fin d) :
      f.val ∈ nonzeroGramRowRankDomain (pureStateGNSGramDiagonal a) i.val :=
    (f.property i.val).mpr i.isLt
  exact measurable_pureStateGNSFixedRep_of_ranks a ha (Subtype.val : D → Pure)
    measurable_subtype_coe (fun f => pureStateGNSFiniteRankEquiv a f.val f.property)
    Fin.val hRank (fun _ _ => rfl)

/-- The countably infinite GNS representation map is Borel on its dimension stratum. -/
theorem measurable_pureStateGNSInfiniteRep [MeasurableSpace Pure] [BorelSpace Pure]
    (a : ℕ → A) (ha : DenseRange a) :
    letI : TopologicalSpace (RepOn A (GNSModel ℕ)) := pointwiseSOTTopology A (GNSModel ℕ)
    letI : MeasurableSpace (RepOn A (GNSModel ℕ)) := borel (RepOn A (GNSModel ℕ))
    Measurable (pureStateGNSInfiniteRep a ha) := by
  let D := nonzeroGramRowInfiniteDomain (pureStateGNSGramDiagonal a)
  have hRank (f : D) (i : ℕ) :
      f.val ∈ nonzeroGramRowRankDomain (pureStateGNSGramDiagonal a) i :=
    Set.mem_iInter.mp (show f.val ∈ ⋂ k, nonzeroGramRowRankDomain
      (pureStateGNSGramDiagonal a) k from f.property) i
  exact measurable_pureStateGNSFixedRep_of_ranks a ha (Subtype.val : D → Pure)
    measurable_subtype_coe (fun f => pureStateGNSInfiniteRankEquiv a f.val f.property)
    id hRank (fun _ _ => rfl)

end Papers.DixmierSpectra260926319v2.Certificate
