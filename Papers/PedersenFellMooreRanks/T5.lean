module
public import Papers.PedersenFellMooreRanks.Helpers.PahorC0Decomposition

/-!
# Pahor homogeneous decomposition gate
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open Set
/-- For every locally compact Hausdorff group H and normal subgroup K, if H is second
countable and of type I and K is compact and contains all commutators, then
[the unitary dual of H admits a partition into open sets on each of which representation
dimension is constant, possibly infinite](goal).

M. Pahor (1993), The structure of certain group C*-algebras, Corollary 4;
handle cite:pahor-1993-corollary-4, DOI 10.1017/S0004972700012375. Dimensions are extended
naturals and the common dimension may be infinite. -/
-- @quoted-node: thm:pahor
theorem pahorStatement :
  ∀ (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] (K : Subgroup H) [K.Normal],
    Assumptions.pahor_group H K →
    ∃ (ι : Type (u + 1)) (U : ι → Set (UnitaryDual H)),
      (∀ i, IsOpen (U i)) ∧ Pairwise (fun i j ↦ Disjoint (U i) (U j)) ∧
      (⋃ i, U i) = univ ∧ ∀ i, ∃ d : ℕ∞, ∀ t ∈ U i, groupDimension H t = d :=
  pahor_open_partition_projection


end Papers.PedersenFellMooreRanks
