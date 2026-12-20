module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.CosetPointclasses
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BaireRestriction
public import Papers.ComplexityPolishSubgroups20261115.Foundations.ClosedCosetCover
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelSecondLevel
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# The full second-additive coset criterion, source Proposition 3.4

The cover used by ClosedCosetCover is now derived from an actual Borel reduction and the
proved continuity-on-a-comeagre-set theorem. The genuine same-space potential topology
supplies the Borel identity reduction. No compatible Polish group topology on H is assumed;
the target Polish topology witnessing potential complexity need not be a group topology.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CosetComplexity

open Set Filter Topology

universe u v

variable {G : Type u} [Group G] [tG : TopologicalSpace G] [IsTopologicalGroup G]
  [polishG : PolishSpace G]

/-- The source proof with an actual canonical-Borel measurable reduction. The closed-cover
agreement is derived, rather than assumed. Even equivalence of the target relation is not needed. -/
-- @node: helper:coset-sigma-two-borel-reduction-converse
theorem isSigma_two_of_measurable_reduction
    {Y : Type v} [tY : TopologicalSpace Y] [polishY : PolishSpace Y]
    (H : Subgroup G) (R : Set (Y × Y)) (hR : BorelHierarchy.IsSigma (Y × Y) 2 R)
    (f : G → Y) (hf : @Measurable G Y (@borel G tG) (@borel Y tY) f)
    (hRed : ∀ x y : G, x⁻¹ * y ∈ H ↔ (f x, f y) ∈ R) :
    BorelHierarchy.IsSigma G 2 (H : Set G) := by
  let : MeasurableSpace G := borel G
  let : MeasurableSpace Y := borel Y
  let : BorelSpace G := ⟨rfl⟩
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨C, hCG, hCD, hContinuous⟩ := exists_dense_isGδ_continuousOn_of_measurable hf
  have hC : C ∈ residual G := residual_of_dense_Gδ hCG hCD
  have hPair : ContinuousOn (Prod.map f f) (C ×ˢ C) := hContinuous.prodMap hContinuous
  obtain ⟨D, hD, hCover⟩ :=
    BorelHierarchy.exists_closed_cover_of_continuousOn hPair hR
  apply isSigma_two_of_residual_closed_cover H C hC D hD
  intro x hx y hy
  exact (hRed x y).trans (hCover (x, y) ⟨hx, hy⟩)

/-- The literal same-space potential topology yields the needed Borel identity reduction.
Both domain and target topology arguments are kept explicit; no topology on H is introduced. -/
theorem isSigma_two_of_potentialSigma (H : Subgroup G)
    (hPotential : PotentialComplexity.Sigma 2 (relation H)) :
    BorelHierarchy.IsSigma G 2 (H : Set G) := by
  obtain ⟨t, hPolish, hBorel, hClass⟩ := hPotential
  have hId : @Measurable G G (@borel G tG) (@borel G t) id :=
    PotentialComplexity.measurable_identity_of_borel_eq tG t hBorel
  exact isSigma_two_of_measurable_reduction
    (tG := tG) (polishG := polishG) (tY := t) (polishY := hPolish)
    H (relation H) hClass id hId (fun _ _ ↦ Iff.rfl)

/-- Source Proposition 3.4, for an ordinary Borel subgroup of a Polish group.
The proof in fact yields the equivalence without needing the Borel hypothesis separately. -/
-- @node: prop:prop-criterion
theorem potentialSigma_two_iff_isSigma_two (H : Subgroup G)
    (_hBorel : @MeasurableSet G (@borel G tG) (H : Set G)) :
    PotentialComplexity.Sigma 2 (relation H) ↔ BorelHierarchy.IsSigma G 2 (H : Set G) :=
  ⟨isSigma_two_of_potentialSigma H, potentialSigma_of_isSigma H 2⟩

set_option pp.explicit true in
#print isSigma_two_of_measurable_reduction
set_option pp.explicit true in
#print isSigma_two_of_potentialSigma
set_option pp.explicit true in
#print potentialSigma_two_iff_isSigma_two
#print axioms isSigma_two_of_measurable_reduction
#print axioms isSigma_two_of_potentialSigma
#print axioms potentialSigma_two_iff_isSigma_two

end Papers.ComplexityPolishSubgroups20261115.CosetComplexity
