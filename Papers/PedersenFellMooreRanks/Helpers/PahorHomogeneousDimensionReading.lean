module
public import Papers.PedersenFellMooreRanks.Helpers.PahorC0Decomposition
public import Papers.PedersenFellMooreRanks.Helpers.CStarSurjectiveDual
public import Papers.PedersenFellMooreRanks.Helpers.CitedGroupAlgebras

/-!
# The homogeneous-summand dimension reading of Pahor

The witness is a decomposition of the actual full group C*-algebra. Its summand
representations pull back through actual surjective coordinate maps, then correspond
to group representations through the integrated-form homeomorphism. Dimensions
remain in the extended naturals throughout, with no Moore or finiteness premise.
-/

@[expose] public section

universe u
namespace Papers.PedersenFellMooreRanks

section DimensionBridge
variable (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H]

/-- If [the homeomorphism between the group and algebra duals sends each irreducible
group representation to the class of its integrated representation](hyp:he), then
[the dimension of any group-dual point equals the dimension of its image in the
algebra dual, including infinite dimensions](goal). -/
-- @node: helper:pahor-integrated-dual-dimension
lemma pahorIntegratedDual_dimension
    (e : UnitaryDual H ≃ₜ AlgebraDual.{u, u} (GroupAlgebra H))
    (he : ∀ π : GroupIrreducibleRepresentation H,
      ∃ hπ : (groupIntegratedRepresentation H π.1).IsIrreducible,
        e (Quotient.mk _ π) = Quotient.mk _ ⟨groupIntegratedRepresentation H π.1, hπ⟩)
    (t : UnitaryDual H) :
    groupDimension H t = algebraDimension (GroupAlgebra H) (e t) := by
  let π : GroupIrreducibleRepresentation H := Quotient.out t
  obtain ⟨hπ, hclass⟩ := he π
  let πA : IrreducibleHilbertRepresentation (GroupAlgebra H) :=
    ⟨groupIntegratedRepresentation H π.1, hπ⟩
  have hclass' : e t = Quotient.mk _ πA := by
    rw [← Quotient.out_eq t]
    exact hclass
  calc
    groupDimension H t = HilbertRepresentation.hilbertDimension π.1.H := rfl
    _ = algebraDimension (GroupAlgebra H) (Quotient.mk _ πA) := by
      change HilbertRepresentation.hilbertDimension πA.1.H =
        algebraDimension (GroupAlgebra H) (Quotient.mk _ πA)
      exact (algebraDimension_eq (GroupAlgebra H) πA).symm
    _ = algebraDimension (GroupAlgebra H) (e t) := congrArg _ hclass'.symm

omit [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] in
/-- [The dimension assigned to the equivalence class of an irreducible group
representation equals the Hilbert-space dimension of that representation, including
when it is infinite](goal). -/
-- @node: helper:pahor-raw-group-dimension
lemma pahorGroupDimension_mk (π : GroupIrreducibleRepresentation H) :
    groupDimension H (Quotient.mk _ π) =
      HilbertRepresentation.hilbertDimension π.1.H := by
  have hrel := @Quotient.exact _ (irreducibleGroupRepresentationSetoid H)
    (Quotient.out (Quotient.mk _ π)) π (Quotient.out_eq (Quotient.mk _ π))
  change GroupRepresentationUnitaryEquivalent H
    (Quotient.out (Quotient.mk _ π)).1 π.1 at hrel
  obtain ⟨U, _⟩ := hrel
  exact hilbertDimension_eq_of_linearEquiv U.toLinearEquiv

/-- Identification data for an ACTUAL decomposition of C*(H). The typed parameter D already
contains the completed c0-sum star-algebra equivalence, Type I summands, and their common ENat
dimensions. No existence of such a decomposition is asserted by this reading data. -/
-- @node: helper:pahor-homogeneous-dimension-data
structure PahorHomogeneousDimensionRealization
    (D : HomogeneousC0Decomposition (GroupAlgebra H)) where
  dualIdentification : UnitaryDual H ≃ₜ AlgebraDual.{u, u} (GroupAlgebra H)
  integrated_class : ∀ π : GroupIrreducibleRepresentation H,
    ∃ hπ : (groupIntegratedRepresentation H π.1).IsIrreducible,
      dualIdentification (Quotient.mk _ π) =
        Quotient.mk _ ⟨groupIntegratedRepresentation H π.1, hπ⟩
  group_dimension : ∀ t : UnitaryDual H,
    groupDimension H t = algebraDimension (GroupAlgebra H) (dualIdentification t)
  raw_group_dimension : ∀ π : GroupIrreducibleRepresentation H,
    groupDimension H (Quotient.mk _ π) = HilbertRepresentation.hilbertDimension π.1.H
  raw_summand_dimension :
    letI : ∀ i, NonUnitalCStarAlgebra (D.algebra i) := D.cstar
    ∀ i (π : IrreducibleHilbertRepresentation.{u, u} (D.algebra i)),
      HilbertRepresentation.hilbertDimension π.1.H = D.dimension i
  summand_group_dimension :
    letI : ∀ i, NonUnitalCStarAlgebra (D.algebra i) := D.cstar
    ∀ i (t : AlgebraDual.{u, u} (D.algebra i)),
      groupDimension H (dualIdentification.symm
        (surjectiveDualPullback (D.coordinate i) (D.coordinate_surjective i) t)) = D.dimension i

/-- [Every homogeneous c₀ decomposition of the full group C*-algebra admits an
integrated-form identification of the group and algebra duals that preserves dimensions,
identifies raw representation dimensions with their class dimensions, and gives each
representation pulled back from a summand that summand's prescribed dimension](goal).

This generic assembler does not use Pahor's existence theorem or a Moore assumption. -/
-- @node: helper:pahor-homogeneous-dimension-realization
lemma pahorHomogeneousDimensionRealization_exists
    (D : HomogeneousC0Decomposition (GroupAlgebra H)) :
    Nonempty (PahorHomogeneousDimensionRealization H D) := by
  obtain ⟨e, he⟩ := groupAlgebraDualEquivalence_exists H
  refine ⟨{ dualIdentification := e
            integrated_class := he
            group_dimension := pahorIntegratedDual_dimension H e he
            raw_group_dimension := pahorGroupDimension_mk H
            raw_summand_dimension := ?_
            summand_group_dimension := ?_ }⟩
  · let : ∀ i, NonUnitalCStarAlgebra (D.algebra i) := D.cstar
    intro i π
    exact (algebraDimension_eq (D.algebra i) π).symm.trans
      (D.homogeneous i (Quotient.mk _ π))
  · let : ∀ i, NonUnitalCStarAlgebra (D.algebra i) := D.cstar
    intro i t
    calc
      groupDimension H (e.symm
          (surjectiveDualPullback (D.coordinate i) (D.coordinate_surjective i) t)) =
          algebraDimension (GroupAlgebra H)
            (e (e.symm (surjectiveDualPullback (D.coordinate i) (D.coordinate_surjective i) t))) :=
        pahorIntegratedDual_dimension H e he _
      _ = algebraDimension (GroupAlgebra H)
            (surjectiveDualPullback (D.coordinate i) (D.coordinate_surjective i) t) := by
        rw [e.apply_symm_apply]
      _ = algebraDimension (D.algebra i) t :=
        surjectiveDualPullback_dimension (D.coordinate i) (D.coordinate_surjective i) t
      _ = D.dimension i := D.homogeneous i t

/-- If [H is second countable and Type I, K is compact, and H modulo K is
abelian](hyp:h), then [its full group C*-algebra has a homogeneous c₀ decomposition
with an integrated-form dual identification preserving dimensions and matching each
summand's representation dimensions with the corresponding group dimensions](goal).

The dimension reading above does not depend on this corollary or make Pahor's theorem
conditional on itself. -/
-- @node: helper:pahor-realized-decomposition-from-source
lemma pahorHomogeneousDimensionRealization_of_pahor (K : Subgroup H) [K.Normal]
    (h : Assumptions.pahor_group H K) :
    ∃ D : HomogeneousC0Decomposition (GroupAlgebra H),
      Nonempty (PahorHomogeneousDimensionRealization H D) := by
  obtain ⟨D⟩ := pahor_homogeneous_c0 H K h
  exact ⟨D, pahorHomogeneousDimensionRealization_exists H D⟩

end DimensionBridge

namespace Assumptions
/-- The [homogeneous dimension reading assertion](goal) says that every homogeneous
c₀ decomposition of the full C*-algebra of a locally compact Hausdorff group admits
an integrated-form identification of the group and algebra duals preserving dimensions,
with raw representation dimensions agreeing with class dimensions and each summand's
prescribed dimension agreeing with the corresponding group dimensions, including infinity. -/
-- @node: ass:pin-30
def pahorHomogeneousDimensionReading : Sort 0 :=
  ∀ (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H]
    (D : HomogeneousC0Decomposition (GroupAlgebra H)),
    Nonempty (PahorHomogeneousDimensionRealization H D)
end Assumptions

/-- [Every homogeneous c₀ decomposition of the full C*-algebra of a locally compact
Hausdorff group admits an integrated-form dual identification that preserves dimensions,
identifies raw representation dimensions with class dimensions, and matches each
summand's prescribed dimension with the corresponding group dimensions](goal).

This follows from the proved integrated-form and coordinate bridges; it does not use
Pahor's source axiom or add a premise to the cited theorem. -/
-- @node: helper:pahor-homogeneous-reading-proof
theorem pahorHomogeneousDimensionReading_holds :
    Assumptions.pahorHomogeneousDimensionReading.{u} := by
  intro H _ _ _ _ _ D
  exact pahorHomogeneousDimensionRealization_exists H D

end Papers.PedersenFellMooreRanks
