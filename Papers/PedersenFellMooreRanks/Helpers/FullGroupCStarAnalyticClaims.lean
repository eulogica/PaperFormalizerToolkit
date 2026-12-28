module
public import Papers.PedersenFellMooreRanks.Helpers.GroupAlgebras
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # Representations of the full group C*-algebra

The universal property of the full group C*-algebra, the disintegration of its nondegenerate
representations, and the equality of the bicommutants of a unitary representation and its
integrated form are proved here for every locally compact Hausdorff group. Density and the
universal seminorm construction are proved separately; factoriality follows from the bicommutant
equality. The narrower statement for a single universe is a consequence.
-/
@[expose] public section

namespace Papers.PedersenFellMooreRanks
open Set
universe u v
-- @node: helper:blackadarFullGroupCStarAnalyticStatement
/-- The [full group C*-algebra analytic assertion](goal) says that, for every locally compact
Hausdorff group equipped with its Borel measurable structure, [every complex star-algebra
homomorphism from its Haar L1 algebra into any C*-algebra that is bounded in the L1 norm
extends uniquely to the full group C*-algebra](step:1), [every nondegenerate Hilbert-space
representation of the full group C*-algebra comes from a unique strongly continuous unitary
group action on the same Hilbert space by integration](step:2), and [every strongly continuous
unitary group representation and its integrated form have the same bicommutant and are
irreducible exactly when each other is](step:3).

The bicommutant is the set of operators commuting with every operator that commutes with the
represented action. The target algebra and Hilbert space may lie in a different universe from
the group. -/
def blackadarFullGroupCStarAnalyticStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G],
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let j := fun f : HaarL1 G ↦ fullGroupCStarCompletionMap G
    (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule f)
  (∀ (D : Type v) [NonUnitalCStarAlgebra D]
    (φ : HaarUniversal.Algebra G (haarL1GroupAlgebra G) →⋆ₙₐ[ℂ] D),
    (∃ C : NNReal, ∀ f, ‖φ f‖₊ ≤ C * ‖(show HaarL1 G from f)‖₊) →
    ∃! Φ : FullGroupCStarAlgebra G →⋆ₙₐ[ℂ] D, ∀ f : HaarL1 G, Φ (j f) = φ f) ∧
  (∀ π : HilbertRepresentation.{u, v} (FullGroupCStarAlgebra G),
    ∃! op : G → π.H →L[ℂ] π.H,
      ∃ (mapOne : op 1 = 1) (mapMul : ∀ g h, op (g * h) = op g * op h)
        (unitary : ∀ g, star (op g) * op g = 1 ∧ op g * star (op g) = 1)
        (stronglyContinuous : ∀ ξ : π.H, Continuous (fun g ↦ op g ξ)),
        integratedForm G
          { H := π.H, op := op, map_one := mapOne, map_mul := mapMul,
            isUnitary := unitary, stronglyContinuous := stronglyContinuous } = π.ρ) ∧
  (∀ π : StronglyContinuousUnitaryRepresentation.{u, v} G,
    Set.centralizer (Set.centralizer (Set.range π.op)) =
      Set.centralizer (Set.centralizer (Set.range (integratedForm G π))) ∧
    (π.IsIrreducible ↔ (integratedHilbertRepresentation G π).IsIrreducible))

-- @node: helper:commute-integratedForm-iff
/-- For [a strongly continuous unitary representation π of G](hyp:π), [a bounded operator commutes
with all operators of π exactly when it commutes with all operators of its integrated
form](goal). -/
lemma centralizer_integratedForm (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (π : StronglyContinuousUnitaryRepresentation.{u, v} G) :
    Set.centralizer (Set.range π.op) = Set.centralizer (Set.range (integratedForm G π)) := by
  ext T
  have h1 := integratedForm_intertwines_iff G π π T
  constructor
  · rintro hT _ ⟨a, rfl⟩
    ext ξ
    refine (h1.mp (fun x η ↦ ?_) a ξ).symm
    exact (congrArg (fun A : π.H →L[ℂ] π.H ↦ A η) (hT _ ⟨x, rfl⟩)).symm
  · rintro hT _ ⟨x, rfl⟩
    ext ξ
    refine (h1.mpr (fun a η ↦ ?_) x ξ).symm
    exact (congrArg (fun A : π.H →L[ℂ] π.H ↦ A η) (hT _ ⟨a, rfl⟩)).symm

-- @node: helper:irreducible-integratedForm-iff
/-- [A strongly continuous unitary representation of G is irreducible exactly when its integrated
representation of the full group C*-algebra is](goal). -/
lemma isIrreducible_integrated_iff (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (π : StronglyContinuousUnitaryRepresentation.{u, v} G) :
    π.IsIrreducible ↔ (integratedHilbertRepresentation G π).IsIrreducible := by
  refine and_congr_right fun _ ↦ forall_congr' fun V ↦ forall_congr' fun hV ↦ ?_
  exact imp_congr_left (integratedForm_invariant_iff G π hV)

-- @node: helper:fullGroupCStar-universal-extension
/-- [Every *-homomorphism from the Haar L1 algebra of G to a C*-algebra that is bounded in the L1
norm](hyp:hφ) [extends uniquely to the full group C*-algebra](goal). -/
theorem fullGroupCStar_existsUnique_extension (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    {D : Type v} [NonUnitalCStarAlgebra D]
    (φ : HaarUniversal.Algebra G (haarL1GroupAlgebra G) →⋆ₙₐ[ℂ] D) {C : ℝ}
    (hφ : ∀ f, ‖φ f‖ ≤ C * ‖(show HaarL1 G from f)‖) :
    ∃! Φ : FullGroupCStarAlgebra G →⋆ₙₐ[ℂ] D, ∀ f : HaarL1 G,
      Φ (fullGroupCStarCompletionMap G
        (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule f)) = φ f := by
  let L1 := haarL1GroupAlgebra G
  let p := HaarUniversal.data G L1
  have h1 : ∀ f : HaarUniversal.Algebra G L1, ‖φ f‖ ≤ p.seminorm f :=
    HaarUniversal.norm_le_seminorm L1 φ hφ
  refine ⟨CanonicalCStarCompletion.lift p φ h1, fun f ↦ ?_, fun Ψ hΨ ↦ ?_⟩
  · exact CanonicalCStarCompletion.lift_of p φ h1 (show HaarUniversal.Algebra G L1 from f)
  · exact CanonicalCStarCompletion.lift_unique p φ h1 Ψ fun f ↦ hΨ (show HaarL1 G from f)

-- @node: lem:blackadar-full-group-cstar-representation
/-- [The full group C*-algebra has the universal property for bounded *-homomorphisms of the Haar
L1 algebra; its nondegenerate representations come from unique strongly continuous unitary
representations of the group; and integration preserves bicommutants and irreducibility](goal)
(Blackadar 2006, Theorem II.10.2.2 and §§II.10.2.3–II.10.2.4, printed p. 198). The target algebra
and the Hilbert spaces may lie in any universe. -/
theorem blackadarFullGroupCStarAnalytic_source :
    blackadarFullGroupCStarAnalyticStatement.{u, v} := by
  intro G _ _ _ _ _
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  refine ⟨fun D _ φ ⟨C, hC⟩ ↦ ?_, fun π ↦ ?_, fun π ↦ ⟨?_, isIrreducible_integrated_iff G π⟩⟩
  · exact fullGroupCStar_existsUnique_extension G φ (C := C) fun f ↦ by exact_mod_cast hC f
  · obtain ⟨ρ, hρ, h1⟩ := exists_group_representation G π
    let σ := unitaryOfContractive hρ
    refine ⟨ρ, ⟨σ.map_one, σ.map_mul, σ.isUnitary, σ.stronglyContinuous, h1⟩, ?_⟩
    rintro op ⟨h2, h3, h4, h5, h6⟩
    let τ : StronglyContinuousUnitaryRepresentation.{u, v} G :=
      { H := π.H, op := op, map_one := h2, map_mul := h3, isUnitary := h4,
        stronglyContinuous := h5 }
    have h7 : integratedForm G τ = integratedForm G σ := h6.trans h1.symm
    funext x
    ext ξ
    exact (integratedForm_intertwines_iff G τ σ (ContinuousLinearMap.id ℂ π.H)).mpr
      (fun a η ↦ congrArg (fun φ : FullGroupCStarAlgebra G →⋆ₙₐ[ℂ] (π.H →L[ℂ] π.H) ↦ φ a η) h7) x ξ
  · rw [centralizer_integratedForm]

-- @node: helper:factorProperty-iff-of-operatorSets-eq
/-- For [two sets S and T in a multiplicative system with complex scalar multiplication](hyp:S,T),
if [S equals T](hyp:hST), then [every element of S commuting with all of S is a scalar multiple
of the identity exactly when every element of T commuting with all of T is a scalar multiple
of the identity](goal). -/
lemma factorProperty_iff_of_operatorSets_eq {E : Type*} [Monoid E] [SMul ℂ E]
    (S T : Set E) (hST : S = T) :
    (∀ a ∈ S ∩ Set.centralizer S, ∃ c : ℂ, a = c • (1 : E)) ↔
      (∀ a ∈ T ∩ Set.centralizer T, ∃ c : ℂ, a = c • (1 : E)) := by
  rw [hST]

-- @node: helper:blackadarFullGroupCStarRepresentationStatement-of-analytic
/-- Assuming [the full group C*-algebra analytic assertion](hyp:hAnalytic), [for every locally
compact Hausdorff group equipped with its Borel measurable structure, each nondegenerate
representation of its full group C*-algebra is the integrated form of a unique strongly
continuous unitary group action on the same Hilbert space, and every strongly continuous
unitary group representation is irreducible exactly when its integrated representation is
irreducible](goal).

Here the group and Hilbert spaces lie in the same universe. -/
theorem blackadarFullGroupCStarRepresentationStatement_of_analytic
    (hAnalytic : blackadarFullGroupCStarAnalyticStatement.{u, u}) :
    ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [LocallyCompactSpace G] [T2Space G],
    letI : MeasurableSpace G := borel G
    letI : BorelSpace G := ⟨rfl⟩
    (∀ π : HilbertRepresentation.{u, u} (FullGroupCStarAlgebra G),
      ∃! op : G → π.H →L[ℂ] π.H,
        ∃ (mapOne : op 1 = 1) (mapMul : ∀ g h, op (g * h) = op g * op h)
          (unitary : ∀ g, star (op g) * op g = 1 ∧ op g * star (op g) = 1)
          (stronglyContinuous : ∀ ξ : π.H, Continuous (fun g ↦ op g ξ)),
          integratedForm G
            { H := π.H, op := op, map_one := mapOne, map_mul := mapMul,
              isUnitary := unitary, stronglyContinuous := stronglyContinuous } = π.ρ) ∧
    (∀ π : StronglyContinuousUnitaryRepresentation.{u, u} G,
      π.IsIrreducible ↔ (integratedHilbertRepresentation G π).IsIrreducible) := by
  intro G _ _ _ _ _
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  exact ⟨(hAnalytic G).2.1, fun π ↦ ((hAnalytic G).2.2 π).2⟩
end Papers.PedersenFellMooreRanks

