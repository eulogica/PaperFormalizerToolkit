module
public import Papers.PedersenFellMooreRanks.Helpers.GroupAlgebras
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # Published full-group analytic payload and proved projections

The remaining published analytic proposition is an explicitly registered literature input.
Density and the universal seminorm construction are proved separately; factoriality follows
from the bicommutant equality. The former narrow public API is a proved projection.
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

/-- Blackadar (2006), Operator Algebras, DOI 10.1007/3-540-28517-2,
Theorem II.10.2.2 and Sections II.10.2.3–II.10.2.4, printed p.198 (PDF p.213).
This is the published Haar-L1 analytic input, with independent target/Hilbert universes.
The universal extension is the universal-envelope consequence of II.10.2.3; the inverse,
bicommutants and irreducibility are II.10.2.2–4. Density/norm and factoriality are proved
separately. Bounded repository searches and actual partial completion/bicommutant sources
are preserved in the source review; no exact locally compact Haar-L1 result was found. -/
-- @source-axiom: lem:blackadar-full-group-cstar-representation
axiom blackadarFullGroupCStarAnalytic_source :
  blackadarFullGroupCStarAnalyticStatement.{u, v}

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

