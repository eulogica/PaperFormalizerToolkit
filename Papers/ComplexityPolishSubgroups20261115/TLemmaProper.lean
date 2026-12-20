module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorInsertionTopology
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceLengthStagePolish

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open SequenceGroups

/-- A single continuous homomorphism realizes every prescribed immediate
child value at every node of rank gamma. -/
-- @node: lem:lemma-proper
lemma proper (s : CofinalSystem) {G : Type*} [NormedCommGroup G]
    [CompleteSpace G] [SecondCountableTopology G] {α γ : CountableOrdinal}
    (hγ : 1 ≤ γ.val) (_hγα : γ.val ≤ α.val) :
    let hγPos : 0 < γ.val := (show (0 : Ordinal.{0}) < 1 by simp).trans_le hγ
    let P := s.exactBeforePolishSubgroup (G := G) (α := α) (γ := γ)
    ∃ Φ : (s.InteriorInsertionIndex α γ → G) →* P.subgroup,
      @Continuous _ _ inferInstance P.topology Φ ∧
      ∀ (z : s.InteriorInsertionIndex α γ → G) (u : s.Node α)
        (hu : (s.level u).val = γ.val) (i : ℕ),
        s.nodeValue (Φ z).val (s.interiorInsertionChild hγPos u hu i).val =
          z (s.interiorInsertionChild hγPos u hu i) := by
  dsimp only
  let hγPos : 0 < γ.val := (show (0 : Ordinal.{0}) < 1 by simp).trans_le hγ
  exact ⟨s.interiorInsertion hγPos, s.continuous_interiorInsertion hγPos,
    s.nodeValue_interiorInsertion hγPos⟩

end Papers.ComplexityPolishSubgroups20261115
