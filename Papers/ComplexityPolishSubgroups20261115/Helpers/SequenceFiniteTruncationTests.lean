module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFiniteTruncationBounds

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set
open scoped ENNReal

variable (s : CofinalSystem) {G : Type*} [CommGroup G] [MetricSpace G]
  {α : CountableOrdinal}

/-- A positive stage bounds the pseudolength at a higher node by the
finite family of pseudolengths at its children below the cutoff.
The strict tolerance also covers an empty crossing family. -/
theorem nodePseudolength_finiteTruncation_lt_of_crossing {σ : Ordinal.{0}}
    (x : s.Ambient α G) (hx : x ∈ s.stageCarrier σ)
    (E : Set (s.Node α)) (hE : E.Finite) (hCut : ∀ v ∈ E, (s.level v).val < σ)
    (L : GroupNorm G) (hL : ∀ a b : G, dist a b = L (a⁻¹ * b))
    (u : s.Node α) (hu : σ < (s.level u).val)
    {ε : ℝ≥0∞} (hε : 0 < ε)
    (hChildren : ∀ n : ℕ,
      (s.level (s.child u (ne_of_gt (zero_le.trans_lt hu)) n)).val < σ →
        s.nodePseudolength L x (s.child u (ne_of_gt (zero_le.trans_lt hu)) n) < ε) :
    s.nodePseudolength L (s.finiteTruncation E x) u < ε := by
  let hu0 : (s.level u).val ≠ 0 := ne_of_gt (zero_le.trans_lt hu)
  let I := {i : ℕ // (s.level (s.child u hu0 i)).val < σ}
  let f (i : I) := extendedLength L (s.row x u hu0 i.val)
  have hBound : s.nodePseudolength L (s.finiteTruncation E x) u ≤ ⨆ i, f i :=
    s.nodePseudolength_finiteTruncation_le_crossing x hx E hE hCut L u hu0
  refine hBound.trans_lt ?_
  by_cases hI : Nonempty I
  · let : Nonempty I := hI
    let : Finite I := (BanachTree.finite_crossing_child_indices s u hu).to_subtype
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := f)
    rw [← hi]
    exact (s.nodeLength_le_nodePseudolength x hx L hL (s.child u hu0 i.val)
      i.property.le).trans_lt (hChildren i.val i.property)
  · let : IsEmpty I := not_nonempty_iff.mp hI
    rw [iSup_of_empty]
    exact hε

/-- The two families of node tests and the finite root sum in the
manuscript's W guarantee all displayed V tests for every strict-rank
finite truncation. -/
theorem finiteTruncation_passes_neighborhood_tests {σ : Ordinal.{0}} (hσα : σ < α.val)
    (hα : α.val ≠ 0) (x : s.Ambient α G) (hx : x ∈ s.stageCarrier σ)
    (E : Set (s.Node α)) (hE : E.Finite) (hCut : ∀ v ∈ E, (s.level v).val < σ)
    (F : Set (s.Node α)) (L : GroupNorm G) (hL : ∀ a b : G, dist a b = L (a⁻¹ * b))
    {ε : ℝ≥0∞} (hε : 0 < ε)
    (hRoot : (∑ n ∈ (s.finite_rootCrossingIndices hα hσα).toFinset,
      extendedLength L (s.rootRow x hα n)) < ε)
    (hLow : ∀ u ∈ F, (s.level u).val ≤ σ → s.nodePseudolength L x u < ε)
    (hChildren : ∀ u ∈ F, ∀ hu : σ < (s.level u).val, ∀ n : ℕ,
      (s.level (s.child u (ne_of_gt (zero_le.trans_lt hu)) n)).val < σ →
        s.nodePseudolength L x (s.child u (ne_of_gt (zero_le.trans_lt hu)) n) < ε) :
    (∑' n : ℕ, extendedLength L (s.rootRow (s.finiteTruncation E x) hα n)) < ε ∧
      ∀ u ∈ F, s.nodePseudolength L (s.finiteTruncation E x) u < ε := by
  have hSum := s.tsum_rootLength_finiteTruncation_le_crossingSum hσα hα x hx E hE hCut L
  refine ⟨hSum.trans_lt hRoot, ?_⟩
  intro u hu
  rcases le_or_gt (s.level u).val σ with h | h
  · exact (s.nodePseudolength_finiteTruncation_le x hx E hE
      (fun v hv ↦ (hCut v hv).le) L u).trans_lt (hLow u hu h)
  · exact s.nodePseudolength_finiteTruncation_lt_of_crossing x hx E hE hCut L hL u h hε
      (hChildren u hu h)

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
