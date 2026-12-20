module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelCollapseComparison
public import Papers.ComplexityPolishSubgroups20261115.Helpers.MembershipCodeLanguage

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.MembershipCode

open FirstOrder Set

/-- Bounded collapse equality of the two roots, defined on the whole space of code pairs. -/
def compareRoots (α : CountableOrdinal) (p : MembershipCode × MembershipCode) : Prop :=
  collapseEqBelow p.1.edge p.2.edge α.val p.1.root p.2.root

variable [MeasurableSpace MembershipCode] [BorelSpace MembershipCode]

theorem measurableSet_compareRoots (α : CountableOrdinal) :
    MeasurableSet {p : MembershipCode × MembershipCode | compareRoots α p} := by
  have hEq : {p : MembershipCode × MembershipCode | compareRoots α p} =
      ⋃ a : ℕ, ⋃ b : ℕ, {p | p.1.root = a ∧ p.2.root = b ∧
        collapseEqBelow p.1.edge p.2.edge α.val a b} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun h ↦ ⟨p.1.root, p.2.root, rfl, rfl, h⟩,
      fun ⟨a, b, ha, hb, h⟩ ↦ by simpa only [compareRoots, ha, hb] using h⟩
  rw [hEq]
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.iUnion
  intro b
  have hR : ∀ i j, MeasurableSet {p : MembershipCode × MembershipCode | p.1.edge i j} :=
    fun i j ↦ (measurableSet_edge i j).preimage measurable_fst
  have hS : ∀ i j, MeasurableSet {p : MembershipCode × MembershipCode | p.2.edge i j} :=
    fun i j ↦ (measurableSet_edge i j).preimage measurable_snd
  exact ((measurableSet_singleton a).preimage (measurable_root.comp measurable_fst)).inter
    (((measurableSet_singleton b).preimage (measurable_root.comp measurable_snd)).inter
      (measurableSet_collapseEqBelow (fun p : MembershipCode × MembershipCode ↦ p.1.edge)
        (fun p : MembershipCode × MembershipCode ↦ p.2.edge) hR hS α a b))

omit [MeasurableSpace MembershipCode] [BorelSpace MembershipCode] in
/-- On valid codes the Borel comparison is precisely equality of the collapsed roots. -/
theorem compareRoots_iff_eq_collapse {α : CountableOrdinal} {c d : MembershipCode}
    (hc : c.valid α) (hd : d.valid α) :
    compareRoots α (c, d) ↔ collapse hc c.root = collapse hd d.root := by
  change collapseEqBelow c.edge d.edge α.val c.root d.root ↔ _
  rw [collapseEqBelow_iff hc.wellFounded hd.wellFounded]
  have hC : (hc.wellFounded.apply c.root).rank < α.val :=
    ((relationRankBelow_iff_rank_lt _ _ _).mp (hc.2.2.2.1 _ hc.1)).choose_spec
  have hD : (hd.wellFounded.apply d.root).rank < α.val :=
    ((relationRankBelow_iff_rank_lt _ _ _).mp (hd.2.2.2.1 _ hd.1)).choose_spec
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hC, hD, h⟩⟩

/-- The concrete binary isomorphism relation on the bounded-rank class is Borel. -/
theorem measurableSet_valid_languageIso (α : CountableOrdinal) :
    MeasurableSet {p : MembershipCode × MembershipCode | p.1.valid α ∧ p.2.valid α ∧
      Nonempty (@Language.Equiv language ℕ ℕ (toLanguageCode p.1).toStructure
        (toLanguageCode p.2).toStructure)} := by
  have hEq : {p : MembershipCode × MembershipCode | p.1.valid α ∧ p.2.valid α ∧
      Nonempty (@Language.Equiv language ℕ ℕ (toLanguageCode p.1).toStructure
        (toLanguageCode p.2).toStructure)} =
      {p | p.1.valid α} ∩ ({p | p.2.valid α} ∩ {p | compareRoots α p}) := by
    ext p
    constructor
    · rintro ⟨hC, hD, hI⟩
      exact ⟨hC, hD, (compareRoots_iff_eq_collapse hC hD).mpr
        ((collapse_root_eq_iff_languageIso hC hD).mpr hI)⟩
    · rintro ⟨hC, hD, hCmp⟩
      exact ⟨hC, hD, (collapse_root_eq_iff_languageIso hC hD).mp
        ((compareRoots_iff_eq_collapse hC hD).mp hCmp)⟩
  rw [hEq]
  exact ((measurableSet_valid α).preimage measurable_fst).inter
    (((measurableSet_valid α).preimage measurable_snd).inter (measurableSet_compareRoots α))

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.MembershipCode
