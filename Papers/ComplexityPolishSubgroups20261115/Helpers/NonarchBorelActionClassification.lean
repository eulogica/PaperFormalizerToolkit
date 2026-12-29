module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.CategoryQuantifier
public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchActionClassification

/-!
# Borel actions of non-Archimedean Polish groups

Every Borel action of a non-Archimedean Polish group on a standard Borel space is classifiable by
countable structures. The structure of a point records, for each coset of an open subgroup and each
set of a countable family that separates points, whether the set is hit by the translates of the
point along the coset on a set that is not meagre. No topology that makes the action continuous is
needed.
-/

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.NonarchAction

open Set Filter Topology TopologicalSpace

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type v} [MulAction G X]

/-- The elements of a coset. -/
def cosetSet {U : ℕ → OpenSubgroup G} (q : Cosets U) : Set G :=
  {g | (QuotientGroup.mk g : G ⧸ (U q.1).toSubgroup) = q.2}

theorem isOpen_cosetSet {U : ℕ → OpenSubgroup G} (q : Cosets U) : IsOpen (cosetSet q) := by
  obtain ⟨n, q⟩ := q
  induction q using QuotientGroup.induction_on with
  | H a =>
    have h : cosetSet (⟨n, a⟩ : Cosets U) = (fun g ↦ a⁻¹ * g) ⁻¹' (U n : Set G) := by
      ext g
      change (g : G ⧸ (U n).toSubgroup) = a ↔ _
      rw [eq_comm, QuotientGroup.eq]
      rfl
    rw [h]
    exact (U n).isOpen.preimage (continuous_const.mul continuous_id)

omit [IsTopologicalGroup G] in
theorem mem_cosetSet_smul_iff {U : ℕ → OpenSubgroup G} (h g : G) (q : Cosets U) :
    h * g ∈ cosetSet (h • q) ↔ g ∈ cosetSet q := by
  change ((h * g : G) : G ⧸ (U q.1).toSubgroup) = h • q.2 ↔ (g : G ⧸ (U q.1).toSubgroup) = q.2
  rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, smul_left_cancel_iff]

/-- The points whose translates by the inverses of the elements of a coset are in the given set on a
set of elements that is not meagre. -/
def cosetCategoryLabel {U : ℕ → OpenSubgroup G} (A : Set X) (q : Cosets U) : Set X :=
  {x | ¬ IsMeagre (cosetSet q ∩ {g | g⁻¹ • x ∈ A})}

theorem mem_cosetCategoryLabel_smul_iff {U : ℕ → OpenSubgroup G} (A : Set X) (h : G)
    (q : Cosets U) (x : X) :
    h • x ∈ cosetCategoryLabel A (h • q) ↔ x ∈ cosetCategoryLabel A q := by
  refine not_congr ?_
  rw [← isMeagre_preimage_homeomorph_iff (Homeomorph.mulLeft h)]
  refine iff_of_eq (congrArg IsMeagre ?_)
  ext g
  refine and_congr (mem_cosetSet_smul_iff h g q) ?_
  change (h * g)⁻¹ • h • x ∈ A ↔ g⁻¹ • x ∈ A
  rw [mul_inv_rev, mul_smul, inv_smul_smul]

section Borel

variable [PolishSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X]

theorem measurableSet_cosetCategoryLabel [StandardBorelSpace X]
    (hAction : Measurable fun p : G × X ↦ p.1 • p.2) {U : ℕ → OpenSubgroup G} {A : Set X}
    (hA : MeasurableSet A) (q : Cosets U) : MeasurableSet (cosetCategoryLabel A q) := by
  let _ := upgradeStandardBorel X
  have h : MeasurableSet {p : X × G | p.2⁻¹ • p.1 ∈ A} :=
    (hAction.comp (measurable_snd.inv.prodMk measurable_fst)) hA
  exact CategoryQuantifier.measurableSet_nonmeagreOn h _ (isOpen_cosetSet q)

/-- One half of the separation of points by the category labels. -/
theorem isMeagre_diff_of_labels (hAction : Measurable fun p : G × X ↦ p.1 • p.2)
    {U : ℕ → OpenSubgroup G} (hU : ∀ V ∈ 𝓝 (1 : G), ∃ n, (U n : Set G) ⊆ V) {A : Set X}
    (hA : MeasurableSet A) {x y : X}
    (h : ∀ q : Cosets U, x ∈ cosetCategoryLabel A q → y ∈ cosetCategoryLabel A q) :
    IsMeagre {g : G | g⁻¹ • x ∈ A ∧ g⁻¹ • y ∉ A} := by
  have hmeas (z : X) : MeasurableSet {g : G | g⁻¹ • z ∈ A} :=
    (hAction.comp (measurable_inv.prodMk measurable_const)) hA
  have hB : BaireMeasurableSet {g : G | g⁻¹ • x ∈ A ∧ g⁻¹ • y ∉ A} :=
    ((hmeas x).inter (hmeas y).compl).baireMeasurableSet
  by_contra hne
  obtain ⟨O, hO, hOne, hOE⟩ := VaughtTransforms.exists_open_of_baireMeasurable_nonmeagre hB hne
  obtain ⟨a, ha⟩ := hOne
  obtain ⟨n, hn⟩ := hU ((fun g ↦ a * g) ⁻¹' O)
    ((hO.preimage (continuous_const.mul continuous_id)).mem_nhds (by simpa using ha))
  let q : Cosets U := ⟨n, a⟩
  have hqO : cosetSet q ⊆ O := by
    intro g hg
    have h1 : a⁻¹ * g ∈ U n := QuotientGroup.eq.mp (Eq.symm hg)
    simpa using hn h1
  have hx : x ∈ cosetCategoryLabel A q := by
    intro hm
    refine not_isMeagre_of_isOpen (isOpen_cosetSet q) ⟨a, rfl⟩ ((hm.union hOE).mono ?_)
    intro g hg
    by_cases hgx : g⁻¹ • x ∈ A
    · exact Or.inl ⟨hg, hgx⟩
    · exact Or.inr ⟨hqO hg, fun h ↦ hgx h.1⟩
  refine h q hx (hOE.mono ?_)
  rintro g ⟨hg, hgy⟩
  exact ⟨hqO hg, fun h ↦ h.2 hgy⟩

/-- The category labels separate points. -/
theorem eq_of_cosetCategoryLabel (hAction : Measurable fun p : G × X ↦ p.1 • p.2)
    {U : ℕ → OpenSubgroup G} (hU : ∀ V ∈ 𝓝 (1 : G), ∃ n, (U n : Set G) ⊆ V) {A : ℕ → Set X}
    (hA : ∀ j, MeasurableSet (A j)) (hsep : ∀ x y, (∀ j, x ∈ A j ↔ y ∈ A j) → x = y) {x y : X}
    (h : ∀ j (q : Cosets U), x ∈ cosetCategoryLabel (A j) q ↔ y ∈ cosetCategoryLabel (A j) q) :
    x = y := by
  have h1 : IsMeagre (⋃ j, ({g : G | g⁻¹ • x ∈ A j ∧ g⁻¹ • y ∉ A j} ∪
      {g : G | g⁻¹ • y ∈ A j ∧ g⁻¹ • x ∉ A j})) :=
    isMeagre_iUnion fun j ↦
      (isMeagre_diff_of_labels hAction hU (hA j) fun q ↦ (h j q).mp).union
        (isMeagre_diff_of_labels hAction hU (hA j) fun q ↦ (h j q).mpr)
  obtain ⟨g, hg⟩ : ∃ g, g ∉ ⋃ j, ({g : G | g⁻¹ • x ∈ A j ∧ g⁻¹ • y ∉ A j} ∪
      {g : G | g⁻¹ • y ∈ A j ∧ g⁻¹ • x ∉ A j}) := by
    by_contra! hall
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty (h1.mono fun g _ ↦ hall g)
  refine smul_left_cancel g⁻¹ (hsep _ _ fun j ↦ ?_)
  have hj := fun h ↦ hg (mem_iUnion.mpr ⟨j, h⟩)
  constructor
  · intro hx
    by_contra hy
    exact hj (Or.inl ⟨hx, hy⟩)
  · intro hy
    by_contra hx
    exact hj (Or.inr ⟨hy, hx⟩)

end Borel

/-- Every Borel action of a non-Archimedean Polish group is classifiable by countable
structures on the given Borel space. This is the unnumbered assertion in the realization
paragraph of Theorem 7.7. -/
theorem countableStructuresClassifiability_of_nonarchimedean_borel_action
    {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {X : Type v} [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    (hAction : Measurable (fun p : G × X ↦ p.1 • p.2)) :
    CountableStructuresClassifiability (fun x y : X ↦ ∃ g : G, g • x = y) := by
  obtain ⟨U, hU⟩ := exists_openSubgroup_sequence (G := G)
  obtain ⟨A, hA, hsep⟩ : ∃ A : ℕ → Set X, (∀ j, MeasurableSet (A j)) ∧
      ∀ x y, (∀ j, x ∈ A j ↔ y ∈ A j) → x = y := by
    let _ := upgradeStandardBorel X
    obtain ⟨B, hOpen, hB⟩ := exists_open_basis_sequence X
    refine ⟨B, fun j ↦ (hOpen j).measurableSet, fun x y h ↦ ?_⟩
    by_contra hxy
    obtain ⟨j, hxj, hj⟩ := hB x {y}ᶜ (isOpen_compl_singleton.mem_nhds hxy)
    exact hj ((h j).mp hxj) rfl
  exact ⟨actionLanguage, fun _ ↦ inferInstanceAs (Countable Empty), actionRelationSymbol_countable,
    actionCode U fun j ↦ cosetCategoryLabel (A j),
    measurable_actionCode U _ fun j q ↦ measurableSet_cosetCategoryLabel hAction (hA j) q,
    orbit_iff_actionCode_isomorphic U hU _ (fun j ↦ mem_cosetCategoryLabel_smul_iff (A j))
      fun _ _ h ↦ eq_of_cosetCategoryLabel hAction hU hA hsep h⟩

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.NonarchAction
