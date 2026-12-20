module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelHierarchy
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Bases

/-!
# The closed-cover reconstruction in source Proposition 3.4

This is the substantive category step: a countable closed cover agreeing with the actual
coset relation on a comeagre square reconstructs the ordinary subgroup as an actual
countable union of closed sets. The cover is an explicit intermediate hypothesis here;
deriving it from a genuine potential-complexity witness is a separate remaining bridge.
The chosen basis consists of nonempty open sets, so its universal conditions are not vacuous.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology TopologicalSpace

universe u

namespace BorelHierarchy

theorem isSigma_two_iUnion_of_isClosed {X : Type u} [TopologicalSpace X]
    (F : ℕ → Set X) (hF : ∀ n, IsClosed (F n)) : IsSigma X 2 (⋃ n, F n) :=
  IsSigma.lowerUnion (fun _ ↦ 1) F
    (fun _ ↦ ⟨zero_lt_one, by norm_num⟩)
    (fun n ↦ IsSigma.openSet (hF n).isOpen_compl)

end BorelHierarchy

section ClosedUnion

variable {X : Type u} [TopologicalSpace X] [BaireSpace X]

theorem not_isMeagre_iUnion_closed_iff (F : ℕ → Set X) (hF : ∀ n, IsClosed (F n)) :
    ¬IsMeagre (⋃ n, F n) ↔ ∃ n, (interior (F n)).Nonempty := by
  constructor
  · intro h
    by_contra hn
    apply h
    apply isMeagre_iUnion
    intro n
    apply IsNowhereDense.isMeagre
    rw [IsNowhereDense, (hF n).closure_eq]
    ext x
    simp only [mem_empty_iff_false, iff_false]
    intro hx
    exact hn ⟨n, x, hx⟩
  · rintro ⟨n, x, hx⟩ hm
    apply (not_isMeagre_of_isOpen isOpen_interior ⟨x, hx⟩)
    exact hm.mono fun y hy ↦ mem_iUnion.mpr ⟨n, interior_subset hy⟩

end ClosedUnion

namespace CosetComplexity

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The actual source section A_n(h), with x*h in the second coordinate. -/
def closedSection (D : Set (G × G)) (h : G) : Set G := {x | (x, x * h) ∈ D}

theorem isClosed_closedSection (D : Set (G × G)) (hD : IsClosed D) (h : G) :
    IsClosed (closedSection D h) :=
  hD.preimage (continuous_id.prodMk (continuous_id.mul continuous_const))

/-- Actual comeagerness of the square's h-section, from translation by the group homeomorphism. -/
theorem residual_square_section (C : Set G) (hC : C ∈ residual G) (h : G) :
    C ∩ (fun x : G ↦ x * h) ⁻¹' C ∈ residual G :=
  inter_mem hC ((tendsto_residual_of_isOpenMap
    (continuous_id.mul continuous_const) (isOpenMap_mul_right h)) hC)

variable [BaireSpace G]

/-- The source's nonmeagre-section test, with a genuine residual set and actual closed pieces. -/
theorem mem_subgroup_iff_section_interior (H : Subgroup G) (C : Set G)
    (hC : C ∈ residual G) (D : ℕ → Set (G × G)) (hD : ∀ n, IsClosed (D n))
    (hCover : ∀ x ∈ C, ∀ y ∈ C, x⁻¹ * y ∈ H ↔ ∃ n, (x, y) ∈ D n) (h : G) :
    h ∈ H ↔ ∃ n, (interior (closedSection (D n) h)).Nonempty := by
  have hR := residual_square_section C hC h
  have hNonmeagre : h ∈ H ↔ ¬IsMeagre (⋃ n, closedSection (D n) h) := by
    constructor
    · intro hh hm
      apply (not_isMeagre_of_mem_residual hR)
      apply hm.mono
      rintro x ⟨hx, hxh⟩
      have hxy : x⁻¹ * (x * h) ∈ H := by simpa only [inv_mul_cancel_left] using hh
      obtain ⟨n, hn⟩ := (hCover x hx (x * h) hxh).mp hxy
      exact mem_iUnion.mpr ⟨n, hn⟩
    · intro hn
      by_contra hh
      apply hn
      have hRc : IsMeagre (C ∩ (fun x : G ↦ x * h) ⁻¹' C)ᶜ := by
        change (C ∩ (fun x : G ↦ x * h) ⁻¹' C)ᶜᶜ ∈ residual G
        simpa only [compl_compl] using hR
      apply hRc.mono
      rintro x hx ⟨hCx, hCxh⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      have hxy := (hCover x hCx (x * h) hCxh).mpr ⟨n, hn⟩
      exact hh (by simpa only [inv_mul_cancel_left] using hxy)
  exact hNonmeagre.trans
    (not_isMeagre_iUnion_closed_iff _ fun n ↦ isClosed_closedSection (D n) (hD n) h)

omit [BaireSpace G] in
/-- The source's universal-x condition is genuinely closed, as an arbitrary intersection. -/
theorem isClosed_universal_coset_witness (D : Set (G × G)) (hD : IsClosed D) (V : Set G) :
    IsClosed {h : G | ∀ x ∈ V, (x, x * h) ∈ D} := by
  have he : {h : G | ∀ x ∈ V, (x, x * h) ∈ D} =
      ⋂ x ∈ V, (fun h : G ↦ (x, x * h)) ⁻¹' D := by
    ext h
    simp
  rw [he]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
    hD.preimage (continuous_const.prodMk (continuous_const.mul continuous_id))

/-- The countable closed-union reconstruction in source Proposition 3.4. The explicit
closed-cover hypothesis is later to be derived from the potential-complexity witness. -/
-- @node: helper:coset-sigma-two-closed-cover-reconstruction
theorem isSigma_two_of_residual_closed_cover [SecondCountableTopology G]
    (H : Subgroup G) (C : Set G) (hC : C ∈ residual G)
    (D : ℕ → Set (G × G)) (hD : ∀ n, IsClosed (D n))
    (hCover : ∀ x ∈ C, ∀ y ∈ C, x⁻¹ * y ∈ H ↔ ∃ n, (x, y) ∈ D n) :
    BorelHierarchy.IsSigma G 2 (H : Set G) := by
  classical
  obtain ⟨b, hbCount, hbEmpty, hb⟩ := exists_countable_basis G
  have hbNe : b.Nonempty := by
    obtain ⟨V, hV, _, _⟩ := hb.exists_subset_of_mem_open (mem_univ (1 : G)) isOpen_univ
    exact ⟨V, hV⟩
  obtain ⟨V, rfl⟩ := hbCount.exists_eq_range hbNe
  have hVopen (i : ℕ) : IsOpen (V i) := hb.isOpen (mem_range_self i)
  have hVne (i : ℕ) : (V i).Nonempty := by
    by_contra hne
    have he := not_nonempty_iff_eq_empty.mp hne
    apply hbEmpty
    rw [← he]
    exact mem_range_self i
  let F : ℕ → Set G := fun k ↦ {h | ∀ x ∈ V (Nat.unpair k).2,
    (x, x * h) ∈ D (Nat.unpair k).1}
  have hF (k : ℕ) : IsClosed (F k) :=
    isClosed_universal_coset_witness _ (hD (Nat.unpair k).1) _
  have hH : (H : Set G) = ⋃ k, F k := by
    ext h
    constructor
    · intro hh
      obtain ⟨n, x, hx⟩ := (mem_subgroup_iff_section_interior H C hC D hD hCover h).mp hh
      obtain ⟨U, ⟨i, rfl⟩, _, hU⟩ := hb.exists_subset_of_mem_open hx isOpen_interior
      refine mem_iUnion.mpr ⟨Nat.pair n i, ?_⟩
      change ∀ y ∈ V (Nat.unpair (Nat.pair n i)).2,
        (y, y * h) ∈ D (Nat.unpair (Nat.pair n i)).1
      simp only [Nat.unpair_pair]
      intro y hy
      have hs : interior (closedSection (D n) h) ⊆ closedSection (D n) h := interior_subset
      exact hs (hU hy)
    · intro hh
      obtain ⟨k, hk⟩ := mem_iUnion.mp hh
      apply (mem_subgroup_iff_section_interior H C hC D hD hCover h).mpr
      obtain ⟨x, hx⟩ := hVne (Nat.unpair k).2
      refine ⟨(Nat.unpair k).1, x, ?_⟩
      apply mem_interior_iff_mem_nhds.mpr
      apply mem_of_superset ((hVopen _).mem_nhds hx)
      intro y hy
      exact hk y hy
  rw [hH]
  exact BorelHierarchy.isSigma_two_iUnion_of_isClosed F hF

#check residual_square_section
#check mem_subgroup_iff_section_interior
#check isSigma_two_of_residual_closed_cover
#print axioms residual_square_section
#print axioms mem_subgroup_iff_section_interior
#print axioms isSigma_two_of_residual_closed_cover

end CosetComplexity

end Papers.ComplexityPolishSubgroups20261115
