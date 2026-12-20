module

public import Papers.LiminaryCharacterization20261113.Helpers.Filtrations

/-! # Irreducible representations of nonunital dependent c₀ sums

Finite coordinate truncations detect a non-annihilated summand. Restriction to its
closed ideal preserves the Hilbert carrier, even when the summands have no units.
-/

@[expose] public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Filter Helpers
open scoped Topology ENNReal CStarAlgebra

variable {ι : Type u} (D : ι → Type u) [∀ i, NonUnitalCStarAlgebra (D i)]

/-- For [a family of possibly nonunital C*-algebras](hyp:D),
[a chosen coordinate](hyp:i), and [an element of the algebra at that coordinate](hyp:a),
the [single-coordinate element of the c₀ sum](goal) has that element at the chosen
coordinate and zero at every other coordinate. -/
-- @node: c0NonunitalSingle
noncomputable def c0NonunitalSingle (i : ι) (a : D i) : c0Sum D := by
  classical
  refine ⟨lp.single ∞ i a, ?_⟩
  change Tendsto (fun j ↦ ‖(lp.single ∞ i a : lp D ∞) j‖) cofinite (𝓝 0)
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_cofinite_ne i] with j hj
  rw [lp.single_apply_ne (E := D) ∞ i a hj]
  simp only [norm_zero]

/-- Given [a strictly positive error tolerance](hyp:hε), [every element of the
c₀ sum differs in norm by less than that tolerance from the sum of its entries
over some finite set of coordinates](goal). -/
-- @node: c0Nonunital_finite_approximation
lemma c0Nonunital_finite_approximation (x : c0Sum D) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, ‖x - ∑ i ∈ s, c0NonunitalSingle D i (x.1 i)‖ < ε := by
  classical
  have hsmall : ∀ᶠ i in cofinite, ‖x.1 i‖ < ε / 2 :=
    (tendsto_order.mp x.2).2 _ (half_pos hε)
  have hfin : {i | ¬ ‖x.1 i‖ < ε / 2}.Finite := eventually_cofinite.mp hsmall
  let s := hfin.toFinset
  refine ⟨s, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  change ‖x.1 - (∑ i ∈ s, c0NonunitalSingle D i (x.1 i)).1‖ ≤ ε / 2
  have hcoe : (∑ i ∈ s, c0NonunitalSingle D i (x.1 i)).1 =
      ∑ i ∈ s, lp.single ∞ i (x.1 i) :=
    map_sum (c0Sum D).subtype _ _
  rw [hcoe]
  apply lp.norm_le_of_forall_le (half_pos hε).le
  intro j
  change ‖x.1 j - (∑ i ∈ s, lp.single ∞ i (x.1 i)) j‖ ≤ ε / 2
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.single_apply, Finset.sum_pi_single]
  by_cases hj : j ∈ s
  · simp [hj, (half_pos hε).le]
  · have hn : ‖x.1 j‖ < ε / 2 := by
      by_contra hnot
      exact hj (by simpa [s] using hnot)
    simpa [hj] using hn.le

/-- [Every irreducible representation of the c₀ sum acts nontrivially on an
element supported at a single coordinate](goal). -/
-- @node: c0Nonunital_exists_nonzero_coordinate
lemma c0Nonunital_exists_nonzero_coordinate (π : HilbertRepresentation.{u, u} (c0Sum D)) :
    ∃ i, ∃ a : D i, π.ρ (c0NonunitalSingle D i a) ≠ 0 := by
  classical
  by_contra hnone
  have hkill : ∀ i (a : D i), π.ρ (c0NonunitalSingle D i a) = 0 := by
    simpa only [not_exists, not_not] using hnone
  have hclosed : IsClosed {x | π.ρ x = 0} :=
    isClosed_singleton.preimage (show Continuous π.ρ from map_continuous π.ρ)
  obtain ⟨x, hx⟩ := π.exists_nonzero_action
  apply hx
  apply hclosed.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨s, hs⟩ := c0Nonunital_finite_approximation D x hε
  refine ⟨∑ i ∈ s, c0NonunitalSingle D i (x.1 i), ?_, ?_⟩
  · simp only [Set.mem_setOf_eq, map_sum, hkill, Finset.sum_const_zero]
  · simpa only [dist_eq_norm] using hs

/-- For [a family of possibly nonunital C*-algebras](hyp:D) and
[a chosen coordinate](hyp:i), the [coordinate ideal](goal) is the two-sided ideal
of elements of the c₀ sum that vanish at every other coordinate. -/
-- @node: c0NonunitalCoordinateIdeal
noncomputable def c0NonunitalCoordinateIdeal (i : ι) : TwoSidedIdeal (c0Sum D) :=
  TwoSidedIdeal.mk' {x | ∀ j, j ≠ i → x.1 j = 0}
    (by intro j hj; rfl)
    (by intro x y hx hy j hj; change x.1 j + y.1 j = 0; rw [hx j hj, hy j hj, add_zero])
    (by intro x hx j hj; change -(x.1 j) = 0; rw [hx j hj, neg_zero])
    (by intro x y hy j hj; change x.1 j * y.1 j = 0; rw [hy j hj, mul_zero])
    (by intro x y hx j hj; change x.1 j * y.1 j = 0; rw [hx j hj, zero_mul])

-- @node: mem_c0NonunitalCoordinateIdeal
/-- [An element of the c₀ sum belongs to a coordinate ideal exactly when its
entry at every other coordinate is zero](goal). -/
lemma mem_c0NonunitalCoordinateIdeal (i : ι) (x : c0Sum D) :
    x ∈ c0NonunitalCoordinateIdeal D i ↔ ∀ j, j ≠ i → x.1 j = 0 := by
  simp only [c0NonunitalCoordinateIdeal, TwoSidedIdeal.mem_mk', Set.mem_setOf_eq]

/-- [The ideal of elements supported at a chosen coordinate is closed in the
norm topology of the c₀ sum](goal). -/
-- @node: c0NonunitalCoordinateIdeal_isClosed
lemma c0NonunitalCoordinateIdeal_isClosed (i : ι) :
    IsClosed (c0NonunitalCoordinateIdeal D i : Set (c0Sum D)) := by
  have heq : (c0NonunitalCoordinateIdeal D i : Set (c0Sum D)) =
      ⋂ j : {j // j ≠ i}, {x | x.1 j.1 = 0} := by
    simp only [c0NonunitalCoordinateIdeal, TwoSidedIdeal.coe_mk']
    ext x
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    exact ⟨fun h j ↦ h j.1 j.2, fun h j hj ↦ h ⟨j, hj⟩⟩
  rw [heq]
  apply isClosed_iInter
  intro j
  exact isClosed_singleton.preimage
    ((lp.evalCLM ℂ D ∞ j.1).continuous.comp continuous_subtype_val)

/-- For [a family of possibly nonunital C*-algebras](hyp:D) and
[a chosen coordinate](hyp:i), the [homomorphism from that summand to its coordinate
ideal](goal) places each element at the chosen coordinate and zero elsewhere;
it preserves complex linear combinations, multiplication, and adjoints. -/
-- @node: c0NonunitalCoordinateHom
noncomputable def c0NonunitalCoordinateHom (i : ι) :
    D i →⋆ₙₐ[ℂ] idealSubalgebra (c0NonunitalCoordinateIdeal D i)
      (c0NonunitalCoordinateIdeal_isClosed D i) := by
  classical
  exact {
  toFun a := ⟨c0NonunitalSingle D i a, by
    rw [mem_idealSubalgebra, mem_c0NonunitalCoordinateIdeal]
    intro j hj
    exact lp.single_apply_ne ∞ i a hj⟩
  map_zero' := by apply Subtype.ext; apply Subtype.ext; exact lp.single_zero ∞ i
  map_add' a b := by apply Subtype.ext; apply Subtype.ext; exact lp.single_add ∞ i a b
  map_smul' z a := by apply Subtype.ext; apply Subtype.ext; exact lp.single_smul ∞ i z a
  map_mul' a b := by
    apply Subtype.ext
    apply Subtype.ext
    apply lp.ext
    funext j
    classical
    by_cases hj : j = i
    · subst j; simp [c0NonunitalSingle, lp.infty_coeFn_mul]
    · simp [c0NonunitalSingle, lp.infty_coeFn_mul, Pi.single_eq_of_ne hj]
  map_star' a := by
    apply Subtype.ext
    apply Subtype.ext
    apply lp.ext
    funext j
    classical
    by_cases hj : j = i
    · subst j; simp [c0NonunitalSingle]
    · simp [c0NonunitalSingle, Pi.single_eq_of_ne hj] }

-- @node: c0NonunitalCoordinateHom_surjective
/-- [Every element of a coordinate ideal is the image of an element of the
corresponding summand under the single-coordinate homomorphism](goal). -/
lemma c0NonunitalCoordinateHom_surjective (i : ι) :
    Function.Surjective (c0NonunitalCoordinateHom D i) := by
  intro x
  refine ⟨x.1.1 i, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply lp.ext
  funext j
  classical
  by_cases hj : j = i
  · subst j; exact lp.single_apply_self ∞ i _
  · have hx := (mem_c0NonunitalCoordinateIdeal D i x.1).mp x.2 j hj
    change (lp.single ∞ i (x.1.1 i)) j = x.1.1 j
    rw [lp.single_apply_ne ∞ i _ hj, hx]

/-- If [an irreducible representation of the c₀ sum acts nontrivially on the
single-coordinate element formed from an element of a chosen summand](hyp:ha),
then [that summand has an irreducible representation whose Hilbert space has
the same dimension as the original representation's Hilbert space](goal). -/
-- @node: c0Nonunital_coordinate_representation
lemma c0Nonunital_coordinate_representation (π : HilbertRepresentation.{u, u} (c0Sum D))
    (i : ι) (a : D i) (ha : π.ρ (c0NonunitalSingle D i a) ≠ 0) :
    ∃ σ : HilbertRepresentation.{u, u} (D i), hilbertDimension σ.H = hilbertDimension π.H := by
  classical
  have hnonzero : ∃ x ∈ c0NonunitalCoordinateIdeal D i, π.ρ x ≠ 0 := by
    refine ⟨c0NonunitalSingle D i a, ?_, ha⟩
    rw [mem_c0NonunitalCoordinateIdeal]
    intro j hj
    exact lp.single_apply_ne ∞ i a hj
  let τ := idealRestrictionRepresentation (c0NonunitalCoordinateIdeal D i)
    (c0NonunitalCoordinateIdeal_isClosed D i) π hnonzero
  exact ⟨pullbackRepresentation (c0NonunitalCoordinateHom D i)
    (c0NonunitalCoordinateHom_surjective D i) τ, rfl⟩

/-- If [every irreducible representation of every summand has finite Hilbert
space dimension](hyp:hfinite), then [every irreducible representation of the
c₀ sum has finite Hilbert space dimension](goal). -/
-- @node: c0Nonunital_finiteWeight
lemma c0Nonunital_finiteWeight (hfinite : ∀ i, FiniteWeight (dimensionWeight (D i))) :
    FiniteWeight (dimensionWeight (c0Sum D)) := by
  intro t
  induction t using Quotient.inductionOn with
  | h π =>
    obtain ⟨i, a, ha⟩ := c0Nonunital_exists_nonzero_coordinate D π
    obtain ⟨σ, hσ⟩ := c0Nonunital_coordinate_representation D π i a ha
    change hilbertDimension π.H ≠ ⊤
    rw [← hσ]
    exact hfinite i (Quotient.mk _ σ)

end Papers.LiminaryCharacterization20261113
