module
public import Papers.PedersenFellMooreRanks.Helpers.HereditaryDual
public import Papers.PedersenFellMooreRanks.Helpers.SectionSubalgebras
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

/-!
# Hereditary-algebra results used by the paper

The results are quoted in the paper from Blackadar and Murphy and are proved here.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open Set Filter Topology

/-!
The next construction is the sequential form of the canonical approximate unit for a separable
nonunital C*-algebra. It is proved locally from Mathlib's filter-valued approximate unit, following
the diagonal dense-sequence argument in `OAI.SequentialApproximateUnit.exists_sequence`
(`openai/math`, commit `4eaee87548250b2682affda7d05d947c05554bae`).
-/

/-- Every separable complex C*-algebra with its compatible order [admits a sequence of
nonnegative elements of norm at most one whose left and right products with each algebra element
both converge in norm to that element](goal). -/
theorem exists_sequential_approximateUnit {B : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [TopologicalSpace.SeparableSpace B] :
    ∃ u : ℕ → B, (∀ n, 0 ≤ u n) ∧ (∀ n, ‖u n‖ ≤ 1) ∧
      ∀ b : B,
        Tendsto (fun n ↦ u n * b) atTop (𝓝 b) ∧ Tendsto (fun n ↦ b * u n) atTop (𝓝 b) := by
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq B
  let e : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by
    dsimp [e]
    positivity
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let l := CStarAlgebra.approximateUnit B
  have hl := CStarAlgebra.increasingApproximateUnit B
  have hf (n : ℕ) : ∃ u : B, 0 ≤ u ∧ ‖u‖ ≤ 1 ∧ ∀ m ≤ n, ‖u * a m - a m‖ < e n := by
    have h (m : ℕ) : ∀ᶠ u in l, ‖u * a m - a m‖ < e n := by
      simpa only [dist_eq_norm] using
        (Metric.tendsto_nhds.mp (hl.tendsto_mul_right (a m))) (e n) (he n)
    have hh := (eventually_all_finset (Finset.range (n + 1))).mpr (fun m _ ↦ h m)
    obtain ⟨u, hup, hun, hu⟩ := (hl.eventually_nonneg.and (hl.eventually_norm.and hh)).exists
    exact ⟨u, hup, hun, fun m hm ↦ hu m (Finset.mem_range.mpr (by omega))⟩
  choose u hup hun hu using hf
  have hlu (b : B) : Tendsto (fun n ↦ u n * b) atTop (𝓝 b) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨m, hm⟩ := ha.exists_dist_lt b (show 0 < ε / 4 by positivity)
    have hE := (tendsto_order.mp he0).2 (ε / 2) (half_pos hε)
    filter_upwards [hE, eventually_ge_atTop m] with n hn hmn
    rw [dist_eq_norm]
    have hnorm : ‖b - a m‖ < ε / 4 := by simpa only [dist_eq_norm] using hm
    calc
      ‖u n * b - b‖ = ‖u n * (b - a m) + (u n * a m - a m) + (a m - b)‖ := by
        congr 1
        noncomm_ring
      _ ≤ ‖u n * (b - a m)‖ + ‖u n * a m - a m‖ + ‖a m - b‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖b - a m‖ + ‖u n * a m - a m‖ + ‖a m - b‖ := by
        gcongr
        exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (b - a m), hun n])
      _ < ε := by
        rw [norm_sub_rev (a m) b]
        linarith [hu n m hmn]
  refine ⟨u, hup, hun, fun b ↦ ⟨hlu b, ?_⟩⟩
  have h := (hlu (star b)).star
  simpa only [star_mul, star_star, (hup _).isSelfAdjoint.star_eq] using h


open Set

/-- B. Blackadar (2006), Operator Algebras, §II.3.4.2, Proposition, printed p. 75
(published-scan PDF p. 90);
handle cite:blackadar-2006-ii-3-4-2. Only hereditary generation is borrowed. -/
-- @node: lem:blackadar-hereditary-generated
theorem blackadarHereditaryGeneratedStatement :
  ∀ (A : Type u) [NonUnitalCStarAlgebra A], Assumptions.equivalent_subalgebra_algebra A →
    ∀ (t : AlgebraDual.{u, u} A) (s : PositiveLocalSection A t),
    s.element ∈ hereditarySubalgebra A s.element ∧
      IsHereditary A (hereditarySubalgebra A s.element) ∧
      ∀ S : NonUnitalStarSubalgebra ℂ A, IsClosed (S : Set A) → IsHereditary A S →
        s.element ∈ S → hereditarySubalgebra A s.element ≤ S :=
  fun _ _ _ _ s ↦ ⟨self_mem_hereditarySubalgebra s.isPositive_element,
    isHereditary_hereditarySubalgebra s.isPositive_element,
    fun _ hS hher hs ↦ hereditarySubalgebra_le s.isPositive_element hS hher hs⟩

/-- B. Blackadar (2006), Operator Algebras, §II.5.3.5, Proposition, printed p. 90
(published-scan PDF p. 105);
handle cite:blackadar-2006-ii-5-3-5. The correspondence is intersection with closure(aAa). -/
-- @node: lem:blackadar-hereditary-ideal-correspondence
theorem blackadarHereditaryIdealCorrespondenceStatement :
  ∀ (A : Type u) [NonUnitalCStarAlgebra A], Assumptions.equivalent_subalgebra_algebra A →
    ∀ (t : AlgebraDual.{u, u} A) (s : PositiveLocalSection A t),
    ∃ e : ClosedStarIdeal (hereditarySubalgebra A s.element) ≃
      {I : ClosedStarIdeal A // I.ideal ≤ (elementIdeal A s.element).ideal},
      (∀ J, (J.ideal : Set (hereditarySubalgebra A s.element)) =
        {b | b.1 ∈ (e J).1.ideal}) ∧
      (∀ J, (e J).1.ideal =
        (generatedClosedIdeal A (Subtype.val '' (J.ideal :
          Set (hereditarySubalgebra A s.element)))).ideal) ∧
      ∀ J K, J.ideal ≤ K.ideal ↔ (e J).1.ideal ≤ (e K).1.ideal :=
  fun _ _ _ _ s ↦ exists_hereditaryIdealEquiv s.isPositive_element

/-- Blackadar (2006), Operator Algebras, §II.6.5.3, published printed p. 112 (PDF p. 127):
every closed ideal is the intersection of the primitive ideals containing it. This is recorded
on the irreducible-representation dual. This is the general hull-kernel statement;
the support inclusion for the section element is proved separately. -/
-- @node: helper:blackadar-closed-ideal-hull-kernel
theorem blackadarClosedIdealHullKernelStatement :
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (I : ClosedStarIdeal A) (a : A),
    a ∈ I.ideal ↔
      ∀ t : AlgebraDual.{u, u} A,
        (I.ideal : Set A) ⊆ algebraKernel t → a ∈ algebraKernel t :=
  fun _ _ I a ↦ mem_closedStarIdeal_iff I a

/-- G. J. Murphy (1990), C*-Algebras and Operator Theory, Theorem 5.5.5;
handle cite:murphy-1990-theorem-5-5-5. Nonzero hereditary support and the generated ideal
are host prerequisites. This claim does not assert any weight identity. -/
-- @node: lem:murphy-hereditary-dual
theorem murphyHereditaryDualStatement :
  ∀ (A : Type u) [NonUnitalCStarAlgebra A], IsSeparableTypeIAlgebra A →
    ∀ (t : AlgebraDual.{u, u} A) (s : PositiveLocalSection A t),
    Nontrivial (localSectionSubalgebra A s) →
    IsHereditary A (localSectionSubalgebra A s) →
    (generatedClosedIdeal A (localSectionSubalgebra A s : Set A)).ideal =
      (idealOfDualSet A s.U).ideal →
    ∃ e : AlgebraDual.{u, u} (localSectionSubalgebra A s) ≃ₜ s.U,
      ∀ q, HereditaryRestrictionCorresponds A (localSectionSubalgebra A s)
        (Quotient.out (e q).1).1 (Quotient.out q).1 := by
  intro A _ _ t s _ _ _
  obtain ⟨hpre, e, he⟩ := exists_sectionDualHomeomorph s
  exact ⟨e, fun q ↦ restrictionCorresponds_of_sectionDual s hpre he (Quotient.out_eq _)
    (Quotient.out_eq q)⟩

/-- G. J. Murphy (1990), C*-Algebras and Operator Theory, Theorem 5.5.2;
handle cite:murphy-1990-theorem-5-5-2. The operator formula covers every b in B. -/
-- @node: lem:murphy-hereditary-representation
theorem murphyHereditaryRepresentationStatement :
  ∀ (A : Type u) [NonUnitalCStarAlgebra A], IsSeparableTypeIAlgebra A →
    ∀ (t : AlgebraDual.{u, u} A) (s : PositiveLocalSection A t),
    IsHereditary A (localSectionSubalgebra A s) →
    ∀ π : IrreducibleHilbertRepresentation.{u, u} A, Assumptions.pin_25 A s π →
      IsClosed (hereditaryAlgebraicSupport A (localSectionSubalgebra A s) π.1 : Set π.1.H) ∧
      ∃ σ : IrreducibleHilbertRepresentation.{u, u} (localSectionSubalgebra A s),
        HereditaryRestrictionCorresponds A (localSectionSubalgebra A s) π.1 σ.1 := by
  intro A _ _ t s _ π hπ
  refine ⟨isClosed_hereditaryAlgebraicSupport s π hπ, ?_⟩
  obtain ⟨hpre, e, he⟩ := exists_sectionDualHomeomorph s
  have h1 : Quotient.mk _ π = (e (e.symm ⟨Quotient.mk _ π, hπ⟩)).1 := by
    rw [e.apply_symm_apply]
  exact ⟨_, compressedRepresentation_corresponds π (localSectionSubalgebra_corner s)
    (exists_ne_zero_of_sectionDual s he h1)⟩


end Papers.PedersenFellMooreRanks

