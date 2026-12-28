module
public import Papers.PedersenFellMooreRanks.Helpers.Sections
public import Papers.PedersenFellMooreRanks.Helpers.UpperMultiplicityRank
public import Mathlib.Topology.Order

/-!
# Upper multiplicity characterization
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open Set
/-- The [upper multiplicity characterization](goal) asserts that, for any C*-algebra,
positive integer k, and irreducible representation, upper multiplicity is at most k
exactly when there is a positive element whose operator ranks lie between one and k
throughout an open neighborhood of the representation's class.

R. J. Archbold, D. W. B. Somerset and J. S. Spielberg (1997), Upper multiplicity and
bounded trace ideals in C*-algebras, Theorem 2.5; handle
cite:archbold-somerset-spielberg-1997-theorem-2-5, DOI 10.1006/jfan.1996.3041.
Upper multiplicity is the independently defined fixed-pure-state invariant. -/
-- @node: thm:mu-char
def upperMultiplicityCharacterization : Sort 0 :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (k : ℕ)
    (π : IrreducibleHilbertRepresentation.{u, u} A),
    Assumptions.mu_char_objects A k (Quotient.mk _ π) →
    (upperMultiplicity π ≤ (k : ℕ∞) ↔
      ∃ (a : A) (ha : IsPositive A a) (U : Set (AlgebraDual.{u, u} A)), IsOpen U ∧
        Quotient.mk _ π ∈ U ∧ ∀ σ ∈ U,
          1 ≤ positiveElementRank A a ha σ ∧ positiveElementRank A a ha σ ≤ (k : ℕ∞))

/-- [The upper multiplicity of an irreducible representation π is at most k exactly when some
positive element does not vanish in π and has rank at most k throughout an open neighbourhood of the
class of π](goal) (R. J. Archbold, D. W. B. Somerset and J. S. Spielberg (1997), Theorem 2.5(iii),
printed p. 442, DOI 10.1006/jfan.1996.3041). -/
theorem archboldSomersetSpielberg_theorem_2_5_upperMultiplicity_rank_characterization
    {A : Type u} [NonUnitalCStarAlgebra A] (k : ℕ)
    (π : IrreducibleHilbertRepresentation.{u, u} A) :
    upperMultiplicity π ≤ (k : ℕ∞) ↔
      ∃ (a : A) (ha : IsPositive A a) (V : Set (AlgebraDual.{u, u} A)),
        IsOpen V ∧ Quotient.mk _ π ∈ V ∧ π.1.ρ a ≠ 0 ∧
          ∀ σ ∈ V, positiveElementRank A a ha σ ≤ (k : ℕ∞) := by
  constructor
  · intro h
    obtain ⟨a, V, ha, hV, hπV, hπa, hrank⟩ := exists_rank_le_of_upperMultiplicity_le π h
    refine ⟨a, ha, V, hV, hπV, hπa, fun t ht ↦ ?_⟩
    induction t using Quotient.inductionOn with
    | h σ => exact (positiveElementRank_eq A a ha σ).trans_le (hrank σ ht)
  · rintro ⟨a, ha, V, hV, hπV, hπa, hrank⟩
    exact upperMultiplicity_le_of_rank_le π ha hπa hV hπV fun σ hσ ↦
      (positiveElementRank_eq A a ha σ).symm.trans_le (hrank _ hσ)

/-- For a Hilbert-space representation and an algebra element a,
[the dimension of the closed range of the operator representing a is at least one
exactly when that operator is nonzero](goal). -/
lemma one_le_closedRangeDimension_iff_nonzero {A : Type u} [NonUnitalCStarAlgebra A]
    (π : HilbertRepresentation.{u, u} A) (a : A) :
    1 ≤ π.closedRangeDimension a ↔ π.ρ a ≠ 0 := by
  constructor
  · intro h
    exact (HilbertRepresentation.closedRangeDimension_pos_iff_nonzero π a).1
      (lt_of_lt_of_le (by norm_num : (0 : ℕ∞) < 1) h)
  · intro h
    exact Order.one_le_iff_ne_zero.2
      (ne_of_gt ((HilbertRepresentation.closedRangeDimension_pos_iff_nonzero π a).2 h))

/-- For an algebra element a, [the set of dual points whose kernels do not contain a
is open](goal). -/
lemma kernelOpen_isOpen {A : Type u} [NonUnitalCStarAlgebra A] (a : A) :
    IsOpen (kernelOpen (A := A) a) := by
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  exact ⟨a, rfl⟩

/-- For a dual point σ and an algebra element a, [a is outside the kernel associated
with σ exactly when the chosen representative of σ sends a to a nonzero operator](goal). -/
lemma kernel_not_mem_out_iff {A : Type u} [NonUnitalCStarAlgebra A]
    (σ : AlgebraDual.{u, u} A) (a : A) :
    a ∉ algebraKernel σ ↔ (Quotient.out σ).1.ρ a ≠ 0 := by
  have hkσ : algebraKernel σ = (Quotient.out σ).1.kernel :=
    (congrArg algebraKernel (Quotient.out_eq σ)).symm
  rw [hkσ]
  rfl

/-- For an irreducible representation and an algebra element a, [the representation's
class belongs to the open set determined by a exactly when its operator at a is
nonzero](goal). -/
lemma class_kernelOpen_iff {A : Type u} [NonUnitalCStarAlgebra A]
    (π : IrreducibleHilbertRepresentation.{u, u} A) (a : A) :
    Quotient.mk _ π ∈ kernelOpen a ↔ π.1.ρ a ≠ 0 := by
  change a ∉ algebraKernel (Quotient.mk _ π) ↔ _
  rw [show algebraKernel (Quotient.mk _ π) = π.1.kernel by rfl]
  rfl

/-- [For any C*-algebra, positive integer k, and irreducible representation, upper
multiplicity is at most k exactly when a positive element has operator ranks between
one and k on an open neighborhood of the representation's class](goal). -/
theorem upperMultiplicityCharacterization_proved : upperMultiplicityCharacterization.{u} := by
  intro A _ k π _
  constructor
  · intro hμ
    rcases (archboldSomersetSpielberg_theorem_2_5_upperMultiplicity_rank_characterization
        (A := A) k π).1 hμ with ⟨a, ha, V, hV, hπ, hπa, hupper⟩
    refine ⟨a, ha, V ∩ kernelOpen a, IsOpen.inter hV (kernelOpen_isOpen a),
      ⟨hπ, ?_⟩, ?_⟩
    · exact (class_kernelOpen_iff π a).2 hπa
    · intro σ hσ
      rcases hσ with ⟨hσV, hσkernel⟩
      have hρ : (Quotient.out σ).1.ρ a ≠ 0 := (kernel_not_mem_out_iff σ a).1 hσkernel
      change 1 ≤ (Quotient.out σ).1.closedRangeDimension a ∧
        positiveElementRank A a ha σ ≤ (k : ℕ∞)
      exact ⟨(one_le_closedRangeDimension_iff_nonzero (Quotient.out σ).1 a).2 hρ,
        hupper σ hσV⟩
  · rintro ⟨a, ha, V, hV, hπ, hbounds⟩
    apply (archboldSomersetSpielberg_theorem_2_5_upperMultiplicity_rank_characterization
        (A := A) k π).2
    have hπlower : 1 ≤ positiveElementRank A a ha (Quotient.mk _ π) :=
      (hbounds (Quotient.mk _ π) hπ).1
    rw [positiveElementRank_eq A a ha π] at hπlower
    have hπa : π.1.ρ a ≠ 0 :=
      (one_le_closedRangeDimension_iff_nonzero π.1 a).1 hπlower
    exact ⟨a, ha, V, hV, hπ, hπa, fun σ hσ => (hbounds σ hσ).2⟩


end Papers.PedersenFellMooreRanks
