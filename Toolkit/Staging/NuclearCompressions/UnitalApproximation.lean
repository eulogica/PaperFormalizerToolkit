module

public import Mathlib.Analysis.Matrix.Order
public import Toolkit.Staging.NuclearCompressions.CompletelyPositive
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.NormAttainingState

/-!
# Unital approximations

A unital C*-algebra with the completely positive approximation property has approximations of the
identity by unital completely positive maps through matrix algebras that are also approximately
multiplicative: the product of the matrices of a and b is sent close to a b. The contractions of the
definition are made unital by adding small multiples of states.
-/

@[expose] public section

namespace Toolkit.Staging.NuclearCompressions

open Toolkit.Tricks.Analysis.Normed Toolkit.Foundations.Operator.Nuclearity
open scoped CStarAlgebra ComplexOrder Matrix

universe u v

section AddState

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {B : Type v} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

omit [PartialOrder A] [StarOrderedRing A] in
open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- [The values of a quasi-state](hyp:hω) at the entries of a Gram matrix [form a Gram matrix of
complex numbers](goal). -/
lemma exists_gram_quasiState {ω : WeakDual ℂ A} (hω : ω ∈ quasiStateSpace A) {k : Type*} [Fintype k]
    [DecidableEq k] (S : k → k → A) :
    ∃ C : k → k → ℂ, ∀ i j, ω (∑ r, star (S r i) * S r j) = ∑ r, star (C r i) * C r j := by
  let m : Matrix k k ℂ := fun i j ↦ ω (∑ r, star (S r i) * S r j)
  have hm : m.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j
      change star (ω _) = ω _
      rw [← quasiState_apply_star ω hω, star_sum]
      simp only [star_mul, star_star]
    · have h1 : star x ⬝ᵥ (m *ᵥ x) =
          ∑ r, ω (star (∑ i, x i • S r i) * ∑ i, x i • S r i) := by
        have h2 (r : k) : ω (star (∑ i, x i • S r i) * ∑ i, x i • S r i) =
            ∑ i, ∑ j, star (x i) * (ω (star (S r i) * S r j) * x j) := by
          rw [star_sum, Finset.sum_mul_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [star_smul, smul_mul_smul_comm, map_smul, smul_eq_mul]
          ring
        simp_rw [h2]
        rw [Finset.sum_comm]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, m, map_sum, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
      rw [h1]
      refine Finset.sum_nonneg fun r _ ↦ ?_
      have h3 := hω.1 (∑ i, x i • S r i)
      exact Complex.nonneg_iff.mpr ⟨h3.1, h3.2.symm⟩
  obtain ⟨C, hC⟩ := exists_eq_star_mul_self hm.nonneg
  refine ⟨fun r i ↦ C r i, fun i j ↦ ?_⟩
  exact (congrFun (congrFun hC i) j).trans Matrix.mul_apply

/-- [The sum of a completely positive map φ and the map ω(·) h](goal) for a quasi-state ω and a
nonnegative element h. -/
noncomputable def addState (φ : A →CP B) {ω : WeakDual ℂ A} (hω : ω ∈ quasiStateSpace A) {h : B}
    (hh : 0 ≤ h) : A →CP B where
  toLinearMap := φ.toLinearMap + ω.toStrongDual.toLinearMap.smulRight h
  map_cstarMatrix_nonneg' k M hM := by
    obtain ⟨S, hS⟩ := exists_gram hM
    obtain ⟨C, hC⟩ := exists_gram_quasiState hω S
    obtain ⟨g, rfl⟩ := exists_eq_star_mul_self hh
    have h1 : M.map (φ.toLinearMap + ω.toStrongDual.toLinearMap.smulRight (star g * g)) =
        M.map φ + CStarMatrix.ofMatrix fun i j ↦ ∑ r, star (C r i • g) * (C r j • g) := by
      ext i j
      change φ (M i j) + ω (M i j) • (star g * g) = φ (M i j) + ∑ r, star (C r i • g) * (C r j • g)
      rw [hS, hC, Finset.sum_smul]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [star_smul, smul_mul_smul_comm]
    rw [h1]
    exact add_nonneg (φ.map_cstarMatrix_nonneg _ hM) (gram_nonneg fun r i ↦ C r i • g)

lemma addState_apply (φ : A →CP B) {ω : WeakDual ℂ A} (hω : ω ∈ quasiStateSpace A) {h : B}
    (hh : 0 ≤ h) (a : A) : addState φ hω hh a = φ a + ω a • h := rfl

end AddState

/-- [A nonzero unital C*-algebra](hyp:A) [has a state](goal). -/
lemma exists_state (A : Type u) [CStarAlgebra A] [Nontrivial A] :
    ∃ ω ∈ quasiStateSpace A, ω 1 = 1 := by
  obtain ⟨ω, hω, h⟩ := exists_quasiState_apply_star_mul_self_eq_sq_norm (1 : A)
  refine ⟨ω, hω, ?_⟩
  rw [star_one, one_mul, norm_one] at h
  rw [h]
  norm_num

variable {D : Type u} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

/-- **The unital approximation property**: [the identity is approximated on finite sets by the
compositions of unital completely positive maps into and from matrix algebras](goal). -/
def UnitalApproximationProperty (D : Type u) [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] : Prop :=
  ∀ (F : Finset D) (ε : ℝ), 0 < ε →
    ∃ (l : ℕ) (φ : D →CP CStarMatrix (Fin l) (Fin l) ℂ) (ψ : CStarMatrix (Fin l) (Fin l) ℂ →CP D),
      φ 1 = 1 ∧ ψ 1 = 1 ∧ ∀ a ∈ F, ‖ψ (φ a) - a‖ ≤ ε

/-- [If the identity of a nonzero algebra is approximated by completely positive maps with values at
most one at the unit](hyp:hD), then [it is approximated by unital ones](goal). -/
theorem unitalApproximationProperty_of_le_one [Nontrivial D]
    (hD : ∀ (F : Finset D) (ε : ℝ), 0 < ε → ∃ (l : ℕ) (φ : D →CP CStarMatrix (Fin l) (Fin l) ℂ)
      (ψ : CStarMatrix (Fin l) (Fin l) ℂ →CP D),
        φ 1 ≤ 1 ∧ ψ 1 ≤ 1 ∧ ∀ a ∈ F, ‖ψ (φ a) - a‖ ≤ ε) : UnitalApproximationProperty D := by
  classical
  intro F ε hε
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ a ∈ F, ‖a‖ ≤ R :=
    ⟨∑ a ∈ F, ‖a‖, Finset.sum_nonneg fun a _ ↦ norm_nonneg a,
      fun a ha ↦ Finset.single_le_sum (fun b _ ↦ norm_nonneg b) ha⟩
  let δ : ℝ := min (1 / 2) (ε / (1 + 2 * R))
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ * (1 + 2 * R) ≤ ε := by
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  obtain ⟨l, φ₀, ψ₀, hφ1, hψ1, happ⟩ := hD (insert 1 F) δ hδ
  have hone := happ 1 (Finset.mem_insert_self _ _)
  -- The size of the matrices is positive.
  have hl : Nontrivial (CStarMatrix (Fin l) (Fin l) ℂ) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    rw [Subsingleton.elim (φ₀ 1) 0, map_zero, zero_sub, norm_neg, norm_one] at hone
    linarith
  obtain ⟨ω, hω, hω1⟩ := exists_state D
  obtain ⟨τ, hτ, hτ1⟩ := exists_state (CStarMatrix (Fin l) (Fin l) ℂ)
  have hψφ : ψ₀ (φ₀ 1) ≤ ψ₀ 1 := OrderHomClass.mono ψ₀ hφ1
  have hsmall : ‖1 - ψ₀ (φ₀ 1)‖ ≤ δ := by rw [norm_sub_rev]; exact hone
  have h1 : ‖1 - ψ₀ 1‖ ≤ δ :=
    (CStarAlgebra.norm_le_norm_of_nonneg_of_le (sub_nonneg.mpr hψ1)
      (sub_le_sub_left hψφ 1)).trans hsmall
  have h2 : ‖ψ₀ 1 - ψ₀ (φ₀ 1)‖ ≤ δ :=
    (CStarAlgebra.norm_le_norm_of_nonneg_of_le (sub_nonneg.mpr hψφ)
      (sub_le_sub_right hψ1 _)).trans hsmall
  let φ := addState φ₀ hω (sub_nonneg.mpr hφ1)
  let ψ := addState ψ₀ hτ (sub_nonneg.mpr hψ1)
  have hφu : φ 1 = 1 := by rw [addState_apply, hω1, one_smul, add_sub_cancel]
  have hψu : ψ 1 = 1 := by rw [addState_apply, hτ1, one_smul, add_sub_cancel]
  refine ⟨l, φ, ψ, hφu, hψu, fun a ha ↦ ?_⟩
  have h3 : ψ (φ a) - a = (ψ₀ (φ₀ a) - a) + (ω a • (ψ₀ 1 - ψ₀ (φ₀ 1)) +
      τ (φ a) • (1 - ψ₀ 1)) := by
    rw [addState_apply ψ₀, addState_apply φ₀, map_add, map_smul, map_sub]
    abel
  have h4 : ‖ω a‖ ≤ R := (norm_quasiState_apply_le ω hω a).trans (hR a ha)
  have h5 : ‖τ (φ a)‖ ≤ R :=
    (norm_quasiState_apply_le τ hτ _).trans ((norm_map_le φ hφu a).trans (hR a ha))
  rw [h3]
  refine (norm_add_le _ _).trans ((add_le_add
    (happ a (Finset.mem_insert_of_mem ha)) (norm_add_le _ _)).trans ?_)
  rw [norm_smul, norm_smul]
  have h6 : ‖ω a‖ * ‖ψ₀ 1 - ψ₀ (φ₀ 1)‖ ≤ R * δ := mul_le_mul h4 h2 (norm_nonneg _) hR0
  have h7 : ‖τ (φ a)‖ * ‖1 - ψ₀ 1‖ ≤ R * δ := mul_le_mul h5 h1 (norm_nonneg _) hR0
  linarith

/-- [A nonzero unital algebra with the completely positive approximation property](hyp:hD) [has the
unital approximation property](goal). -/
theorem unitalApproximationProperty_of_contractive [Nontrivial D]
    (hD : CompletelyPositiveApproximationProperty D) : UnitalApproximationProperty D := by
  refine unitalApproximationProperty_of_le_one fun F ε hε ↦ ?_
  obtain ⟨l, φ, ψ, hφ, hψ, happ⟩ := hD F ε hε
  refine ⟨l, φ, ψ, ?_, ?_, fun a ha ↦ (happ a ha).le⟩
  · rcases subsingleton_or_nontrivial (CStarMatrix (Fin l) (Fin l) ℂ) with h | h
    · exact (Subsingleton.elim _ _).le
    · exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (map_nonneg φ zero_le_one)).mp
        ((hφ 1).trans_eq norm_one)
  · rcases subsingleton_or_nontrivial (CStarMatrix (Fin l) (Fin l) ℂ) with h | h
    · rw [Subsingleton.elim (1 : CStarMatrix (Fin l) (Fin l) ℂ) 0, map_zero]
      exact zero_le_one
    · exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (map_nonneg ψ zero_le_one)).mp
        ((hψ 1).trans_eq norm_one)

/-- [An algebra with the unital approximation property](hyp:hD) [has the completely positive
approximation property](goal). -/
theorem UnitalApproximationProperty.contractive (hD : UnitalApproximationProperty D) :
    CompletelyPositiveApproximationProperty D := fun F ε hε ↦ by
  obtain ⟨l, φ, ψ, hφ, hψ, happ⟩ := hD F (ε / 2) (half_pos hε)
  exact ⟨l, φ, ψ, norm_map_le φ hφ, norm_map_le ψ hψ,
    fun a ha ↦ (happ a ha).trans_lt (half_lt_self hε)⟩

/-- **Approximately multiplicative approximations**: [in the unital approximation property](hyp:hD)
[the maps can be chosen such that the products of the matrices are sent close to the
products](goal). -/
theorem exists_multiplicative_approximation (hD : UnitalApproximationProperty D) (F : Finset D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (l : ℕ) (φ : D →CP CStarMatrix (Fin l) (Fin l) ℂ) (ψ : CStarMatrix (Fin l) (Fin l) ℂ →CP D),
      φ 1 = 1 ∧ ψ 1 = 1 ∧ (∀ a ∈ F, ‖ψ (φ a) - a‖ ≤ ε) ∧
        ∀ a ∈ F, ∀ b ∈ F, ‖ψ (φ a * φ b) - a * b‖ ≤ ε := by
  classical
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ a ∈ F, ‖a‖ ≤ R :=
    ⟨∑ a ∈ F, ‖a‖, Finset.sum_nonneg fun a _ ↦ norm_nonneg a,
      fun a ha ↦ Finset.single_le_sum (fun b _ ↦ norm_nonneg b) ha⟩
  let δ : ℝ := ε / (4 + 10 * R)
  have hδ : 0 < δ := by positivity
  have hδ2 : δ * (4 + 10 * R) = ε := div_mul_cancel₀ _ (by positivity)
  have hδε : δ ≤ ε := by nlinarith
  let F' : Finset D := F ∪ F.image star ∪ (F.image (fun a ↦ star a * a) ∪
    F.image fun a ↦ a * star a)
  obtain ⟨l, φ, ψ, hφ, hψ, happ⟩ := hD F' δ hδ
  have hmem {a : D} (ha : a ∈ F) : a ∈ F' ∧ star a ∈ F' ∧ star a * a ∈ F' ∧ a * star a ∈ F' := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [F', Finset.mem_union, Finset.mem_image]
    · exact Or.inl (Or.inl ha)
    · exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
    · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
    · exact Or.inr (Or.inr ⟨a, ha, rfl⟩)
  -- The images of elements of the finite set are almost in the multiplicative domain.
  have hdef (b : D) (hb : b ∈ F') (hbb : star b * b ∈ F') (hbR : ‖b‖ ≤ R) :
      ‖defect ψ (φ b) (φ b)‖ ≤ δ * (1 + 2 * R) := by
    have h1 : defect ψ (φ b) (φ b) ≤ ψ (φ (star b * b)) - star (ψ (φ b)) * ψ (φ b) :=
      sub_le_sub_right (OrderHomClass.mono ψ (star_mul_self_le_map φ hφ b)) _
    refine (CStarAlgebra.norm_le_norm_of_nonneg_of_le (defect_self_nonneg ψ hψ _) h1).trans ?_
    have h2 : ψ (φ (star b * b)) - star (ψ (φ b)) * ψ (φ b) =
        (ψ (φ (star b * b)) - star b * b) - (star (ψ (φ b) - b) * b +
          star (ψ (φ b)) * (ψ (φ b) - b)) := by
      rw [star_sub]
      noncomm_ring
    have h3 : ‖ψ (φ b)‖ ≤ R := (norm_map_le ψ hψ _).trans ((norm_map_le φ hφ b).trans hbR)
    have h4 : ‖star (ψ (φ b) - b) * b‖ ≤ δ * R := (norm_mul_le _ _).trans
      (mul_le_mul (by rw [norm_star]; exact happ b hb) hbR (norm_nonneg _) hδ.le)
    have h5 : ‖star (ψ (φ b)) * (ψ (φ b) - b)‖ ≤ R * δ := (norm_mul_le _ _).trans
      (mul_le_mul (by rwa [norm_star]) (happ b hb) (norm_nonneg _) hR0)
    rw [h2]
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_add_le (star (ψ (φ b) - b) * b) (star (ψ (φ b)) * (ψ (φ b) - b)),
      happ _ hbb]
  refine ⟨l, φ, ψ, hφ, hψ, fun a ha ↦ (happ a (hmem ha).1).trans hδε, fun a ha b hb ↦ ?_⟩
  obtain ⟨ha1, ha2, -, ha4⟩ := hmem ha
  obtain ⟨hb1, -, hb3, -⟩ := hmem hb
  have h1 := norm_defect_le ψ hψ (φ (star a)) (φ b)
  have h2 := hdef (star a) ha2 (by rwa [star_star]) (by rw [norm_star]; exact hR a ha)
  have h3 := hdef b hb1 hb3 (hR b hb)
  have h4 : ψ (φ a * φ b) - a * b = defect ψ (φ (star a)) (φ b) +
      ((ψ (φ a) - a) * ψ (φ b) + a * (ψ (φ b) - b)) := by
    rw [defect, map_star_cp φ, star_star, map_star_cp ψ, star_star]
    noncomm_ring
  have h5 : ‖ψ (φ b)‖ ≤ R :=
    (norm_map_le ψ hψ _).trans ((norm_map_le φ hφ b).trans (hR b hb))
  have h6 : ‖(ψ (φ a) - a) * ψ (φ b)‖ ≤ δ * R := (norm_mul_le _ _).trans
    (mul_le_mul (happ a ha1) h5 (norm_nonneg _) hδ.le)
  have h7 : ‖a * (ψ (φ b) - b)‖ ≤ R * δ := (norm_mul_le _ _).trans
    (mul_le_mul (hR a ha) (happ b hb1) (norm_nonneg _) hR0)
  rw [h4]
  refine (norm_add_le _ _).trans ?_
  linarith [norm_add_le ((ψ (φ a) - a) * ψ (φ b)) (a * (ψ (φ b) - b))]

end Toolkit.Staging.NuclearCompressions
