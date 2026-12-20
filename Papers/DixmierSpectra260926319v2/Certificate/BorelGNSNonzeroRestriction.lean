module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSClasswise

/-!
# Representation codes with nonzero restriction to the original algebra

The unitization codes of interest are exactly the codes whose first-vector
state lies outside the augmentation point. The common nullspace of the
original ideal is closed and invariant for the unitization action.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set InnerProductSpace
open Toolkit.Tricks.Analysis.Normed
open CollapseS2IrreducibleRepresentationGDelta

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A]

local notation "U" => Unitization ℂ A
local notation "Code" => GNSIrreducibleCodeSum U

/-- Unital irreducible codes whose restriction to the embedded ideal is nonzero. -/
def unitizationNonzeroRestrictionCodes (A : Type u) [NonUnitalCStarAlgebra A] :
    Set (GNSIrreducibleCodeSum (Unitization ℂ A)) :=
  {π | ∃ a : A, π.2.val (a : Unitization ℂ A) ≠ 0}

/-- The nonzero-restriction condition can be read from the first-vector state. -/
theorem mem_unitizationNonzeroRestrictionCodes_iff (π : Code) :
    π ∈ unitizationNonzeroRestrictionCodes A ↔
      gnsCodeFirstVectorPureState π ∈ unitizationNonAugmentation (A := A) := by
  classical
  constructor
  · intro hπ
    by_contra hOutside
    let H := GNSModel (GNSPositiveDimensionIndex π.1)
    let w : H := gnsPositiveDimensionFirstVector π.1
    have hw : ‖w‖ = 1 := norm_gnsPositiveDimensionFirstVector π.1
    have hZero (a : A) : (gnsCodeFirstVectorState π).val (a : U) = 0 := by
      by_contra ha
      exact hOutside ⟨a, ha⟩
    have hAnnihilate (a : A) : π.2.val (a : U) w = 0 := by
      have h := congrArg Complex.re (hZero (star a * a))
      rw [gnsCodeFirstVectorState_apply, gnsCodeFirstVectorValue] at h
      change (inner ℂ w (π.2.val (↑(star a * a) : U) w)).re = 0 at h
      rw [Unitization.inr_mul, Unitization.inr_star, map_mul, map_star, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right] at h
      let v : H := π.2.val (a : U) w
      have hRe : RCLike.re (inner ℂ v v) = 0 :=
        (congrFun RCLike.re_eq_complex_re (inner ℂ v v)).trans h
      have hSq : ‖v‖ ^ 2 = 0 := (inner_self_eq_norm_sq (𝕜 := ℂ) v).symm.trans hRe
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hSq)
    let K : Submodule ℂ H := ⨅ a : A, (π.2.val (a : U)).ker
    have hMem (x : H) : x ∈ K ↔ ∀ a : A, π.2.val (a : U) x = 0 := by
      simp only [K, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hClosed : IsClosed (K : Set H) := by
      simp only [K, Submodule.coe_iInf]
      exact isClosed_iInter fun a => (π.2.val (a : U)).isClosed_ker
    have hInvariant (b : U) (x : H) (hx : x ∈ K) : π.2.val b x ∈ K := by
      apply (hMem _).mpr
      intro a
      let z : U := (a : U) * b
      have hz : z.fst = 0 := by
        simp only [z, Unitization.fst_mul, Unitization.fst_inr, zero_mul]
      have hInr : (z.snd : U) = z :=
        Unitization.ext ((Unitization.fst_inr ℂ z.snd).trans hz.symm) rfl
      have h := (hMem _).mp hx z.snd
      rw [hInr] at h
      simpa only [z, map_mul, mul_apply_eq_comp] using h
    have hwMem : w ∈ K := (hMem w).mpr hAnnihilate
    rcases π.2.property K hClosed hInvariant with hBot | hTop
    · have hwZero : w = 0 := (Submodule.mem_bot ℂ).mp (hBot ▸ hwMem)
      simp [hwZero] at hw
    · obtain ⟨a, ha⟩ := hπ
      apply ha
      apply ContinuousLinearMap.ext
      intro x
      have hx : x ∈ K := hTop.symm ▸ Submodule.mem_top
      exact (hMem x).mp hx a
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    intro h
    apply ha
    change (gnsCodeFirstVectorState π).val (a : U) = 0
    rw [gnsCodeFirstVectorState_apply]
    simp [gnsCodeFirstVectorValue, h]

/-- A code is excluded precisely when its first-vector functional is the
augmentation character. -/
theorem not_mem_unitizationNonzeroRestrictionCodes_iff (π : Code) :
    π ∉ unitizationNonzeroRestrictionCodes A ↔
      (gnsCodeFirstVectorPureState π).val = unitizationAugmentation A := by
  classical
  have hOne : (gnsCodeFirstVectorPureState π).val 1 = 1 :=
    (gnsCodeFirstVectorState π).property.2
  rw [mem_unitizationNonzeroRestrictionCodes_iff,
    mem_unitizationNonAugmentation_iff hOne, not_ne_iff]

/-- All excluded codes represent the same augmentation class. -/
theorem gnsCodeUnitaryEquivalent_of_restriction_zero
    (a : ℕ → U) (ha : DenseRange a) (hUnit : a 0 = 1) {π ρ : Code}
    (hπ : π ∉ unitizationNonzeroRestrictionCodes A)
    (hρ : ρ ∉ unitizationNonzeroRestrictionCodes A) :
    GNSCodeUnitaryEquivalent π ρ := by
  apply (gnsCodeUnitaryEquivalent_iff_firstVector a ha hUnit π ρ).mpr
  have hState : gnsCodeFirstVectorPureState π = gnsCodeFirstVectorPureState ρ :=
    Subtype.ext ((not_mem_unitizationNonzeroRestrictionCodes_iff π).mp hπ |>.trans
      ((not_mem_unitizationNonzeroRestrictionCodes_iff ρ).mp hρ).symm)
  rw [hState]
  exact pureStateGNSEquivalent_equivalence.refl _

/-- A unitary intertwines two unitization codes exactly when it
intertwines their actions of every element of the original algebra. -/
theorem gnsCodeUnitaryEquivalent_iff_restriction (π ρ : Code) :
    GNSCodeUnitaryEquivalent π ρ ↔
      ∃ T : GNSModel (GNSPositiveDimensionIndex π.1) ≃ₗᵢ[ℂ]
          GNSModel (GNSPositiveDimensionIndex ρ.1),
        ∀ (a : A) (x : GNSModel (GNSPositiveDimensionIndex π.1)),
          T (π.2.val (a : U) x) = ρ.2.val (a : U) (T x) := by
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨T, fun a x => hT (a : U) x⟩
  · rintro ⟨T, hT⟩
    refine ⟨T, fun b x => ?_⟩
    rw [← unitization_smul_one_add_inr b]
    simp only [map_add, map_smul, map_one, add_apply, smul_apply, one_apply_eq_self, hT]

/-- Nonzero restriction is invariant under unitary intertwiners. -/
theorem unitizationNonzeroRestrictionCodes_saturated {π ρ : Code}
    (h : GNSCodeUnitaryEquivalent π ρ) (hπ : π ∈ unitizationNonzeroRestrictionCodes A) :
    ρ ∈ unitizationNonzeroRestrictionCodes A := by
  obtain ⟨a, ha⟩ := hπ
  obtain ⟨T, hT⟩ := h
  refine ⟨a, ?_⟩
  intro hρ
  apply ha
  apply ContinuousLinearMap.ext
  intro x
  apply T.injective
  simpa only [hρ, zero_apply, map_zero] using hT (a : U) x

/-- The nonzero-restriction carrier is Borel. -/
theorem measurableSet_unitizationNonzeroRestrictionCodes
    [MeasurableSpace (WeakDual ℂ U)] [BorelSpace (WeakDual ℂ U)] :
    MeasurableSet (unitizationNonzeroRestrictionCodes A) := by
  have hEq : unitizationNonzeroRestrictionCodes A =
      gnsCodeFirstVectorPureState ⁻¹' unitizationNonAugmentation (A := A) := by
    ext π
    exact mem_unitizationNonzeroRestrictionCodes_iff π
  rw [hEq]
  exact measurable_gnsCodeFirstVectorPureState isOpen_unitizationNonAugmentation.measurableSet

end Papers.DixmierSpectra260926319v2.Certificate
