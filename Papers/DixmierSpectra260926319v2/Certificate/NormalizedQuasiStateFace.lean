module

public import Mathlib.Tactic.Ring
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.CyclicStateRepresentation
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStateTopology

/-!
# The normalized face of the quasi-state space

For a unital C*-algebra the quasi-states taking value one at the unit form a face. Its
extreme points coincide with the nonzero extreme points of the whole quasi-state space.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Topology
open Toolkit.Tricks.Analysis.Normed

universe u

/-- The quasi-states that take value one at the unit. -/
def normalizedQuasiStateSpace (A : Type u) [CStarAlgebra A] : Set (WeakDual ℂ A) :=
  {f | f ∈ quasiStateSpace A ∧ f 1 = 1}

/-- For a unital C*-algebra, the value of a quasi-state at the unit is its operator norm. -/
theorem quasiState_apply_one_eq_norm {A : Type u} [CStarAlgebra A]
    {f : WeakDual ℂ A} (hf : f ∈ quasiStateSpace A) :
    f 1 = (‖f.toStrongDual‖ : ℂ) := by
  obtain ⟨π, v, hvnorm, hv, hDense⟩ :=
    exists_cyclicRepresentation_of_quasiState f hf
  have hSpan : Set.EqOn (fun w : π.H ↦ π.hom 1 w) (id : π.H → π.H)
      (Submodule.span ℂ (Set.range (fun a : A ↦ π.hom a v)) : Set π.H) := by
    intro w hw
    change π.hom 1 w = w
    refine Submodule.span_induction (p := fun x _ ↦ π.hom 1 x = x) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨a, rfl⟩
      calc
        π.hom 1 (π.hom a v) = π.hom (1 * a) v := by rw [map_mul] <;> rfl
        _ = π.hom a v := by rw [one_mul]
    · exact map_zero _
    · intro x y _ _ hx hy
      rw [map_add, hx, hy]
    · intro c x _ hx
      rw [map_smul, hx]
  have hone : π.hom 1 v = v :=
    congrFun (Continuous.ext_on hDense (π.hom 1).continuous continuous_id hSpan) v
  calc
    f 1 = inner ℂ v (π.hom 1 v) := (hv 1).symm
    _ = inner ℂ v v := by rw [hone]
    _ = (‖v‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K v
    _ = (‖f.toStrongDual‖ : ℂ) := by rw [← Complex.ofReal_pow, hvnorm]

/-- A nonzero extreme point of the quasi-state space has operator norm one. -/
theorem isPureState_norm_eq_one {A : Type u} [NonUnitalCStarAlgebra A]
    {f : WeakDual ℂ A} (hf : IsPureState f) : ‖f.toStrongDual‖ = 1 := by
  have hQ : f ∈ quasiStateSpace A := hf.2.1
  let r : ℝ := ‖f.toStrongDual‖
  change r = 1
  refine le_antisymm hQ.2 ?_
  by_contra h
  have hr₁ : r < 1 := lt_of_not_ge h
  have hr₀ : 0 < r := by
    apply norm_pos_iff.mpr
    intro hz
    apply hf.1
    exact WeakDual.toStrongDual.injective (by simpa only [map_zero] using hz)
  let g : WeakDual ℂ A := r⁻¹ • f
  have hg : g ∈ quasiStateSpace A := by
    constructor
    · intro a
      change 0 ≤ (r⁻¹ • f (star a * a)).re ∧ (r⁻¹ • f (star a * a)).im = 0
      constructor
      · simpa only [Complex.smul_re, smul_eq_mul] using
          mul_nonneg (inv_nonneg.mpr hr₀.le) (hQ.1 a).1
      · simp only [Complex.smul_im, (hQ.1 a).2, smul_zero]
    · change ‖r⁻¹ • f.toStrongDual‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le)]
      exact (inv_mul_cancel₀ hr₀.ne').le
  have hZero : (0 : WeakDual ℂ A) ∈ quasiStateSpace A := by
    constructor
    · intro a
      change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) = 0
      exact ⟨le_rfl, rfl⟩
    · change ‖(0 : StrongDual ℂ A)‖ ≤ 1
      simp
  have hSegment : f ∈ openSegment ℝ (0 : WeakDual ℂ A) g := by
    rw [openSegment_eq_image ℝ]
    refine ⟨r, ⟨hr₀, hr₁⟩, ?_⟩
    simp only [smul_zero, zero_add, g, smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul]
  exact hf.1 (((mem_extremePoints.mp hf.2).2 _ hZero _ hg hSegment).1.symm)

/-- The normalized quasi-states form a convex set. -/
theorem convex_normalizedQuasiStateSpace (A : Type u) [CStarAlgebra A] :
    Convex ℝ (normalizedQuasiStateSpace A) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_quasiStateSpace hx.1 hy.1 ha hb hab, ?_⟩
  change a • x 1 + b • y 1 = 1
  calc
    a • x 1 + b • y 1 = (a : ℂ) + (b : ℂ) := by
      simp only [hx.2, hy.2, Complex.real_smul, mul_one]
    _ = ((a + b : ℝ) : ℂ) := (Complex.ofReal_add a b).symm
    _ = 1 := by rw [hab, Complex.ofReal_one]

/-- The normalized quasi-states form an extreme subset of the quasi-state space. -/
theorem isExtreme_normalizedQuasiStateSpace (A : Type u) [CStarAlgebra A] :
    IsExtreme ℝ (quasiStateSpace A) (normalizedQuasiStateSpace A) := by
  refine ⟨fun _ h ↦ h.1, ?_⟩
  intro x hx y hy z hz hSegment
  rw [openSegment_eq_image ℝ] at hSegment
  obtain ⟨t, ht, he⟩ := hSegment
  have hCombination : (1 - t) * (x 1).re + t * (y 1).re = 1 := by
    have h := congrArg (fun f : WeakDual ℂ A ↦ (f 1).re) he
    change ((1 - t) • x 1 + t • y 1).re = (z 1).re at h
    rw [hz.2] at h
    simpa only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.one_re] using h
  have hReX : (x 1).re = ‖x.toStrongDual‖ := by
    rw [quasiState_apply_one_eq_norm hx, Complex.ofReal_re]
  have hReY : (y 1).re = ‖y.toStrongDual‖ := by
    rw [quasiState_apply_one_eq_norm hy, Complex.ofReal_re]
  have hTermX : 0 ≤ (1 - t) * (1 - (x 1).re) :=
    mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr (hReX.trans_le hx.2))
  have hTermY : 0 ≤ t * (1 - (y 1).re) :=
    mul_nonneg ht.1.le (sub_nonneg.mpr (hReY.trans_le hy.2))
  have hSum : (1 - t) * (1 - (x 1).re) + t * (1 - (y 1).re) = 0 := by
    calc
      _ = 1 - ((1 - t) * (x 1).re + t * (y 1).re) := by ring
      _ = 0 := by rw [hCombination, sub_self]
  have hProduct : (1 - t) * (1 - (x 1).re) = 0 := by
    refine le_antisymm ?_ hTermX
    exact (le_add_of_nonneg_right hTermY).trans_eq hSum
  have hValue : (x 1).re = 1 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hProduct).resolve_left (sub_pos.mpr ht.2).ne')).symm
  exact ⟨hx, by rw [quasiState_apply_one_eq_norm hx, ← hReX, hValue, Complex.ofReal_one]⟩

/-- On a unital C*-algebra, pure states are exactly the extreme normalized quasi-states. -/
theorem isPureState_iff_mem_extremePoints_normalizedQuasiStateSpace
    {A : Type u} [CStarAlgebra A] {f : WeakDual ℂ A} :
    IsPureState f ↔ f ∈ (normalizedQuasiStateSpace A).extremePoints ℝ := by
  rw [(isExtreme_normalizedQuasiStateSpace A).extremePoints_eq]
  constructor
  · intro hf
    refine ⟨⟨hf.2.1, ?_⟩, hf.2⟩
    rw [quasiState_apply_one_eq_norm hf.2.1, isPureState_norm_eq_one hf, Complex.ofReal_one]
  · rintro ⟨hFace, hExtreme⟩
    refine ⟨?_, hExtreme⟩
    intro hZero
    have hone : f 1 = 1 := hFace.2
    rw [hZero] at hone
    change (0 : ℂ) = 1 at hone
    exact zero_ne_one hone

end Papers.DixmierSpectra260926319v2.Certificate
