module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.LocallyConvex.Bounded

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference

open Set
open scoped Pointwise Topology

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The vectors contained in a positive dilate of a balanced convex disk. -/
def finiteGaugeSubmodule (C : Set H) (hConv : Convex ℝ C) (hBal : Balanced ℝ C)
    (hZero : (0 : H) ∈ C) : Submodule ℝ H where
  carrier := {x | ∃ r : ℝ, 0 < r ∧ x ∈ r • C}
  zero_mem' := ⟨1, one_pos, by simpa only [one_smul] using hZero⟩
  add_mem' := by
    rintro _ _ ⟨r, hr, x, hx, rfl⟩ ⟨s, hs, y, hy, rfl⟩
    exact ⟨r + s, add_pos hr hs, hConv.exists_mem_add_smul_eq hx hy hr.le hs.le⟩
  smul_mem' := by
    rintro a _ ⟨r, hr, x, hx, rfl⟩
    let s : ℝ := (‖a‖ + 1) * r
    have hs : 0 < s := mul_pos (by positivity) hr
    refine ⟨s, hs, ?_⟩
    rw [smul_smul]
    apply hBal.smul_mono _ (smul_mem_smul_set hx)
    rw [norm_mul, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg hr.le]
    change ‖a‖ * r ≤ (‖a‖ + 1) * r
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le

variable (C : Set H) (hConv : Convex ℝ C) (hBal : Balanced ℝ C) (hZero : (0 : H) ∈ C)

theorem finiteGaugeSubmodule_coe_eq_iUnion :
    (finiteGaugeSubmodule C hConv hBal hZero : Set H) = ⋃ n : ℕ, ((n : ℝ) + 1) • C := by
  ext x
  constructor
  · rintro ⟨r, hr, hx⟩
    obtain ⟨n, hn⟩ := exists_nat_ge r
    refine mem_iUnion.mpr ⟨n, hBal.smul_mono ?_ hx⟩
    rw [Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
    exact hn.trans (le_add_of_nonneg_right zero_le_one)
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact ⟨(n : ℝ) + 1, by positivity, hn⟩

theorem subset_finiteGaugeSubmodule : C ⊆ finiteGaugeSubmodule C hConv hBal hZero := by
  intro x hx
  exact ⟨1, one_pos, by simpa only [one_smul] using hx⟩

/-- The same disk restricted to its algebraic span of positive dilates. -/
def finiteGaugeDisk : Set (finiteGaugeSubmodule C hConv hBal hZero) :=
  Subtype.val ⁻¹' C

theorem finiteGaugeDisk_convex : Convex ℝ (finiteGaugeDisk C hConv hBal hZero) :=
  hConv.linear_preimage (finiteGaugeSubmodule C hConv hBal hZero).subtype

theorem finiteGaugeDisk_balanced : Balanced ℝ (finiteGaugeDisk C hConv hBal hZero) := by
  rw [balanced_iff_smul_mem]
  intro a ha x hx
  exact hBal.smul_mem ha hx

theorem finiteGaugeDisk_absorbent : Absorbent ℝ (finiteGaugeDisk C hConv hBal hZero) := by
  intro x
  obtain ⟨r, hr, hx⟩ := x.property
  apply Absorbs.of_norm
  refine ⟨r, fun a ha ↦ singleton_subset_iff.mpr ?_⟩
  have h : x.val ∈ a • C :=
    hBal.smul_mono (by simpa only [Real.norm_of_nonneg hr.le] using ha) hx
  obtain ⟨y, hy, hEq⟩ := mem_smul_set.mp h
  refine mem_smul_set.mpr ⟨⟨y, subset_finiteGaugeSubmodule C hConv hBal hZero hy⟩, hy, ?_⟩
  exact Subtype.ext hEq

noncomputable def finiteGaugeSeminorm : Seminorm ℝ (finiteGaugeSubmodule C hConv hBal hZero) :=
  gaugeSeminorm (finiteGaugeDisk_balanced C hConv hBal hZero)
    (finiteGaugeDisk_convex C hConv hBal hZero) (finiteGaugeDisk_absorbent C hConv hBal hZero)

variable [TopologicalSpace H] [ContinuousSMul ℝ H]

theorem finiteGauge_le_one_iff (hClosed : IsClosed C) (x : finiteGaugeSubmodule C hConv hBal hZero) :
    finiteGaugeSeminorm C hConv hBal hZero x ≤ 1 ↔ x.val ∈ C := by
  change gauge (finiteGaugeDisk C hConv hBal hZero) x ≤ 1 ↔ x.val ∈ C
  constructor
  · intro hx
    have hs : IsClosed (finiteGaugeDisk C hConv hBal hZero) := hClosed.preimage continuous_subtype_val
    have h := mem_closure_of_gauge_le_one (finiteGaugeDisk_convex C hConv hBal hZero)
      (show (0 : finiteGaugeSubmodule C hConv hBal hZero) ∈ finiteGaugeDisk C hConv hBal hZero from hZero)
      (finiteGaugeDisk_absorbent C hConv hBal hZero) hx
    rwa [hs.closure_eq] at h
  · exact fun hx ↦ gauge_le_one_of_mem (s := finiteGaugeDisk C hConv hBal hZero) (x := x) hx

theorem finiteGauge_le_iff_mem_dilate (hClosed : IsClosed C) {r : ℝ} (hr : 0 < r)
    (x : finiteGaugeSubmodule C hConv hBal hZero) :
    finiteGaugeSeminorm C hConv hBal hZero x ≤ r ↔ x.val ∈ r • C := by
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  have h := finiteGauge_le_one_iff C hConv hBal hZero hClosed (r⁻¹ • x)
  change finiteGaugeSeminorm C hConv hBal hZero (r⁻¹ • x) ≤ 1 ↔ r⁻¹ • x.val ∈ C at h
  rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_one] at h
  exact h

end Papers.ComplexityPolishSubgroups20261115.LimitDifference
