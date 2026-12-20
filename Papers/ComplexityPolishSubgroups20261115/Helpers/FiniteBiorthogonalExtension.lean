module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CompactDenseEmbedding

open Set Finset
open scoped BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The values with indices below `n` form a finite biorthogonal system. -/
structure FiniteBiorthogonal (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) where
  vector : ℕ → E
  dual : ℕ → StrongDual ℝ E
  ortho : ∀ i < n, ∀ j < n, dual i (vector j) = if i = j then 1 else 0

namespace FiniteBiorthogonal

variable {n : ℕ} (B : FiniteBiorthogonal E n)

/-- The span of the vectors already selected. -/
def linearSpan : Submodule ℝ E := Submodule.span ℝ (B.vector '' Set.Iio n)

theorem vector_mem_linearSpan {i : ℕ} (hi : i < n) :
    B.vector i ∈ B.linearSpan :=
  Submodule.subset_span (mem_image_of_mem B.vector hi)

def project : E →L[ℝ] E :=
  ∑ i ∈ Finset.range n, (B.dual i).smulRight (B.vector i)

theorem project_apply (x : E) :
    B.project x = ∑ i ∈ Finset.range n, B.dual i x • B.vector i := by
  simp [project, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]

theorem project_mem_linearSpan (x : E) : B.project x ∈ B.linearSpan := by
  rw [B.project_apply]
  exact Submodule.sum_mem _ fun i hi ↦
    Submodule.smul_mem _ _ (B.vector_mem_linearSpan (Finset.mem_range.mp hi))

theorem dual_project {i : ℕ} (hi : i < n) (x : E) :
    B.dual i (B.project x) = B.dual i x := by
  rw [B.project_apply, map_sum]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · rw [map_smul, B.ortho i hi i hi, if_pos rfl, smul_eq_mul, mul_one]
  · intro j hj hji
    rw [map_smul, B.ortho i hi j (Finset.mem_range.mp hj), if_neg hji.symm, smul_zero]

@[simp] theorem project_vector {j : ℕ} (hj : j < n) :
    B.project (B.vector j) = B.vector j := by
  rw [B.project_apply, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · rw [B.ortho j hj j hj, if_pos rfl, one_smul]
  · intro i hi hij
    rw [B.ortho i (Finset.mem_range.mp hi) j hj, if_neg hij, zero_smul]

/-- Adjoin one biorthogonal pair at the next index. -/
def extend (u : E) (g : StrongDual ℝ E)
    (hu : ∀ i < n, B.dual i u = 0)
    (hg : ∀ i < n, g (B.vector i) = 0) (hgu : g u = 1) : FiniteBiorthogonal E (n + 1) where
  vector := Function.update B.vector n u
  dual := Function.update B.dual n g
  ortho i hi j hj := by
    by_cases hin : i = n
    · subst i
      by_cases hjn : j = n
      · subst j
        simpa using hgu
      · simpa [Function.update_of_ne hjn, Ne.symm hjn] using hg j (by omega)
    · by_cases hjn : j = n
      · subst j
        simpa [Function.update_of_ne hin, hin] using hu i (by omega)
      · simpa [Function.update_of_ne hin, Function.update_of_ne hjn] using
          B.ortho i (by omega) j (by omega)

/-- A larger system agrees with a smaller one on all of its chosen pairs. -/
def Agrees {m : ℕ} (C : FiniteBiorthogonal E m) : Prop :=
  ∀ i < n, C.vector i = B.vector i ∧ C.dual i = B.dual i

theorem agrees_refl : B.Agrees B := fun _ _ ↦ ⟨rfl, rfl⟩

theorem agrees_trans {m k : ℕ} {C : FiniteBiorthogonal E m} {D : FiniteBiorthogonal E k}
    (hm : n ≤ m) (hBC : B.Agrees C) (hCD : C.Agrees D) : B.Agrees D := by
  intro i hi
  exact ⟨(hCD i (hi.trans_le hm)).1.trans (hBC i hi).1,
    (hCD i (hi.trans_le hm)).2.trans (hBC i hi).2⟩

theorem span_le_of_agrees {m : ℕ} {C : FiniteBiorthogonal E m} (hm : n ≤ m)
    (hBC : B.Agrees C) : B.linearSpan ≤ C.linearSpan := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  rw [← (hBC i hi).1]
  exact C.vector_mem_linearSpan ((show i < n from hi).trans_le hm)

theorem agrees_extend (u : E) (g : StrongDual ℝ E)
    (hu : ∀ i < n, B.dual i u = 0)
    (hg : ∀ i < n, g (B.vector i) = 0) (hgu : g u = 1) :
    B.Agrees (B.extend u g hu hg hgu) := by
  intro i hi
  simp [extend, Function.update_of_ne (ne_of_lt hi)]

/-- A nonzero residual of the finite projection supplies a new vector, and
Hahn–Banach supplies its normalized coordinate after removing the old part. -/
theorem exists_dual_for_residual {u : E} (hu : u ≠ 0)
    (hZero : ∀ i < n, B.dual i u = 0) :
    ∃ g : StrongDual ℝ E, (∀ i < n, g (B.vector i) = 0) ∧ g u = 1 := by
  obtain ⟨f, _, hf⟩ := exists_dual_vector ℝ u (norm_ne_zero_iff.mpr hu)
  refine ⟨‖u‖⁻¹ • (f - f.comp B.project), ?_, ?_⟩
  · intro i hi
    simp [B.project_vector hi]
  · have hPu : B.project u = 0 := by
      rw [B.project_apply]
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [hZero i (Finset.mem_range.mp hi), zero_smul]
    simp [hPu, hf, norm_ne_zero_iff.mpr hu]

private theorem exists_residual_ne_zero (hE : ¬ FiniteDimensional ℝ E) :
    ∃ w : E, w - B.project w ≠ 0 := by
  by_contra! h
  have htop : B.linearSpan = ⊤ := by
    apply top_unique
    intro x _
    exact (sub_eq_zero.mp (h x)).symm ▸ B.project_mem_linearSpan x
  have hfin : FiniteDimensional ℝ B.linearSpan :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio n).image B.vector)
  let : FiniteDimensional ℝ (⊤ : Submodule ℝ E) := htop ▸ hfin
  exact hE (FiniteDimensional.of_surjective (Submodule.topEquiv (R := ℝ) (M := E)).toLinearMap
    (Submodule.topEquiv (R := ℝ) (M := E)).surjective)

/-- The next pair can be chosen so the enlarged span contains a prescribed vector. -/
theorem exists_add_vector (hE : ¬ FiniteDimensional ℝ E) (x : E) :
    ∃ C : FiniteBiorthogonal E (n + 1), B.Agrees C ∧ x ∈ C.linearSpan := by
  by_cases hx : x - B.project x = 0
  · obtain ⟨w, hw⟩ := B.exists_residual_ne_zero hE
    have hu (i) (hi : i < n) : B.dual i (w - B.project w) = 0 := by
      rw [map_sub, B.dual_project hi, sub_self]
    obtain ⟨g, hg, hgu⟩ := B.exists_dual_for_residual hw hu
    let C := B.extend (w - B.project w) g hu hg hgu
    have hBC := B.agrees_extend (w - B.project w) g hu hg hgu
    exact ⟨C, hBC, B.span_le_of_agrees (Nat.le_succ n) hBC
      ((sub_eq_zero.mp hx).symm ▸ B.project_mem_linearSpan x)⟩
  · let u := x - B.project x
    have hu (i) (hi : i < n) : B.dual i u = 0 := by
      change B.dual i (x - B.project x) = 0
      rw [map_sub, B.dual_project hi, sub_self]
    obtain ⟨g, hg, hgu⟩ := B.exists_dual_for_residual hx hu
    let C := B.extend u g hu hg hgu
    have hBC := B.agrees_extend u g hu hg hgu
    have huC : u ∈ C.linearSpan := by
      have h := C.vector_mem_linearSpan (i := n) (Nat.lt_succ_self n)
      simpa [C, extend] using h
    refine ⟨C, hBC, ?_⟩
    have hsum := C.linearSpan.add_mem huC
      (B.span_le_of_agrees (Nat.le_succ n) hBC (B.project_mem_linearSpan x))
    simpa [u] using hsum

/-- The next pair can be chosen so the new common kernel annihilates a
prescribed functional. -/
theorem exists_add_dual (hE : ¬ FiniteDimensional ℝ E) (f : StrongDual ℝ E) :
    ∃ C : FiniteBiorthogonal E (n + 1), B.Agrees C ∧
      ∀ x, (∀ i < n + 1, C.dual i x = 0) → f x = 0 := by
  let g := f - f.comp B.project
  have hOld (x : E) (hx : ∀ i < n, B.dual i x = 0) : B.project x = 0 := by
    rw [B.project_apply]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [hx i (Finset.mem_range.mp hi), zero_smul]
  by_cases hg : g = 0
  · obtain ⟨C, hBC, _⟩ := B.exists_add_vector hE (0 : E)
    refine ⟨C, hBC, fun x hx ↦ ?_⟩
    have hp := hOld x fun i hi ↦ (congrArg (fun l : StrongDual ℝ E ↦ l x) (hBC i hi).2).symm.trans
      (hx i (hi.trans (Nat.lt_succ_self n)))
    have h := congrArg (fun l : StrongDual ℝ E ↦ l x) hg
    simpa [g, hp] using h
  · obtain ⟨w, hw⟩ : ∃ w : E, g w ≠ 0 := by
      by_contra! h
      exact hg (ContinuousLinearMap.ext fun w ↦ h w)
    let u := (g w)⁻¹ • (w - B.project w)
    have hu (i) (hi : i < n) : B.dual i u = 0 := by
      change B.dual i ((g w)⁻¹ • (w - B.project w)) = 0
      rw [map_smul, map_sub, B.dual_project hi, sub_self, smul_zero]
    have hgv (i) (hi : i < n) : g (B.vector i) = 0 := by
      simp [g, B.project_vector hi]
    have hgu : g u = 1 := by
      change g ((g w)⁻¹ • (w - B.project w)) = 1
      have hgp : g (B.project w) = 0 := by
        rw [B.project_apply, map_sum]
        exact Finset.sum_eq_zero fun i hi ↦ by
          rw [map_smul, hgv i (Finset.mem_range.mp hi), smul_zero]
      simp [hgp, hw]
    let C := B.extend u g hu hgv hgu
    have hBC := B.agrees_extend u g hu hgv hgu
    refine ⟨C, hBC, fun x hx ↦ ?_⟩
    have hp := hOld x fun i hi ↦ (congrArg (fun l : StrongDual ℝ E ↦ l x) (hBC i hi).2).symm.trans
      (hx i (hi.trans (Nat.lt_succ_self n)))
    have hxg : g x = 0 := by simpa [C, extend] using hx n (Nat.lt_succ_self n)
    simpa [g, hp] using hxg

end FiniteBiorthogonal

end

end Papers.ComplexityPolishSubgroups20261115.CompactDenseEmbedding
