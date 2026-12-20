module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSPureStateGram
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The Hilbert basis of nonzero GNS residuals

A norm-dense algebra sequence has dense cyclic span. Keeping exactly the
nonzero Gram–Schmidt residuals gives a Hilbert basis, indexed by a
predicate expressed entirely in weak-star scalar coordinates.
-/

@[expose] public section

open InnerProductSpace

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A]

local notation "Pure" => {f : WeakDual ℂ A // IsPureState f}

/-- A norm-dense sequence of algebra elements still generates the GNS
space from the cyclic vector. -/
theorem dense_span_pureStateGNSOrbitVector {f : Pure} (d : PureStateGNSData f)
    (a : ℕ → A) (ha : DenseRange a) :
    Dense (Submodule.span ℂ (Set.range (pureStateGNSOrbitVector d a)) : Set d.rep.val.H) := by
  let q (b : A) : d.rep.val.H := d.rep.val.hom b d.vector
  let S := Submodule.span ℂ (Set.range (pureStateGNSOrbitVector d a))
  let V := S.topologicalClosure
  have hVClosed : IsClosed (V : Set d.rep.val.H) := S.isClosed_topologicalClosure
  have hq : Continuous q := (continuous_eval_const d.vector).comp d.rep.val.continuous_hom
  have hRange : Set.range a ⊆ q ⁻¹' (V : Set d.rep.val.H) := by
    rintro _ ⟨i, rfl⟩
    exact S.le_topologicalClosure (Submodule.subset_span ⟨i, rfl⟩)
  have hSpan : Submodule.span ℂ (Set.range q) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    exact (closure_minimal hRange (hVClosed.preimage hq)) (ha b)
  have hFull : (Submodule.span ℂ (Set.range q)).topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp d.cyclic
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply top_unique
  rw [← hFull]
  exact (Submodule.span ℂ (Set.range q)).topologicalClosure_minimal hSpan hVClosed

/-- The raw indices of the nonzero GNS residuals. -/
abbrev PureStateGNSResidualIndex (a : ℕ → A) (f : Pure) :=
  {n : ℕ // gramSchmidtRowNormSq (pureStateGNSGram a f) n ≠ 0}

/-- The normalized residual at a certified nonzero scalar index. -/
noncomputable def pureStateGNSResidualBasisVector {f : Pure} (d : PureStateGNSData f)
    (a : ℕ → A) (i : PureStateGNSResidualIndex a f) : d.rep.val.H :=
  gramSchmidtNormed ℂ (pureStateGNSOrbitVector d a) i.val

/-- The certified residual vectors are orthonormal. -/
theorem orthonormal_pureStateGNSResidualBasisVector {f : Pure} (d : PureStateGNSData f)
    (a : ℕ → A) : Orthonormal ℂ (pureStateGNSResidualBasisVector d a) := by
  let v := pureStateGNSOrbitVector d a
  let index (i : PureStateGNSResidualIndex a f) :
      {n : ℕ // gramSchmidtNormed ℂ v n ≠ 0} := by
    have h : gramSchmidt ℂ v i.val ≠ 0 :=
      (pureStateGNSGram_residual_ne_zero_iff d a i.val).mp i.property
    have hNorm : (‖gramSchmidt ℂ v i.val‖ : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
    exact ⟨i.val, smul_ne_zero (inv_ne_zero hNorm) h⟩
  have hIndex : Function.Injective index := by
    intro i j hij
    apply Subtype.ext
    exact congrArg (fun j : {n : ℕ // gramSchmidtNormed ℂ v n ≠ 0} => j.val) hij
  exact (gramSchmidtNormed_orthonormal' (𝕜 := ℂ) v).comp index hIndex

/-- Removing the zero residuals retains the dense cyclic span. -/
theorem dense_span_pureStateGNSResidualBasisVector {f : Pure} (d : PureStateGNSData f)
    (a : ℕ → A) (ha : DenseRange a) :
    Dense (Submodule.span ℂ (Set.range (pureStateGNSResidualBasisVector d a)) :
      Set d.rep.val.H) := by
  let v := pureStateGNSOrbitVector d a
  have hDense := dense_span_pureStateGNSOrbitVector d a ha
  change Dense (Submodule.span ℂ (Set.range v) : Set d.rep.val.H) at hDense
  rw [← span_gramSchmidt ℂ v, ← span_gramSchmidtNormed_range (𝕜 := ℂ) v] at hDense
  have hSubspace : Submodule.span ℂ (Set.range (gramSchmidtNormed ℂ v)) ≤
      Submodule.span ℂ (Set.range (pureStateGNSResidualBasisVector d a)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases hi : gramSchmidtRowNormSq (pureStateGNSGram a f) i ≠ 0
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    · have hz : gramSchmidt ℂ v i = 0 := by
        by_contra hNonzero
        exact hi ((pureStateGNSGram_residual_ne_zero_iff d a i).mpr hNonzero)
      rw [gramSchmidtNormed, hz, smul_zero]
      exact Submodule.zero_mem _
  exact Dense.mono hSubspace hDense

/-- The GNS Hilbert basis with scalar-tested nonzero indices. -/
noncomputable def pureStateGNSResidualHilbertBasis {f : Pure} (d : PureStateGNSData f)
    (a : ℕ → A) (ha : DenseRange a) :
    HilbertBasis (PureStateGNSResidualIndex a f) ℂ d.rep.val.H :=
  HilbertBasis.mk (orthonormal_pureStateGNSResidualBasisVector d a)
    (Submodule.dense_iff_topologicalClosure_eq_top.mp
      (dense_span_pureStateGNSResidualBasisVector d a ha)).ge

/-- This Hilbert basis has exactly the prescribed normalized residual vectors. -/
theorem pureStateGNSResidualHilbertBasis_apply {f : Pure} (d : PureStateGNSData f)
    (a : ℕ → A) (ha : DenseRange a) (i : PureStateGNSResidualIndex a f) :
    pureStateGNSResidualHilbertBasis d a ha i = pureStateGNSResidualBasisVector d a i := by
  simp only [pureStateGNSResidualHilbertBasis, HilbertBasis.coe_mk]

end Papers.DixmierSpectra260926319v2.Certificate
