module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Hilbert space realization of scalar positive kernels

This is the kernel-only part of the cyclic representation construction. It has no group
action, topology on the index set, continuity assertion, or extreme-point selection step.
Reuse Mathlib's reproducing kernel Hilbert space construction rather than a new quotient.
-/

public section

universe u

open scoped ComplexOrder

namespace Toolkit.Tricks.Topology

/-- [A complex positive semidefinite kernel](hyp:X,K,hK) is
[the inner product matrix of a family with dense complex linear span in a Hilbert space](goal).

Use RKHS.OfKernel on the operator-valued kernel K x y times the identity on the complex
scalars. First transfer scalar matrix positivity to operator matrix positivity, then take
RKHS.kerFun applied to one. RKHS.kernel_ofKernel gives the inner products and
RKHS.kerFun_dense gives totality. Check the orientation: the desired inner product of
the vectors indexed by x and y is K x y, not K y x. The RKHS construction stays in the
universe of X. No finiteness or countability of X may be assumed.
-/
theorem exists_hilbertSpace_of_posSemidef_kernel {X : Type u} (K : X → X → ℂ)
    (hK : Matrix.PosSemidef K) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (b : X → E),
      (∀ x y : X, inner ℂ (b x) (b y) = K x y) ∧
      (Submodule.span ℂ (Set.range b)).topologicalClosure = ⊤ := by
  classical
  let L : Matrix X X (ℂ →L[ℂ] ℂ) :=
    fun x y ↦ K x y • ContinuousLinearMap.id ℂ ℂ
  have hL : L.PosSemidef := by
    apply ((RKHS.posSemidef_tfae (𝕜 := ℂ)).out 0 2).mpr
    constructor
    · funext x y
      change star (K y x • (1 : ℂ →L[ℂ] ℂ)) = K x y • 1
      rw [star_smul, star_one, hK.isHermitian.apply]
    · intro v
      have hv := (Complex.nonneg_iff.mp (hK.2 v)).1
      simpa only [L, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, RCLike.inner_apply, ← RCLike.star_def, star_mul, hK.isHermitian.apply,
        mul_comm, mul_left_comm, mul_assoc, RCLike.re_eq_complex_re] using hv
  have : Fact L.PosSemidef := ⟨hL⟩
  let E := RKHS.OfKernel L
  let b : X → E := fun x ↦ RKHS.kerFun E x 1
  refine ⟨E, inferInstance, inferInstance, inferInstance, b, ?_, ?_⟩
  · intro x y
    change inner ℂ (RKHS.kerFun E x 1) (RKHS.kerFun E y 1) = K x y
    rw [RKHS.kerFun_inner, RKHS.kerFun_apply]
    change inner ℂ 1 (RKHS.kernel (RKHS.OfKernel L) x y 1) = K x y
    rw [RKHS.OfKernel.kernel_ofKernel]
    simp [L]
  · have hd := RKHS.kerFun_dense (𝕜 := ℂ) E
    apply le_antisymm le_top
    rw [← hd]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨x, v, rfl⟩
    have hx : b x ∈ Submodule.span ℂ (Set.range b) :=
      Submodule.subset_span ⟨x, rfl⟩
    simpa [b, ← map_smul] using (Submodule.span ℂ (Set.range b)).smul_mem v hx

end Toolkit.Tricks.Topology
