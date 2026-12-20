module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Unitary translation of a total Gram family

A group-indexed total family with a left-translation-invariant Gram matrix determines a
representation by norm preserving continuous linear operators. No topology on the group
and no continuity in the group parameter are required at this layer.
-/

public section

universe u

namespace Toolkit.Tricks.Topology

/-- In [a complex Hilbert space](hyp:E,hNorm,hInner,hComplete),
[a family indexed by a group](hyp:G,hGroup,b) with [dense complex linear span](hyp:hDense)
and [inner products unchanged by simultaneous left translation](hyp:hGram) determines
[a norm preserving representation that translates the family](goal).

On finite linear combinations send b x to b (g * x). Equality of Gram matrices makes this
well-defined and norm preserving, even when the family is linearly dependent. Extend to
the completion, using g inverse for the inverse operator. Equality on the dense span proves
the identity and multiplication laws. ContRepresentation only bundles continuity of each
linear operator; strong continuity in g is proved in UnitaryContinuity, not assumed here.
Do not assume a basis, linear independence, a finite group, or an irreducible summand.
-/
theorem exists_unitary_representation_of_invariant_gram
    {G : Type u} [hGroup : Group G] {E : Type u} [hNorm : NormedAddCommGroup E]
    [hInner : InnerProductSpace ℂ E] [hComplete : CompleteSpace E] (b : G → E)
    (hDense : (Submodule.span ℂ (Set.range b)).topologicalClosure = ⊤)
    (hGram : ∀ g x y : G, inner ℂ (b (g * x)) (b (g * y)) = inner ℂ (b x) (b y)) :
    ∃ ρ : ContRepresentation ℂ G E,
      (∀ (g : G) (v : E), ‖ρ g v‖ = ‖v‖) ∧ ∀ g x : G, ρ g (b x) = b (g * x) := by
  classical
  let e : (G →₀ ℂ) →ₗ[ℂ] E := Finsupp.linearCombination ℂ b
  let f (g : G) : (G →₀ ℂ) →ₗ[ℂ] E :=
    Finsupp.linearCombination ℂ (fun x ↦ b (g * x))
  have hnorm (g : G) (c : G →₀ ℂ) : ‖f g c‖ = ‖e c‖ := by
    have hi : inner ℂ (f g c) (f g c) = inner ℂ (e c) (e c) := by
      simp only [f, e, Finsupp.linearCombination_apply, Finsupp.sum,
        sum_inner, inner_sum, inner_smul_left, inner_smul_right, hGram]
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, hi]
  have hd : DenseRange e := by
    change Dense (LinearMap.range e : Set E)
    rw [show LinearMap.range e = Submodule.span ℂ (Set.range b) from
      Finsupp.range_linearCombination ℂ]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr hDense
  let T (g : G) : E →L[ℂ] E := (f g).extendOfNorm e
  have hbound (g : G) : ∀ c, ‖f g c‖ ≤ 1 * ‖e c‖ := by
    intro c
    simp [hnorm]
  have hT (g : G) (c : G →₀ ℂ) : T g (e c) = f g c :=
    LinearMap.extendOfNorm_eq hd ⟨1, hbound g⟩ c
  have hb (g x : G) : T g (b x) = b (g * x) := by
    simpa [e, f] using hT g (Finsupp.single x 1)
  have hspan : Dense (Submodule.span ℂ (Set.range b) : Set E) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr hDense
  have hone : T 1 = ContinuousLinearMap.id ℂ E := by
    apply ContinuousLinearMap.ext_on hspan
    rintro _ ⟨x, rfl⟩
    simp [hb]
  have hmul (g h : G) : T (g * h) = T g * T h := by
    apply ContinuousLinearMap.ext_on hspan
    rintro _ ⟨x, rfl⟩
    simp [hb, mul_assoc]
  let ρ : ContRepresentation ℂ G E :=
    { toMonoidHom := { toFun := T, map_one' := hone, map_mul' := hmul } }
  refine ⟨ρ, ?_, hb⟩
  intro g v
  change ‖T g v‖ = ‖v‖
  apply le_antisymm
  · simpa only [one_mul] using
      LinearMap.norm_extendOfNorm_apply_le hd 1 (hbound g) v
  · have hv : T g⁻¹ (T g v) = v := by
      rw [← mul_apply_eq_comp, ← hmul, inv_mul_cancel, hone]
      rfl
    have hh := LinearMap.norm_extendOfNorm_apply_le hd 1 (hbound g⁻¹) (T g v)
    change ‖T g⁻¹ (T g v)‖ ≤ 1 * ‖T g v‖ at hh
    simpa only [hv, one_mul] using hh

end Toolkit.Tricks.Topology
