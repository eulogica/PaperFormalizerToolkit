module

public import Papers.DixmierSpectra260926319v2.Certificate.PublishedDiscreteAmenability
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Amenability of semidirect products

A semidirect product of two amenable discrete groups is amenable. If m is an invariant mean on N and
m' is an invariant mean on G, then f ↦ m'(g ↦ m(n ↦ f(gn))) is an invariant mean on the semidirect
product of N and G.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open scoped ENNReal

universe u v

/-- [A bounded function on a set](goal), as an element of ℓ∞. -/
noncomputable def boundedFunction {ι : Type u} (f : ι → ℝ) (C : ℝ) (h : ∀ i, |f i| ≤ C) :
    lp (fun _ : ι ↦ ℝ) ∞ :=
  ⟨f, memℓp_infty ⟨C, by
    rintro _ ⟨i, rfl⟩
    exact h i⟩⟩

theorem norm_boundedFunction_le {ι : Type u} (f : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, |f i| ≤ C) : ‖boundedFunction f C h‖ ≤ C :=
  lp.norm_le_of_forall_le hC h

variable {N : Type u} {G : Type v} [Group N] [Group G] {φ : G →* MulAut N}

/-- [The function n ↦ f(gn) on N](goal), for [a bounded function f on the semidirect
product](hyp:f) and [an element g of G](hyp:g). -/
noncomputable def semidirectSlice (f : lp (fun _ : N ⋊[φ] G ↦ ℝ) ∞) (g : G) :
    lp (fun _ : N ↦ ℝ) ∞ :=
  boundedFunction (fun n ↦ f (.inr g * .inl n)) ‖f‖ fun n ↦
    lp.norm_apply_le_norm (by norm_num) f _

theorem abs_mean_slice_le (m : lp (fun _ : N ↦ ℝ) ∞ →L[ℝ] ℝ) (f : lp (fun _ : N ⋊[φ] G ↦ ℝ) ∞)
    (g : G) : |m (semidirectSlice f g)| ≤ ‖m‖ * ‖f‖ :=
  (m.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (norm_boundedFunction_le _ (norm_nonneg f) _) (norm_nonneg m))

/-- [The function g ↦ m(n ↦ f(gn)) on G](goal), for [a bounded functional m](hyp:m) and [a bounded
function f](hyp:f). -/
noncomputable def semidirectAverage (m : lp (fun _ : N ↦ ℝ) ∞ →L[ℝ] ℝ)
    (f : lp (fun _ : N ⋊[φ] G ↦ ℝ) ∞) : lp (fun _ : G ↦ ℝ) ∞ :=
  boundedFunction (fun g ↦ m (semidirectSlice f g)) (‖m‖ * ‖f‖) (abs_mean_slice_le m f)

/-- [A semidirect product](goal) of [two amenable discrete groups](hyp:hN,hG) is amenable. -/
theorem DiscreteGroupAmenable.semidirectProduct (hN : DiscreteGroupAmenable N)
    (hG : DiscreteGroupAmenable G) (φ : G →* MulAut N) : DiscreteGroupAmenable (N ⋊[φ] G) := by
  obtain ⟨m, hm1, hm0, hm⟩ := hN
  obtain ⟨m', hm1', hm0', hm'⟩ := hG
  let M : lp (fun _ : N ⋊[φ] G ↦ ℝ) ∞ →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun f ↦ m' (semidirectAverage m f)
      map_add' := fun f h ↦ by
        rw [← map_add]
        congr 1
        ext g
        change m (semidirectSlice (f + h) g) = m (semidirectSlice f g) + m (semidirectSlice h g)
        rw [← map_add]
        rfl
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        ext g
        change m (semidirectSlice (c • f) g) = c • m (semidirectSlice f g)
        rw [← map_smul]
        rfl } (‖m'‖ * ‖m‖) fun f ↦ by
      refine (m'.le_opNorm _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_boundedFunction_le _ (by positivity) _) (norm_nonneg m')
  refine ⟨M, ?_, fun f hf ↦ ?_, fun t f h hfh ↦ ?_⟩
  · refine Eq.trans (congrArg m' ?_) hm1'
    ext g
    exact hm1
  · exact hm0' _ fun g ↦ hm0 _ fun n ↦ hf _
  · refine hm' t.right _ _ fun g ↦ ?_
    change m (semidirectSlice h g) = m (semidirectSlice f (t.right⁻¹ * g))
    refine hm (φ g⁻¹ t.left) _ _ fun n ↦ ?_
    change h (.inr g * .inl n) = f (.inr (t.right⁻¹ * g) * .inl ((φ g⁻¹ t.left)⁻¹ * n))
    have h1 : t⁻¹ * (.inr g * .inl n) = .inr (t.right⁻¹ * g) * .inl ((φ g⁻¹ t.left)⁻¹ * n) := by
      ext <;> simp [mul_assoc]
    rw [hfh, h1]

end Papers.DixmierSpectra260926319v2.Certificate
