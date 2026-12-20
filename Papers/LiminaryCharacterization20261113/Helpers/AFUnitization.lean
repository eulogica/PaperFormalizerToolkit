module

public import Papers.LiminaryCharacterization20261113.Helpers.RealizationCore

/-! # AF approximation under scalar unitization

Adjoin the scalar coordinate to each finite-dimensional approximating algebra.
The approximation error lies in the original ideal, where the unitization norm is unchanged.
-/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

open Set Helpers

variable {A : Type} [NonUnitalCStarAlgebra A]

-- @node: afUnitizationSubalgebra
/-- Given [a star subalgebra of a complex C*-algebra](hyp:B), its [unitized subalgebra](goal)
consists of the elements of the ambient unitization whose original-algebra component belongs
to that subalgebra, with an unrestricted complex scalar component. -/
def afUnitizationSubalgebra (B : NonUnitalStarSubalgebra ℂ A) :
    NonUnitalStarSubalgebra ℂ (Unitization ℂ A) where
  carrier := {z | z.snd ∈ B}
  zero_mem' := B.zero_mem
  add_mem' hx hy := B.add_mem hx hy
  mul_mem' {x y} hx hy := B.add_mem (B.add_mem (B.smul_mem x.fst hy)
    (B.smul_mem y.fst hx)) (B.mul_mem hx hy)
  smul_mem' c _ hx := B.smul_mem c hx
  star_mem' hx := B.star_mem' hx

-- @node: afUnitizationSubalgebra_finiteDimensional
/-- For [a finite-dimensional complex star subalgebra](hyp:B),
[the corresponding subalgebra in the ambient unitization is finite-dimensional over the
complex numbers](goal). -/
lemma afUnitizationSubalgebra_finiteDimensional (B : NonUnitalStarSubalgebra ℂ A)
    [FiniteDimensional ℂ B] : FiniteDimensional ℂ (afUnitizationSubalgebra B) := by
  let f : afUnitizationSubalgebra B →ₗ[ℂ] ℂ × B :=
    { toFun := fun z ↦ (z.1.fst, ⟨z.1.snd, z.2⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply FiniteDimensional.of_injective f
  intro x y h
  apply Subtype.ext
  apply Unitization.ext
  · exact congrArg (fun p : ℂ × B ↦ p.1) h
  · exact congrArg (fun p : ℂ × B ↦ (p.2 : A)) h

-- @node: unitization_isAF
/-- If [a complex C*-algebra admits arbitrarily accurate simultaneous approximation of finite
sets by finite-dimensional star subalgebras](hyp:hA), then [its unitization has the same
approximation property](goal). -/
lemma unitization_isAF (hA : IsAF A) : IsAF (Unitization ℂ A) := by
  classical
  intro F ε hε
  obtain ⟨B, hB, happ⟩ := hA (F.image (fun z : Unitization ℂ A ↦ z.snd)) ε hε
  have : FiniteDimensional ℂ B := hB
  refine ⟨afUnitizationSubalgebra B, afUnitizationSubalgebra_finiteDimensional B, ?_⟩
  intro z hz
  obtain ⟨b, hb⟩ := happ z.snd (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
  let y : afUnitizationSubalgebra B := ⟨⟨z.fst, (b : A)⟩, b.2⟩
  refine ⟨y, ?_⟩
  have heq : z - (y : Unitization ℂ A) = Unitization.inr (z.snd - (b : A)) := by
    apply Unitization.ext
    · change z.fst - z.fst = 0
      exact sub_self _
    · rfl
  rw [heq, Unitization.norm_inr]
  exact hb

end Papers.LiminaryCharacterization20261113



