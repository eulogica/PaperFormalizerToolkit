module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BidualImages

open Function Set Topology
open scoped Pointwise

section Fibers

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Z] [Module ℝ Z]

/-- The literal sum with the kernel is the union of fibers meeting C. -/
theorem add_ker_eq_preimage_image (f : V →ₗ[ℝ] Z) (C : Set V) :
    C + (f.ker : Set V) = f ⁻¹' (f '' C) := by
  ext x
  constructor
  · rintro ⟨c, hc, z, hz, rfl⟩
    exact ⟨c, hc, by rw [map_add, LinearMap.mem_ker.mp hz, add_zero]⟩
  · rintro ⟨c, hc, hcx⟩
    refine ⟨c, hc, x - c, LinearMap.mem_ker.mpr ?_, ?_⟩
    · rw [map_sub, ← hcx, sub_self]
    · change c + (x - c) = x
      rw [sub_eq_add_neg, ← add_assoc, add_comm c x, add_assoc, add_neg_cancel, add_zero]

/-- The correct-ball identity holds for any test set D containing the given
responsible representatives C. The subtracted image removes entire fibers. -/
theorem image_eq_sdiff_image_outside_saturation (f : V →ₗ[ℝ] Z) {C D : Set V}
    (hCD : C ⊆ D) :
    f '' C = f '' D \ f '' (D \ (C + (f.ker : Set V))) := by
  rw [add_ker_eq_preimage_image]
  ext y
  constructor
  · intro hC
    refine ⟨Set.image_mono hCD hC, ?_⟩
    rintro ⟨x, hx, rfl⟩
    exact hx.2 hC
  · rintro ⟨⟨x, hD, rfl⟩, hOut⟩
    by_contra hC
    exact hOut ⟨x, ⟨hD, hC⟩, rfl⟩

end Fibers

section ClosedSum

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- A closed sum of two complementary ranges is homeomorphic to the product.
The image of C times the entire second summand is the norm-closed saturation. -/
theorem isClosed_image_add_submodule_of_isClosed_sup (j : E →L[ℝ] B)
    (hj : Function.Injective j) (K : Submodule ℝ B) (hK : IsClosed (K : Set B))
    (hDisjoint : Disjoint j.range K) (hSum : IsClosed ((j.range ⊔ K : Submodule ℝ B) : Set B))
    {C : Set E} (hC : IsClosed C) : IsClosed (j '' C + (K : Set B)) := by
  let g : E × K →L[ℝ] B := j.coprod K.subtypeL
  have hRange : g.range = j.range ⊔ K := by
    ext y
    constructor
    · rintro ⟨⟨x, k⟩, rfl⟩
      exact Submodule.mem_sup.mpr ⟨j x, ⟨x, rfl⟩, k, k.property, rfl⟩
    · intro hy
      obtain ⟨_, ⟨x, rfl⟩, k, hk, rfl⟩ := Submodule.mem_sup.mp hy
      exact ⟨(x, ⟨k, hk⟩), rfl⟩
  have hgKer : g.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change j x.1 + (x.2 : B) = 0 at hx
    have hNeg : j x.1 = -(x.2 : B) := by
      calc
        j x.1 = j x.1 + (x.2 : B) - (x.2 : B) := (add_sub_cancel_right _ _).symm
        _ = -(x.2 : B) := by rw [hx, zero_sub]
    have hjK : j x.1 ∈ K := hNeg.symm ▸ K.neg_mem x.2.property
    have hjZero := Submodule.disjoint_def.mp hDisjoint (j x.1) ⟨x.1, rfl⟩ hjK
    have hFirst : x.1 = 0 := hj (hjZero.trans j.map_zero.symm)
    have hSecond : x.2 = 0 := Subtype.ext (by
      change (x.2 : B) = 0
      simpa only [hjZero, zero_add] using hx)
    exact Prod.ext hFirst hSecond
  have hgClosed : IsClosed (g.range : Set B) := hRange.symm ▸ hSum
  let : CompleteSpace K := hK.completeSpace_coe
  let : CompleteSpace g.range := hgClosed.completeSpace_coe
  let p := g.rangeRestrict
  have hpInj : Function.Injective p := by
    intro x y he
    exact (LinearMap.ker_eq_bot.mp hgKer) (congrArg (fun a : g.range ↦ (a : B)) he)
  have hpSurj : Function.Surjective p := by
    intro z
    obtain ⟨x, hx⟩ := z.property
    exact ⟨x, Subtype.ext hx⟩
  let q := ContinuousLinearEquiv.ofBijective p (LinearMap.ker_eq_bot.mpr hpInj)
    (LinearMap.range_eq_top.mpr hpSurj)
  have hClosed : IsClosed (q.toHomeomorph '' (C ×ˢ (univ : Set K))) :=
    q.toHomeomorph.isClosedMap _ (hC.prod isClosed_univ)
  have hAmbientClosed := hgClosed.isClosedMap_subtype_val _ hClosed
  have hImages : (fun z : g.range ↦ (z : B)) '' (q.toHomeomorph '' (C ×ˢ (univ : Set K))) =
      j '' C + (K : Set B) := by
    rw [Set.image_image]
    ext y
    constructor
    · rintro ⟨⟨x, k⟩, hx, rfl⟩
      exact ⟨j x, ⟨x, hx.1, rfl⟩, (k : B), k.property, rfl⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, k, hk, rfl⟩
      exact ⟨(x, ⟨k, hk⟩), ⟨hx, Set.mem_univ _⟩, rfl⟩
  rwa [← hImages]

end ClosedSum
end Papers.ComplexityPolishSubgroups20261115.BidualImages
