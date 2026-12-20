module

public import Papers.DixmierSpectra260926319v2.Certificate.CHQuotientStage

/-!
# Interchanging the active and receiving sides

The stage and compatibility conditions are preserved by reversing
the classwise equivalence and interchanging the two laws.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

variable {X Y T : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace T] [StandardBorelSpace T]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}

namespace CHQuotientStage

/-- Exchange the two quotient sides and reverse their core equivalence. -/
def swap (a : CHQuotientStage (T := T) P R) : CHQuotientStage (T := T) R P where
  label_nonempty := a.label_nonempty
  left := a.right
  right := a.left
  coreEquiv := a.coreEquiv.symm
  laws_match := by
    intro t B hB
    let e := a.coreEquiv.quotientEquiv
    have hPre : MeasurableSet (e.symm '' B) := e.symm.measurableEmbedding.measurableSet_image.mpr hB
    have he : e '' (e.symm '' B) = B := by
      rw [← image_comp, MeasurableEquiv.self_comp_symm, image_id]
    exact (a.laws_match t (e.symm '' B) hPre).symm.trans (congrArg (a.right.law t) he)

@[simp] theorem swap_swap (a : CHQuotientStage (T := T) P R) : a.swap.swap = a := by
  cases a
  rfl

end CHQuotientStage

namespace CHStageExtension

variable {D : Type*} [MeasurableSpace D] [StandardBorelSpace D]
  {a : CHQuotientStage (T := T) P R} {b : CHQuotientStage (T := D) P R}

/-- Exchange the two sides of a compatible pair of stages. -/
def swap (ab : CHStageExtension a b) : CHStageExtension a.swap b.swap where
  left_le := ab.right_le
  right_le := ab.left_le
  coreExtends := by
    intro q
    let e := a.coreEquiv.quotientEquiv
    let f := b.coreEquiv.quotientEquiv
    change f.symm (Set.inclusion ab.right_le q) = Set.inclusion ab.left_le (e.symm q)
    apply f.injective
    rw [MeasurableEquiv.apply_symm_apply]
    change Set.inclusion ab.right_le q = b.coreEquiv.quotientEquiv (Set.inclusion ab.left_le (e.symm q))
    rw [ab.coreExtends]
    exact congrArg (Set.inclusion ab.right_le) (e.apply_symm_apply q).symm
  bond := ab.bond
  measurable_bond := ab.measurable_bond
  surjective_bond := ab.surjective_bond
  left_factor := ab.right_factor
  right_factor := ab.left_factor
  left_absorption := ab.right_absorption
  right_absorption := ab.left_absorption
  core_matching := by
    intro B hB
    let e := a.coreEquiv.quotientEquiv
    let f := b.coreEquiv.quotientEquiv
    let B₀ := e.symm '' B
    have hB₀ : MeasurableSet B₀ := e.symm.measurableEmbedding.measurableSet_image.mpr hB
    have he : e '' B₀ = B := by
      change e '' (e.symm '' B) = B
      ext q
      constructor
      · rintro ⟨r, ⟨z, hz, rfl⟩, hr⟩
        have hq : z = q := (e.apply_symm_apply z).symm.trans hr
        exact hq ▸ hz
      · intro hq
        exact ⟨e.symm q, ⟨q, hq, rfl⟩, e.apply_symm_apply q⟩
    let L := (Subtype.val : b.left.core → _) ⁻¹' a.left.sectionEvent B₀
    let K := (Subtype.val : b.right.core → _) ⁻¹' a.right.sectionEvent B
    have hEq : f '' L = K := (ab.core_matching B₀ hB₀).trans (by rw [he])
    change f.symm '' K = L
    rw [← hEq]
    ext q
    constructor
    · rintro ⟨r, ⟨z, hz, rfl⟩, hr⟩
      have hq : z = q := (f.symm_apply_apply z).symm.trans hr
      exact hq ▸ hz
    · intro hq
      exact ⟨f q, ⟨q, hq, rfl⟩, f.symm_apply_apply q⟩

end CHStageExtension
end Papers.DixmierSpectra260926319v2.Certificate
