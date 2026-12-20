module

public import Papers.DixmierSpectra260926319v2.Certificate.ZeroOneQuotientRetraction
public import Mathlib.Data.Set.Inclusion

/-!
# Matching section events on enlarged cores

On the old cores, the enlarged equivalence acts by the old equivalence.
On the increments, it preserves the old label, and the two old laws
therefore agree on corresponding section events.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.QuotientRetraction

open MeasureTheory Set

/-- The enlarged equivalence maps the restriction of an old section
event to the restriction of its old corresponding event. -/
theorem image_preimage_extend_eq_of_successor
    {Q₀ Q₁ T : Type*} [MeasurableSpace Q₀] [MeasurableSpace Q₁]
    {H₀ K₀ : Set Q₀} {H₁ K₁ : Set Q₁}
    (h₀ : H₀ ⊆ K₀) (h₁ : H₁ ⊆ K₁)
    (e : H₀ ≃ H₁) (e' : K₀ ≃ K₁)
    (laws₀ : T → Measure H₀) (label₀ : (H₀ᶜ : Set Q₀) → T)
    (laws₁ : T → Measure H₁) (label₁ : (H₁ᶜ : Set Q₁) → T)
    (hExtends : ∀ x : H₀, e' (Set.inclusion h₀ x) = Set.inclusion h₁ (e x))
    (hLabels : ∀ (p : K₀) (hp : p.val ∈ H₀ᶜ) (hp' : (e' p).val ∈ H₁ᶜ),
      label₁ ⟨(e' p).val, hp'⟩ = label₀ ⟨p.val, hp⟩)
    (B : Set H₀) (hLaws : ∀ t, laws₁ t (e '' B) = laws₀ t B) :
    e' '' ((Subtype.val : K₀ → Q₀) ⁻¹' extend laws₀ label₀ B) =
      (Subtype.val : K₁ → Q₁) ⁻¹' extend laws₁ label₁ (e '' B) := by
  have hOutside (p : K₀) (hp : p.val ∉ H₀) : (e' p).val ∉ H₁ := by
    intro hp'
    let y : H₁ := ⟨(e' p).val, hp'⟩
    have hSame : e' (Set.inclusion h₀ (e.symm y)) = e' p := by
      calc
        _ = Set.inclusion h₁ (e (e.symm y)) := hExtends (e.symm y)
        _ = Set.inclusion h₁ y := congrArg (Set.inclusion h₁) (e.apply_symm_apply y)
        _ = e' p := rfl
    have hVal := congrArg Subtype.val (e'.injective hSame)
    change (e.symm y).val = p.val at hVal
    exact hp (hVal ▸ (e.symm y).property)
  have hCorrespond (p : K₀) :
      p.val ∈ extend laws₀ label₀ B ↔ (e' p).val ∈ extend laws₁ label₁ (e '' B) := by
    by_cases hp : p.val ∈ H₀
    · let x : H₀ := ⟨p.val, hp⟩
      have hOld : e' p = Set.inclusion h₁ (e x) := hExtends x
      rw [hOld, mem_extend_inside laws₀ label₀ B x,
        mem_extend_inside laws₁ label₁ (e '' B) (e x)]
      constructor
      · exact fun hx => ⟨x, hx, rfl⟩
      · rintro ⟨z, hz, hzEq⟩
        exact e.injective hzEq ▸ hz
    · have hp' := hOutside p hp
      rw [mem_extend_outside laws₀ label₀ B ⟨p.val, hp⟩,
        mem_extend_outside laws₁ label₁ (e '' B) ⟨(e' p).val, hp'⟩,
        hLabels p hp hp', hLaws (label₀ ⟨p.val, hp⟩)]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (hCorrespond p).mp hp
  · intro hq
    refine ⟨e'.symm q, (hCorrespond (e'.symm q)).mpr ?_, e'.apply_symm_apply q⟩
    rw [e'.apply_symm_apply]
    exact hq

end Papers.DixmierSpectra260926319v2.Certificate.QuotientRetraction
