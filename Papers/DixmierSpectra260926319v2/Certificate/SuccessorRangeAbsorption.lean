module

public import Papers.DixmierSpectra260926319v2.Certificate.ZeroOneQuotientRetraction

/-!
# Preservation of section events at a CH successor

Each new core law is concentrated on the increment at the prescribed old
label. It therefore evaluates an old section event by the corresponding
old core law. Applying this fact to the label of each remaining outside
point proves the range absorption identity.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.QuotientRetraction

open Filter MeasureTheory Set

variable {Q T S : Type*} [MeasurableSpace Q] {H K : Set Q}

/-- A new law concentrated on increment points at an old label evaluates
every old section event exactly as the old law at that label. -/
theorem measure_preimage_extend_of_ae_oldLabel
    (laws : T → Measure H) (oldLabel : (Hᶜ : Set Q) → T) (t : T)
    (ν : Measure K) [IsProbabilityMeasure ν] [IsZeroOneMeasure (laws t)]
    (hSupport : ∀ᵐ p ∂ν, ∃ hp : p.val ∈ Hᶜ, oldLabel ⟨p.val, hp⟩ = t)
    (B : Set H) :
    ν ((Subtype.val : K → Q) ⁻¹' extend laws oldLabel B) = laws t B := by
  let A : Set K := (Subtype.val : K → Q) ⁻¹' extend laws oldLabel B
  have hOnSupport : ∀ᵐ p ∂ν, p ∈ A ↔ laws t B = 1 :=
    hSupport.mono fun p ⟨hp, hLabel⟩ => by
      change (p : Q) ∈ extend laws oldLabel B ↔ laws t B = 1
      rw [mem_extend_outside laws oldLabel B ⟨p.val, hp⟩, hLabel]
  change ν A = laws t B
  rcases (laws t).zero_one B with hZero | hOne
  · have hEmpty : A =ᵐ[ν] (∅ : Set K) :=
      eventuallyEq_empty.mpr (hOnSupport.mono fun _ hp hMem => zero_ne_one (hZero.symm.trans (hp.mp hMem)))
    rw [measure_congr hEmpty, measure_empty, hZero]
  · have hUniv : A =ᵐ[ν] (univ : Set K) :=
      eventuallyEq_set.mpr (hOnSupport.mono fun _ hp => ⟨fun _ => mem_univ _, fun _ => hp.mpr hOne⟩)
    rw [measure_congr hUniv, measure_univ, hOne]

/-- Extending the restriction of an old section event from the new core
recovers that old event on the whole ambient quotient. -/
theorem extend_preimage_extend_eq_of_successor
    (laws : T → Measure H) (oldLabel : (Hᶜ : Set Q) → T)
    (newLaws : S → Measure K) (newLabel : (Kᶜ : Set Q) → S)
    (r : S → T) (hHK : H ⊆ K)
    (hOldZeroOne : ∀ t, IsZeroOneMeasure (laws t))
    (hNewProb : ∀ s, IsProbabilityMeasure (newLaws s))
    (hBond : ∀ q : (Kᶜ : Set Q),
      r (newLabel q) = oldLabel ⟨q.val, fun hq => q.property (hHK hq)⟩)
    (hSupport : ∀ s, ∀ᵐ p ∂newLaws s,
      ∃ hp : p.val ∈ Hᶜ, oldLabel ⟨p.val, hp⟩ = r s)
    (B : Set H) :
    extend newLaws newLabel ((Subtype.val : K → Q) ⁻¹' extend laws oldLabel B) =
      extend laws oldLabel B := by
  apply extend_preimage_eq_of_law newLaws newLabel
  intro q
  letI := hNewProb (newLabel q)
  letI := hOldZeroOne (r (newLabel q))
  let x : (Hᶜ : Set Q) := ⟨q.val, fun hq => q.property (hHK hq)⟩
  calc
    _ ↔ laws (r (newLabel q)) B = 1 := by
      rw [measure_preimage_extend_of_ae_oldLabel laws oldLabel (r (newLabel q))
        (newLaws (newLabel q)) (hSupport (newLabel q)) B]
    _ ↔ laws (oldLabel x) B = 1 := by rw [hBond q]
    _ ↔ q.val ∈ extend laws oldLabel B := (mem_extend_outside laws oldLabel B x).symm

end Papers.DixmierSpectra260926319v2.Certificate.QuotientRetraction
