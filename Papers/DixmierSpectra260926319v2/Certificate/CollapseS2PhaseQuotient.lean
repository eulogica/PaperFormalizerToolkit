module
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ProjectiveAction

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PhaseQuotient

open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2Conjugation
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ProjectiveAction
open Toolkit.Foundations.Operator.Schatten

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

/-- Two unitary equivalences differ by a scalar phase when one is a fixed unit-modulus
multiple of the other. This is the algebraic equivalence relation used for projective unitaries;
no topology on its quotient is asserted here. -/
def scalarPhaseRel (U V : H ≃ₗᵢ[ℂ] H) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x : H, V x = c • U x

omit [CompleteSpace H] [SecondCountableTopology H] in
theorem scalarPhaseRel_refl (U : H ≃ₗᵢ[ℂ] H) : scalarPhaseRel U U := by
  refine ⟨1, by norm_num, ?_⟩
  intro x
  simp

omit [CompleteSpace H] [SecondCountableTopology H] in
theorem scalarPhaseRel_symm {U V : H ≃ₗᵢ[ℂ] H} (h : scalarPhaseRel U V) :
    scalarPhaseRel V U := by
  rcases h with ⟨c, hc, hUV⟩
  have hc0 : c ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hc
    norm_num at hc
  refine ⟨c⁻¹, by simp [norm_inv, hc], ?_⟩
  intro x
  rw [hUV x, smul_smul, inv_mul_cancel₀ hc0, one_smul]

omit [CompleteSpace H] [SecondCountableTopology H] in
theorem scalarPhaseRel_trans {U V W : H ≃ₗᵢ[ℂ] H}
    (hUV : scalarPhaseRel U V) (hVW : scalarPhaseRel V W) : scalarPhaseRel U W := by
  rcases hUV with ⟨c, hc, hUV⟩
  rcases hVW with ⟨d, hd, hVW⟩
  refine ⟨d * c, by rw [norm_mul, hd, hc, one_mul], ?_⟩
  intro x
  rw [hVW x, hUV x, smul_smul]

def scalarPhaseSetoid : Setoid (H ≃ₗᵢ[ℂ] H) where
  r := scalarPhaseRel
  iseqv := ⟨scalarPhaseRel_refl, scalarPhaseRel_symm, scalarPhaseRel_trans⟩

/-- The quotient of unitary equivalences by scalar phase, as a set. This declaration does not
supply a quotient topology or Borel structure. -/
abbrev ProjectiveUnitary := Quotient (scalarPhaseSetoid (H := H))

/-- A binary operation induced on phase classes by the usual group multiplication of unitary
equivalences. Its well-definedness follows from scalar-phase invariance under composition. This
definition alone does not equip the quotient with a monoid or group structure. -/
def projectiveMul : ProjectiveUnitary (H := H) → ProjectiveUnitary (H := H) →
    ProjectiveUnitary (H := H) :=
  Quotient.map₂ (fun U V : H ≃ₗᵢ[ℂ] H => U * V) (by
    intro U U' hU V V' hV
    rcases hU with ⟨c, hc, hUU'⟩
    rcases hV with ⟨d, hd, hVV'⟩
    refine ⟨c * d, by rw [norm_mul, hc, hd, one_mul], ?_⟩
    intro x
    change U' (V' x) = (c * d) • U (V x)
    rw [hVV' x, hUU' (d • V x), map_smul, smul_smul])

/-- Conjugation on a supplied Hilbert--Schmidt ideal descends to a function on scalar-phase
classes, valued in linear maps. This does not show that the descended map is a linear isometric
equivalence, or equip the quotient with a group action, topology, or Borel structure. -/
def projectiveConjugation (hs : HilbertSchmidtIdeal H)
    (q : ProjectiveUnitary (H := H)) : hs.Space →ₗ[ℂ] hs.Space :=
  Quotient.lift (fun U : H ≃ₗᵢ[ℂ] H => conjugationLinear hs U) (by
    intro U V h
    rcases h with ⟨c, hc, hUV⟩
    have hV : V = phaseMultiply c hc U := by
      ext x
      exact hUV x
    rw [hV]
    ext x
    exact (conjugationLinear_phaseMultiply hs c hc U x).symm) q

@[simp] theorem projectiveConjugation_mk (hs : HilbertSchmidtIdeal H)
    (U : H ≃ₗᵢ[ℂ] H) (x : hs.Space) :
    projectiveConjugation hs (Quotient.mk (scalarPhaseSetoid (H := H)) U) x =
      conjugationLinear hs U x := rfl

/-- The descended map respects multiplication on representatives. -/
theorem projectiveConjugation_mk_mul_apply (hs : HilbertSchmidtIdeal H)
    (U V : H ≃ₗᵢ[ℂ] H) (x : hs.Space) :
    projectiveConjugation hs
      (projectiveMul (Quotient.mk (scalarPhaseSetoid (H := H)) U)
        (Quotient.mk (scalarPhaseSetoid (H := H)) V)) x =
      projectiveConjugation hs (Quotient.mk (scalarPhaseSetoid (H := H)) U)
        (projectiveConjugation hs (Quotient.mk (scalarPhaseSetoid (H := H)) V) x) := by
  change conjugationLinear hs (U * V) x =
    conjugationLinear hs U (conjugationLinear hs V x)
  rw [LinearIsometryEquiv.mul_def, conjugationLinear_trans hs V U]
  rfl

/-- For arbitrary quotient classes, the descended conjugation map respects the induced binary
operation. This is a multiplication-compatibility law for a quotient set with a well-defined
binary operation; no quotient monoid/group structure or `MulAction` instance is claimed. -/
theorem projectiveConjugation_mul_apply (hs : HilbertSchmidtIdeal H)
    (q r : ProjectiveUnitary (H := H)) (x : hs.Space) :
    projectiveConjugation hs (projectiveMul q r) x =
      projectiveConjugation hs q (projectiveConjugation hs r x) := by
  refine Quotient.inductionOn₂ q r ?_
  intro U V
  exact projectiveConjugation_mk_mul_apply hs U V x

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PhaseQuotient

end
