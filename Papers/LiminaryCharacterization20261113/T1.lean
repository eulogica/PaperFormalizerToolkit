module

public import Papers.LiminaryCharacterization20261113.T5

/-! # The introductory liminary characterization -/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

-- @env: S2
variable {A : Type u} [NonUnitalCStarAlgebra A]

-- @node: thm:intro-ccr
/-- Assume [the C*-algebra is separable](hyp:hSep) and [it is separable and of type I](hyp:hA). Then
[the algebra is liminary if and only if its Fell rank is a countable ordinal](goal). -/
theorem intro_ccr (hSep : Separability A)
    (hA : IntroCcrTypeI A) :
    IsLiminary A ↔ ∃ γ < omegaOne, fellRank hA.2 = (γ : WithTop Ordinal.{u + 1}) := by
  have hccr := (ccr_iff hSep hA).out 0 2
  constructor
  · intro hlim
    obtain ⟨γ, hγ, hlt⟩ := WithTop.lt_iff_exists_coe.mp (hccr.mp hlim)
    exact ⟨γ, WithTop.coe_lt_coe.mp hlt, hγ⟩
  · rintro ⟨γ, hcount, hrank⟩
    apply hccr.mpr
    rw [hrank]
    exact WithTop.coe_lt_coe.mpr hcount

end Papers.LiminaryCharacterization20261113
