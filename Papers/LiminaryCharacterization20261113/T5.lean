module

public import Papers.LiminaryCharacterization20261113.Helpers.FellRankBounds
public import Papers.LiminaryCharacterization20261113.Helpers.CompactCutoffLocalSections
public import Mathlib.Data.List.TFAE

/-! # The liminary characterization by local sections and countable Fell rank -/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

-- @env: S2
variable {A : Type u} [NonUnitalCStarAlgebra A]

-- @node: thm:ccr
/-- If [the algebra is separable](hyp:hSep), [its representations are nondegenerate](hyp:hRep),
[it is separable and type I](hyp:hA), and [the Archbold–Somerset trace estimate
holds](hyp:h_trace_of_gate), then [the following are equivalent: the algebra is liminary,
each spectrum point admits a local section, and its Fell rank is less than the first
uncountable ordinal](goal). -/
theorem ccr_iff (hSep : Separability A) (hRep : RepresentationsNondegenerate A)
    (hA : CcrDomain A) (h_trace_of_gate : ArchboldSomersetTraceEstimate.{u, u + 1}) :
    List.TFAE [IsLiminary A, ∀ t : Spectrum A, ∃ U a, LocalSection A t U a,
      fellRank hA.2 < (omegaOne : WithTop Ordinal.{u + 1})] := by
  tfae_have 1 → 2 := by
    intro hLim t
    exact localSections_of_limininary hA.2 hLim t
  tfae_have 2 → 1 := fun hs ↦
    localSections_isLiminary hSep hRep hA.2 hs h_trace_of_gate
  tfae_have 2 ↔ 3 :=
    localSections_iff_fellRank_countable hSep hRep hA.2 h_trace_of_gate
  tfae_finish

end Papers.LiminaryCharacterization20261113
