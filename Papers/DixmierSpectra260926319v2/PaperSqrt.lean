module

public import Papers.DixmierSpectra260926319v2.Helpers.TraceData

public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2

open SchattenOperators

universe u

/-- Paper-facing form of Lemma `lem:sqrt`: the positive trace-class square-root map
satisfies the Powers--Størmer squared estimate and is continuous into the Hilbert--Schmidt
class. The quoted Powers--Størmer input is used through the separately named source gate in
`Toolkit.Foundations.Operator.Schatten`. -/
theorem paper_lem_sqrt
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] :
    (∀ s t : PositiveSchatten1 H,
      ‖positiveSchatten1Sqrt s - positiveSchatten1Sqrt t‖ ^ 2 ≤
        ‖(s : Schatten1 H) - (t : Schatten1 H)‖) ∧
    Continuous (positiveSchatten1Sqrt (H := H)) := by
  constructor
  · intro s t
    exact positiveSchatten1Sqrt_hölder s t
  · exact continuous_positiveSchatten1Sqrt

end Papers.DixmierSpectra260926319v2

#print axioms Papers.DixmierSpectra260926319v2.paper_lem_sqrt
