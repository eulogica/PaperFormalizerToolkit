module
public import Toolkit.Foundations.Operator.Schatten

/-!
Compatibility exports for the Dixmier-spectra paper. The source-backed declarations live once
in Toolkit.Foundations.Operator.Schatten; this module adds no source axioms.
-/

public section

namespace Papers.DixmierSpectra260926319v2.SchattenOperators

export Toolkit.Foundations.Operator.Schatten
  (BoundedOperator IsHilbertSchmidt IsFiniteRank HilbertSchmidtIdeal IsTraceClass
   TraceClassIdeal TraceDuality palmer_theorem_9_1_32 palmer_theorem_9_1_35
   hsData Schatten2 traceData Schatten1 palmer_theorem_9_1_39 powers_stormer_lemma_4_1
   powers_stormer_positive_trace_class powers_stormer_schatten1_of_order
   powers_stormer_schatten1 PositiveSchatten1 positiveSchatten1Sqrt
   positiveSchatten1Sqrt_hölder continuous_positiveSchatten1Sqrt)

end Papers.DixmierSpectra260926319v2.SchattenOperators

end