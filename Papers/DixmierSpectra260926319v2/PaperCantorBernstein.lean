module

public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

public section

namespace Papers.DixmierSpectra260926319v2

/-- The first, measurable-space clause of Lemma `lem:cb`: measurable embeddings in both
 directions induce a measurable equivalence. This does not assert the separate classwise-Borel
 lift conclusion from the paper. -/
noncomputable def paper_lem_cb_measurable_clause
    {Q R : Type*} [MeasurableSpace Q] [MeasurableSpace R]
    {f : Q → R} {g : R → Q}
    (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g) : Q ≃ᵐ R :=
  MeasurableEmbedding.schroederBernstein hf hg

end Papers.DixmierSpectra260926319v2

#print axioms Papers.DixmierSpectra260926319v2.paper_lem_cb_measurable_clause
