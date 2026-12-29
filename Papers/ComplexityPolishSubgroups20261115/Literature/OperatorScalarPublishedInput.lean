module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SaintRaymondScalarClassificationProof

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.Literature

universe u

/-- Saint Raymond, Annales de l’Institut Fourier 26 (1976), Corollary 42, p. 241,
on the actual range of an injective operator with a separable real Banach model.
The source statement classifies individual Borel scalar linear forms. It is proved from the
Solecki stages of the operator range. -/
theorem saintRaymondScalarClassification
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [BanachTree.FrechetSpace F]
    [TopologicalSpace.SeparableSpace F]
    (A : E →L[ℝ] F) (hA : Function.Injective A) :
    SaintRaymondCorollary42RangeStatement A hA :=
  saintRaymondCorollary42_proof A hA

end Papers.ComplexityPolishSubgroups20261115.Literature
