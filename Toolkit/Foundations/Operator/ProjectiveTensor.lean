module

public import Mathlib.Analysis.Normed.Module.PiTensorProduct.ProjectiveSeminorm
public import Mathlib.Analysis.Normed.Group.SemiNormedGrp.Completion
public import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Completed projective tensor products

Mathlib equips the algebraic finite-family tensor product with its projective seminorm.
This module packages its Hausdorff completion and lifts factorwise continuous linear maps.
The C*-algebra multiplication map and bimodule actions required by the Dixmier certificate
remain to be added after this generic layer is checked.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator.ProjectiveTensor

universe u v w

/-- The algebraic tensor product with Mathlib's projective seminorm. -/
abbrev AlgebraicProjectiveTensor
    {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (E : ι → Type w) [∀ i, SeminormedAddCommGroup (E i)]
    [∀ i, NormedSpace 𝕜 (E i)] :=
  ⨂[𝕜] i, E i

/-- The Hausdorff completion of the algebraic tensor product with its projective seminorm. -/
abbrev CompletedProjectiveTensor
    {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (E : ι → Type w) [∀ i, SeminormedAddCommGroup (E i)]
    [∀ i, NormedSpace 𝕜 (E i)] :=
  Completion (AlgebraicProjectiveTensor E)

/-- A family of bounded maps on tensor factors induces a bounded map of completed
projective tensor products. -/
noncomputable def mapCompletion
    {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    {E E' : ι → Type w}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [∀ i, SeminormedAddCommGroup (E' i)] [∀ i, NormedSpace 𝕜 (E' i)]
    (f : ∀ i, E i →L[𝕜] E' i) :
    CompletedProjectiveTensor E →L[𝕜] CompletedProjectiveTensor E' :=
  (PiTensorProduct.mapL f).completion

/-- A continuous multilinear map out of the factors induces a continuous linear map from
the completed projective tensor product into the completion of its codomain. -/
noncomputable def liftCompletion
    {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    {E : ι → Type w}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : ContinuousMultilinearMap 𝕜 E F) :
    CompletedProjectiveTensor E →L[𝕜] Completion F :=
  (PiTensorProduct.liftEquiv 𝕜 E F f).completion

end Toolkit.Foundations.Operator.ProjectiveTensor

end

