module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CompactBidualFactor
public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetStrongBidualEmbedding
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorExtensionDomain
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorExtensionQuotient
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BidualImages

open Function Set Topology

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F] [BanachTree.FrechetSpace F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The kernel of the restricted model map on the literal preimage `Z`. -/
noncomputable def operatorExtensionKernel (r : E →L[ℝ] F) :
    Submodule ℝ (operatorExtensionDomain r (canonicalStrongBidual F)) :=
  (operatorExtensionRestricted r (canonicalStrongBidual F)
    isClosedEmbedding_canonicalStrongBidual.isEmbedding).ker

theorem operatorExtensionKernel_eq_comap (r : E →L[ℝ] F) :
    operatorExtensionKernel r =
      (strongBidualAdjoint r).ker.comap (operatorExtensionDomain r (canonicalStrongBidual F)).subtype :=
  operatorExtensionRestricted_ker r (canonicalStrongBidual F)
    isClosedEmbedding_canonicalStrongBidual.isEmbedding

instance isClosed_operatorExtensionKernel (r : E →L[ℝ] F) :
    IsClosed (operatorExtensionKernel r : Set (operatorExtensionDomain r (canonicalStrongBidual F))) :=
  (operatorExtensionRestricted r (canonicalStrongBidual F)
    isClosedEmbedding_canonicalStrongBidual.isEmbedding).isClosed_ker

/-- The manuscript's norm quotient `Z/K`, on the original canonical preimage. -/
abbrev OperatorExtensionQuotient (r : E →L[ℝ] F) :=
  operatorExtensionDomain r (canonicalStrongBidual F) ⧸ operatorExtensionKernel r

noncomputable instance normedAddCommGroup_operatorExtensionQuotient (r : E →L[ℝ] F) :
    NormedAddCommGroup (OperatorExtensionQuotient r) :=
  Submodule.Quotient.normedAddCommGroup (operatorExtensionKernel r)

noncomputable instance normedSpace_operatorExtensionQuotient (r : E →L[ℝ] F) :
    NormedSpace ℝ (OperatorExtensionQuotient r) :=
  Submodule.Quotient.normedSpace (operatorExtensionKernel r) ℝ

instance completeSpace_operatorExtensionQuotient (r : E →L[ℝ] F) :
    CompleteSpace (OperatorExtensionQuotient r) := by
  let : CompleteSpace (operatorExtensionDomain r (canonicalStrongBidual F)) :=
    (isClosed_operatorExtensionDomain r (canonicalStrongBidual F)
      isClosedEmbedding_canonicalStrongBidual.isClosed_range).completeSpace_coe
  change CompleteSpace (_ ⧸ operatorExtensionKernel r)
  infer_instance

/-- The model map induced by the second adjoint on the quotient. -/
noncomputable def operatorExtensionModelMap (r : E →L[ℝ] F) : OperatorExtensionQuotient r →L[ℝ] F :=
  (operatorExtensionKernel r).liftQL
    (operatorExtensionRestricted r (canonicalStrongBidual F)
      isClosedEmbedding_canonicalStrongBidual.isEmbedding) le_rfl

/-- Canonical evaluation followed by the actual quotient projection. -/
noncomputable def operatorExtensionInclusion (r : E →L[ℝ] F) : E →L[ℝ] OperatorExtensionQuotient r :=
  (operatorExtensionKernel r).mkQL.comp
    (operatorExtensionDomainInclusion r (canonicalStrongBidual F) canonicalStrongBidual_apply)

/-- The extended operator into the original target. -/
noncomputable def operatorExtensionMap (r : E →L[ℝ] F) (v : F →L[ℝ] Y) :
    OperatorExtensionQuotient r →L[ℝ] Y :=
  v.comp (operatorExtensionModelMap r)

@[simp] theorem operatorExtensionModelMap_mkQL (r : E →L[ℝ] F)
    (z : operatorExtensionDomain r (canonicalStrongBidual F)) :
    operatorExtensionModelMap r ((operatorExtensionKernel r).mkQL z) =
      operatorExtensionRestricted r (canonicalStrongBidual F)
        isClosedEmbedding_canonicalStrongBidual.isEmbedding z := rfl

theorem injective_operatorExtensionModelMap (r : E →L[ℝ] F) :
    Injective (operatorExtensionModelMap r) := by
  let g := operatorExtensionRestricted r (canonicalStrongBidual F)
    isClosedEmbedding_canonicalStrongBidual.isEmbedding
  apply LinearMap.ker_eq_bot.mp
  change ((operatorExtensionKernel r).liftQ g.toLinearMap le_rfl).ker = ⊥
  exact (operatorExtensionKernel r).ker_liftQ_eq_bot' g.toLinearMap rfl

theorem range_operatorExtensionModelMap (r : E →L[ℝ] F) :
    Set.range (operatorExtensionModelMap r) = (canonicalStrongBidual F) ⁻¹' Set.range (strongBidualAdjoint r) := by
  let g := operatorExtensionRestricted r (canonicalStrongBidual F)
    isClosedEmbedding_canonicalStrongBidual.isEmbedding
  have hRange : Set.range (operatorExtensionModelMap r) = Set.range g := by
    change (((operatorExtensionKernel r).liftQ g.toLinearMap le_rfl).range : Set F) = (g.range : Set F)
    exact congrArg (fun K : Submodule ℝ F ↦ (K : Set F))
      ((operatorExtensionKernel r).range_liftQ g.toLinearMap le_rfl)
  exact hRange.trans (range_operatorExtensionRestricted r (canonicalStrongBidual F)
    isClosedEmbedding_canonicalStrongBidual.isEmbedding)

theorem operatorExtensionModelMap_comp_inclusion (r : E →L[ℝ] F) :
    (operatorExtensionModelMap r).comp (operatorExtensionInclusion r) = r := by
  let e := canonicalStrongBidual F
  let he := isClosedEmbedding_canonicalStrongBidual (N := F)
  apply ContinuousLinearMap.ext
  intro x
  apply he.injective
  change e (operatorExtensionModelMap r
    ((operatorExtensionKernel r).mkQL (operatorExtensionDomainInclusion r e canonicalStrongBidual_apply x))) =
    e (r x)
  rw [operatorExtensionModelMap_mkQL, eval_operatorExtensionRestricted, coe_operatorExtensionDomainInclusion]
  exact strongBidualAdjoint_inclusion_eq_evaluation r e canonicalStrongBidual_apply x

theorem injective_operatorExtensionInclusion (r : E →L[ℝ] F) (hr : Injective r) :
    Injective (operatorExtensionInclusion r) := by
  intro x y hxy
  apply hr
  have hEq := congrArg (operatorExtensionModelMap r) hxy
  change ((operatorExtensionModelMap r).comp (operatorExtensionInclusion r)) x =
    ((operatorExtensionModelMap r).comp (operatorExtensionInclusion r)) y at hEq
  simpa only [operatorExtensionModelMap_comp_inclusion] using hEq

set_option maxHeartbeats 900000 in
theorem isClosed_range_operatorExtensionInclusion (r : E →L[ℝ] F)
    (hW : IsClosed (((NormedSpace.inclusionInDoubleDual ℝ E).range ⊔
      (strongBidualAdjoint r).ker : Submodule ℝ (StrongBidual E)) : Set (StrongBidual E))) :
    IsClosed (Set.range (operatorExtensionInclusion r)) := by
  let Z := operatorExtensionDomain r (canonicalStrongBidual F)
  let j := operatorExtensionDomainInclusion r (canonicalStrongBidual F) canonicalStrongBidual_apply
  have hj : Z.subtypeL.comp j = NormedSpace.inclusionInDoubleDual ℝ E := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  let C (P : Submodule ℝ Z) : Prop := IsClosed (Set.range (P.mkQL.comp j))
  change C (operatorExtensionKernel r)
  rw [operatorExtensionKernel_eq_comap]
  apply isClosed_range_quotient_inclusion_of_closed_sum Z (strongBidualAdjoint r).ker j
  rwa [hj]

theorem isClosedEmbedding_operatorExtensionInclusion [CompleteSpace E]
    (r : E →L[ℝ] F) (hr : Injective r)
    (hW : IsClosed (((NormedSpace.inclusionInDoubleDual ℝ E).range ⊔
      (strongBidualAdjoint r).ker : Submodule ℝ (StrongBidual E)) : Set (StrongBidual E))) :
    IsClosedEmbedding (operatorExtensionInclusion r) := by
  let i := operatorExtensionInclusion r
  have hi := injective_operatorExtensionInclusion r hr
  have hc := isClosed_range_operatorExtensionInclusion r hW
  let e := ContinuousLinearMap.equivRange (𝕜 := ℝ) (𝕜' := ℝ) (E := E)
    (F := OperatorExtensionQuotient r) (f := i) hi hc
  exact ⟨IsEmbedding.subtypeVal.comp e.toHomeomorph.isEmbedding, hc⟩

theorem operatorExtensionMap_comp_inclusion (r : E →L[ℝ] F) (v : F →L[ℝ] Y) :
    (operatorExtensionMap r v).comp (operatorExtensionInclusion r) = v.comp r := by
  rw [operatorExtensionMap, ContinuousLinearMap.comp_assoc, operatorExtensionModelMap_comp_inclusion]

theorem injective_operatorExtensionMap (r : E →L[ℝ] F) (v : F →L[ℝ] Y) (hv : Injective v) :
    Injective (operatorExtensionMap r v) :=
  hv.comp (injective_operatorExtensionModelMap r)

/-- Evaluating the extended operator on a quotient representative gives the original
second adjoint, in the actual bidual of the target. -/
theorem eval_operatorExtensionMap_mkQL (r : E →L[ℝ] F) (v : F →L[ℝ] Y)
    (z : operatorExtensionDomain r (canonicalStrongBidual F)) :
    NormedSpace.inclusionInDoubleDual ℝ Y (operatorExtensionMap r v ((operatorExtensionKernel r).mkQL z)) =
      strongBidualAdjoint (v.comp r) (z : StrongBidual E) := by
  apply DFunLike.ext
  intro φ
  change φ (v (operatorExtensionModelMap r ((operatorExtensionKernel r).mkQL z))) =
    (z : StrongBidual E) (φ.comp (v.comp r))
  rw [operatorExtensionModelMap_mkQL]
  exact congrArg (fun w : StrongBidual F ↦ w (φ.comp v))
    (eval_operatorExtensionRestricted r (canonicalStrongBidual F)
      isClosedEmbedding_canonicalStrongBidual.isEmbedding z)

theorem range_operatorExtensionMap (r : E →L[ℝ] F) (v : F →L[ℝ] Y) :
    Set.range (operatorExtensionMap r v) = v '' ((canonicalStrongBidual F) ⁻¹' Set.range (strongBidualAdjoint r)) := by
  rw [← range_operatorExtensionModelMap r]
  change Set.range ((v : F → Y) ∘ (operatorExtensionModelMap r : OperatorExtensionQuotient r → F)) = _
  exact Set.range_comp _ _

set_option maxHeartbeats 900000 in
theorem isCompactOperator_operatorExtensionMap (r : E →L[ℝ] F) (v : F →L[ℝ] Y)
    (hT : IsCompactOperator (v.comp r)) : IsCompactOperator (operatorExtensionMap r v) := by
  obtain ⟨U, hU, hEval, _⟩ := exists_compact_strongBidualFactor (v.comp r) hT
  let Z := operatorExtensionDomain r (canonicalStrongBidual F)
  let P := operatorExtensionKernel r
  have hComp : (operatorExtensionMap r v).comp P.mkQL = U.comp Z.subtypeL := by
    apply ContinuousLinearMap.ext
    intro z
    apply (NormedSpace.inclusionInDoubleDualLi (E := Y) ℝ).injective
    change NormedSpace.inclusionInDoubleDual ℝ Y (operatorExtensionMap r v (P.mkQL z)) =
      (NormedSpace.inclusionInDoubleDual ℝ Y).comp U (z : StrongBidual E)
    rw [hEval]
    exact eval_operatorExtensionMap_mkQL r v z
  apply isCompactOperator_of_isCompactOperator_comp_mkQL P
  rw [hComp]
  exact hU.comp_clm Z.subtypeL

end Papers.ComplexityPolishSubgroups20261115.BidualImages
