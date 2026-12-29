module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Toolkit.Foundations.Operator.RightHilbertModuleCompactSpan
public import Toolkit.Foundations.Operator.WordScalarColumn

/-!
# Compact operators in the left action on the standard columns

Let ρ be a faithful representation of a unital C*-algebra A on ℓ²(I). It defines a left action of A
on the right Hilbert module of the columns with entries in A. If the left multiplication by a is a
compact operator of this Hilbert module, then ρ(a) is a compact operator of ℓ²(I). In particular,
only a = 0 acts by a compact operator of the module when the image of ρ contains no compact operator
except 0. (A. Kumjian, *On certain Cuntz–Pimsner algebras*, Pacific J. Math. 217 (2004), Proposition
2.1.)

The proof uses the Fock space of ρ. The vectors of length one in this space with a fixed unit vector
in the last place form a copy of ℓ²(I). The compression of a rank-one operator of the module to this
copy is a compact operator, and the compression of the left multiplication by a is ρ(a).
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

section Abstract

variable {E L W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- Let the operators [R x y](hyp:R) on a normed space E satisfy [M (R x y (V u)) Ω = M x (M y)* J
u] (hyp:h1), where [all operators (M y)* J are compact](hyp:h2). Then [the compression u ↦ J* M(T(V
u)) Ω of every operator T in the closed span of the operators R x y is compact](goal). -/
lemma isCompactOperator_compression_of_mem_closure (R : E → E → (E →L[ℂ] E))
    (M : E →L[ℂ] (W →L[ℂ] W)) (V : L →L[ℂ] E) (J : L →L[ℂ] W) (Ω : W)
    (h1 : ∀ x y u, M (R x y (V u)) Ω = M x (star (M y) (J u)))
    (h2 : ∀ y, IsCompactOperator (star (M y) ∘L J)) {T : E →L[ℂ] E}
    (hT : T ∈ (Submodule.span ℂ (Set.range fun p : E × E ↦ R p.1 p.2)).topologicalClosure) :
    IsCompactOperator
      (J.adjoint ∘L (ContinuousLinearMap.apply ℂ W Ω ∘L M) ∘L (T ∘L V) : L →L[ℂ] L) := by
  let N : E →L[ℂ] L := J.adjoint ∘L (ContinuousLinearMap.apply ℂ W Ω ∘L M)
  let S : (E →L[ℂ] E) →L[ℂ] (L →L[ℂ] L) :=
    (ContinuousLinearMap.compL ℂ L E L N) ∘L ((ContinuousLinearMap.compL ℂ L E E).flip V)
  let C : Submodule ℂ (E →L[ℂ] E) :=
    (compactOperator (RingHom.id ℂ) L L).comap S.toLinearMap
  have hC : IsClosed (C : Set (E →L[ℂ] E)) :=
    (isClosed_setOfPred_isCompactOperator (𝕜₁ := ℂ) (𝕜₂ := ℂ) (σ₁₂ := RingHom.id ℂ)
      (M₁ := L) (M₂ := L)).preimage S.continuous
  have hle : (Submodule.span ℂ (Set.range fun p : E × E ↦ R p.1 p.2)).topologicalClosure ≤ C := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hC
    rintro _ ⟨⟨x, y⟩, rfl⟩
    have h3 : S (R x y) = (J.adjoint ∘L M x) ∘L (star (M y) ∘L J) := by
      ext1 u
      change J.adjoint (M (R x y (V u)) Ω) = J.adjoint (M x (star (M y) (J u)))
      rw [h1]
    change IsCompactOperator (S (R x y))
    rw [h3]
    exact (h2 y).clm_comp (J.adjoint ∘L M x)
  exact hle hT

end Abstract

universe u i

variable {I : Type i} {A : Type u} [DecidableEq I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

local notation "L" => HilbertSumL2 I ℂ
local notation "E" => CStarStandardColumn I A
local notation "W" => WordHilbertSum I (HilbertSumL2 I ℂ)
local notation "ι" => LinearIsometryEquiv.refl ℂ (HilbertSumL2 I ℂ)

/-- Creation applied to a fixed vector of the Fock space. -/
def wordVectorCreationAt (Ω : WordHilbertSum I (HilbertSumL2 I ℂ)) :
    HilbertSumL2 I ℂ →L[ℂ] WordHilbertSum I (HilbertSumL2 I ℂ) :=
  ContinuousLinearMap.apply ℂ (WordHilbertSum I (HilbertSumL2 I ℂ)) Ω ∘L wordVectorCreationCLM ι

set_option maxHeartbeats 1000000 in
/-- [Creation at a unit vector is an isometry](goal), in the form that its adjoint is a left
inverse. -/
lemma adjoint_wordVectorCreationAt_apply {Ω : WordHilbertSum I (HilbertSumL2 I ℂ)} (hΩ : ‖Ω‖ = 1)
    (u : HilbertSumL2 I ℂ) :
    (wordVectorCreationAt Ω).adjoint (wordVectorCreationAt Ω u) = u := by
  refine ext_inner_left ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h1 : HasSum (fun j : I ↦ u j • wordCreation (H := L) j Ω) (wordVectorCreationAt Ω u) :=
    (ContinuousLinearMap.apply ℂ W Ω).hasSum (hasSum_wordVectorCreation ι u)
  have h2 := (innerSL ℂ (wordVectorCreationAt Ω v)).hasSum h1
  have h3 := lp.hasSum_inner (𝕜 := ℂ) v u
  refine h2.unique (h3.congr_fun fun j ↦ ?_)
  change inner ℂ (wordVectorCreation ι v Ω) (u j • wordCreation (H := L) j Ω) = inner ℂ (v j) (u j)
  rw [inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left,
    wordCreation_adjoint_wordVectorCreation, inner_smul_left, inner_self_eq_norm_sq_to_K, hΩ]
  simp [mul_comm]

set_option maxHeartbeats 2000000 in
/-- **Compact operators in the left action**: let ρ be [a faithful representation](hyp:hρ) of a
unital C*-algebra on ℓ²(I) with I nonempty. If [the left multiplication by a on the standard columns
is a compact operator of the Hilbert module](hyp:ha), then [ρ(a) is a compact operator](goal). -/
theorem isCompactOperator_of_leftAction_mem_compactSpan [Nonempty I]
    (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 I ℂ →L[ℂ] HilbertSumL2 I ℂ)) (hρ : Function.Injective ρ) {a : A}
    (ha : wordColumnLeftAction ρ hρ a ∈ rightHilbertModuleCompactSpan (A := A)) :
    IsCompactOperator (ρ a) := by
  let M : E →L[ℂ] (W →L[ℂ] W) := wordFaithfulRow (I := I) ρ
  let C : A →⋆ₐ[ℂ] (W →L[ℂ] W) := wordFaithfulCoefficient (I := I) ρ
  -- A unit vector of the vacuum space.
  obtain ⟨k₀⟩ := ‹Nonempty I›
  let Ω : W := lp.single 2 [] (lp.single 2 k₀ (1 : ℂ))
  have hΩ : ‖Ω‖ = 1 := by
    rw [lp.norm_single (by norm_num), lp.norm_single (by norm_num), norm_one]
  -- The columns with scalar entries.
  let V : L →L[ℂ] E := (wordScalarColumn ρ hρ).mkContinuous 1 fun u ↦ by
    rw [one_mul]
    exact norm_wordScalarColumn_le ρ hρ u
  have hV (u : L) : M (V u) = wordVectorCreation ι u := wordFaithfulRow_scalarColumn ρ hρ u
  have hrow (x y : E) (u : L) : M (rightHilbertModuleRankOne (A := A) x y (V u)) Ω =
      M x (star (M y) (wordVectorCreationAt Ω u)) := by
    have h1 : M (rightHilbertModuleRankOne (A := A) x y (V u)) =
        M x * (star (M y) * wordVectorCreation ι u) := by
      rw [rightHilbertModuleRankOne_apply, ← hV]
      have h2 := wordToeplitzCompletedRow_right (wordFaithfulCoefficient (I := I) ρ) x
        (inner Aᵐᵒᵖ y (V u)).unop
      have h3 := wordToeplitzCompletedRow_inner (wordFaithfulCoefficient (I := I) ρ) y (V u)
      exact h2.trans (congrArg (M x * ·) h3.symm)
    rw [h1]
    rfl
  have hcomp (y : E) : IsCompactOperator (star (M y) ∘L wordVectorCreationAt Ω) := by
    have hcl : IsClosed {y : E | IsCompactOperator (star (M y) ∘L wordVectorCreationAt Ω)} := by
      have hcont : Continuous fun y : E ↦ star (M y) ∘L wordVectorCreationAt Ω :=
        (M.continuous.star).clm_comp continuous_const
      exact (isClosed_setOfPred_isCompactOperator (𝕜₁ := ℂ) (𝕜₂ := ℂ) (σ₁₂ := RingHom.id ℂ)
        (M₁ := L) (M₂ := W)).preimage hcont
    refine UniformSpace.Completion.induction_on y hcl fun x ↦ ?_
    rw [finiteColumn_coe_sum_wordToeplitzColumn, map_sum, star_sum,
      ContinuousLinearMap.finsetSum_comp]
    refine Submodule.sum_mem (compactOperator (RingHom.id ℂ) L W) fun k _ ↦ ?_
    generalize (WithCStarModule.equiv Aᵐᵒᵖ (I →₀ Aᵐᵒᵖ) x k).unop = b
    have h1 : star (M (wordToeplitzColumn k b)) ∘L wordVectorCreationAt Ω =
        (ContinuousLinearMap.toSpanSingleton ℂ (star (C b) Ω)) ∘L
          lp.evalCLM ℂ (fun _ : I ↦ ℂ) 2 k := by
      ext1 u
      have h2 : M (wordToeplitzColumn k b) = wordCreation k * C b :=
        wordToeplitzCompletedRow_column _ k b
      rw [h2, star_mul]
      change star (C b) ((wordCreation k).adjoint (wordVectorCreation ι u Ω)) = u k • star (C b) Ω
      rw [wordCreation_adjoint_wordVectorCreation, map_smul]
    change IsCompactOperator (star (M (wordToeplitzColumn k b)) ∘L wordVectorCreationAt Ω)
    rw [h1]
    exact (isCompactOperator_of_locallyCompactSpace_dom
      (lp.evalCLM ℂ (fun _ : I ↦ ℂ) 2 k : L →L[ℂ] ℂ)).clm_comp
        (ContinuousLinearMap.toSpanSingleton ℂ (star (C b) Ω))
  have h := isCompactOperator_compression_of_mem_closure
    (fun x y ↦ rightHilbertModuleRankOne (A := A) x y) M V (wordVectorCreationAt Ω) Ω hrow hcomp ha
  have heq : ρ a = (wordVectorCreationAt Ω).adjoint ∘L (ContinuousLinearMap.apply ℂ W Ω ∘L M) ∘L
      (wordColumnLeftAction ρ hρ a ∘L V) := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    have h1 : M (wordColumnLeftAction ρ hρ a (V u)) = wordVectorCreation ι (ρ a u) :=
      (congrArg M (wordColumnLeftAction_scalarColumn ρ hρ a u)).trans (hV _)
    change ρ a u = (wordVectorCreationAt Ω).adjoint (M (wordColumnLeftAction ρ hρ a (V u)) Ω)
    rw [h1]
    exact (adjoint_wordVectorCreationAt_apply hΩ (ρ a u)).symm
  rw [heq]
  exact h

end Toolkit.Foundations.Operator
