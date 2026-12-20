module

public import Toolkit.Foundations.Operator.HilbertWordCoefficientRepresentation

/-!
# Creation by a square-summable letter vector

An arbitrary letter vector creates on the first index of the word sum.
The left coefficient action acts on that vector, also when its support
is infinite.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

variable {I J H : Type*} [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "L2" => HilbertSumL2
local notation "W" => WordHilbertSum I H
local notation "V" => L2 (I × List I) H
local notation "E₀" => wordEmptyEmbedding (I := I) (H := H)
local notation "E₁" => wordNonemptyEmbedding (I := I) (H := H)

/-- Apply scalar insertion in each Hilbert coefficient coordinate and remaining word. -/
def wordVectorInsertion (e : H ≃ₗᵢ[ℂ] L2 J ℂ) (u : L2 I ℂ) :
    W →L[ℂ] L2 (List I) (L2 J (L2 I ℂ)) :=
  let scalarInsertion : ℂ →L[ℂ] L2 I ℂ := (ContinuousLinearMap.id ℂ ℂ).smulRight u
  (l2Amplify (List I) (l2Amplify J scalarInsertion)).comp
    (l2Amplify (List I) e.toLinearIsometry.toContinuousLinearMap)

theorem wordVectorInsertion_apply (e : H ≃ₗᵢ[ℂ] L2 J ℂ) (u : L2 I ℂ)
    (v : W) (w : List I) (j : J) :
    wordVectorInsertion e u v w j = e (v w) j • u := rfl

/-- Left creation by a vector in the scalar letter space. -/
def wordVectorCreation (e : H ≃ₗᵢ[ℂ] L2 J ℂ) (u : L2 I ℂ) : W →L[ℂ] W :=
  (E₁).comp ((wordLeadingCoordinateEquiv (I := I) e).symm.toLinearIsometry.toContinuousLinearMap.comp
    (wordVectorInsertion e u))

@[simp]
theorem wordVectorCreation_apply_nil (e : H ≃ₗᵢ[ℂ] L2 J ℂ) (u : L2 I ℂ) (v : W) :
    wordVectorCreation e u v [] = 0 := by
  simp only [wordVectorCreation, ContinuousLinearMap.comp_apply, wordNonemptyEmbedding_apply_nil]

theorem wordVectorCreation_leadingCoordinates (e : H ≃ₗᵢ[ℂ] L2 J ℂ) (u : L2 I ℂ)
    (v : W) (w : List I) (j : J) :
    wordLeadingCoordinateEquiv e ((E₁).adjoint (wordVectorCreation e u v)) w j =
      e (v w) j • u := by
  let F := wordLeadingCoordinateEquiv (I := I) e
  change F ((E₁).adjoint (E₁ (F.symm (wordVectorInsertion e u v)))) w j = _
  rw [wordNonemptyEmbedding_adjoint_leftInverse, F.apply_symm_apply] <;>
    exact wordVectorInsertion_apply e u v w j

theorem wordVectorCreation_apply_cons (e : H ≃ₗᵢ[ℂ] L2 J ℂ) (u : L2 I ℂ)
    (v : W) (i : I) (w : List I) : wordVectorCreation e u v (i :: w) = u i • v w := by
  apply e.injective
  apply lp.ext
  funext j
  have h := congrArg (fun x : L2 I ℂ => x i) (wordVectorCreation_leadingCoordinates e u v w j)
  simp only [wordLeadingCoordinateEquiv_apply, wordNonemptyEmbedding_adjoint_apply,
    lp.coeFn_smul, Pi.smul_apply] at h
  rw [map_smul]
  simp only [lp.coeFn_smul, Pi.smul_apply]
  change e (wordVectorCreation e u v (i :: w)) j = u i * e (v w) j
  change e (wordVectorCreation e u v (i :: w)) j = e (v w) j * u i at h
  exact h.trans (mul_comm _ _)

@[simp]
theorem wordVectorCreation_single (e : H ≃ₗᵢ[ℂ] L2 J ℂ) (i : I) :
    wordVectorCreation e (lp.single (E := fun _ : I => ℂ) 2 i 1) =
      wordCreation (H := H) i := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext w
  cases w with
  | nil =>
    rw [wordVectorCreation_apply_nil]
    symm
    exact l2Extend_apply_outside (wordPrefix i) v (by
      rintro ⟨z, hz⟩
      exact List.cons_ne_nil i z hz)
  | cons j w =>
    rw [wordVectorCreation_apply_cons]
    by_cases h : j = i
    · subst j
      rw [lp.single_apply_self, one_smul, wordCreation_apply_prefix]
    · rw [lp.single_apply_ne (E := fun _ : I => ℂ) 2 i 1 h, zero_smul,
        wordCreation_apply_other_prefix (Ne.symm h)]


private theorem norm_wordAmplify_le {S K L : Type*}
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    [NormedAddCommGroup L] [NormedSpace ℂ L] (f : K →L[ℂ] L) :
    ‖l2Amplify S f‖ ≤ ‖f‖ :=
  lp.norm_mapCLM_le 2 (fun _ : S => f) (norm_nonneg _) (fun _ => le_rfl)

theorem norm_wordVectorCreation_le (e : H ≃ₗᵢ[ℂ] L2 J ℂ) (u : L2 I ℂ) :
    ‖wordVectorCreation e u‖ ≤ ‖u‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u)
  intro v
  let f : ℂ →L[ℂ] L2 I ℂ := (ContinuousLinearMap.id ℂ ℂ).smulRight u
  let g : W →L[ℂ] L2 (List I) (L2 J ℂ) :=
    l2Amplify (List I) e.toLinearIsometry.toContinuousLinearMap
  let k : L2 (List I) (L2 J ℂ) →L[ℂ] L2 (List I) (L2 J (L2 I ℂ)) :=
    l2Amplify (List I) (l2Amplify J f)
  have hf : ‖f‖ ≤ ‖u‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u)
    intro c
    change ‖c • u‖ ≤ ‖u‖ * ‖c‖
    rw [norm_smul, mul_comm]
  have he : ‖e.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      e.norm_map, one_mul, le_refl]
  have hg : ‖g v‖ ≤ ‖v‖ := by
    have hg' : ‖g‖ ≤ 1 := (norm_wordAmplify_le _).trans he
    simpa only [one_mul] using (g.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hg' (norm_nonneg v))
  have hk : ‖k‖ ≤ ‖u‖ := (norm_wordAmplify_le _).trans ((norm_wordAmplify_le _).trans hf)
  have hnorm : ‖wordVectorCreation e u v‖ = ‖k (g v)‖ := by
    change ‖l2ExtendLinearIsometry (H := H) (nonemptyWordIndex I)
      ((wordLeadingCoordinateEquiv (I := I) e).symm (k (g v)))‖ = ‖k (g v)‖
    rw [LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]
  rw [hnorm]
  exact (k.le_opNorm _).trans (mul_le_mul hk hg (norm_nonneg _) (norm_nonneg _))

/-- Creation is continuous in the letter vector in operator norm. -/
def wordVectorCreationCLM (e : H ≃ₗᵢ[ℂ] L2 J ℂ) : L2 I ℂ →L[ℂ] (W →L[ℂ] W) := by
  let T : L2 I ℂ →ₗ[ℂ] (W →L[ℂ] W) :=
    { toFun := wordVectorCreation e
      map_add' := fun u u' => by
        apply ContinuousLinearMap.ext
        intro v
        apply lp.ext
        funext w
        cases w with
        | nil =>
          simp only [wordVectorCreation_apply_nil, add_apply, lp.coeFn_add, Pi.add_apply, add_zero]
        | cons i w =>
          simp only [wordVectorCreation_apply_cons, add_apply, lp.coeFn_add, Pi.add_apply, add_smul]
      map_smul' := fun c u => by
        apply ContinuousLinearMap.ext
        intro v
        apply lp.ext
        funext w
        cases w with
        | nil =>
          simp only [RingHom.id_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply,
            wordVectorCreation_apply_nil, smul_zero]
        | cons i w =>
          simp only [RingHom.id_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply,
            wordVectorCreation_apply_cons, smul_assoc] }
  exact T.mkContinuous 1 fun u ↦ by
    change ‖wordVectorCreation e u‖ ≤ 1 * ‖u‖
    rw [one_mul]
    exact norm_wordVectorCreation_le e u

@[simp]
theorem wordVectorCreationCLM_apply (e : H ≃ₗᵢ[ℂ] L2 J ℂ) (u : L2 I ℂ) :
    wordVectorCreationCLM e u = wordVectorCreation e u := rfl

/-- Finite truncations of the letter vector converge in operator norm. -/
theorem hasSum_wordVectorCreation (e : H ≃ₗᵢ[ℂ] L2 J ℂ) (u : L2 I ℂ) :
    HasSum (fun i : I => u i • wordCreation (H := H) i) (wordVectorCreation e u) := by
  have h := (wordVectorCreationCLM (I := I) e).hasSum
    (lp.hasSum_single (p := 2) (by norm_num) u)
  have hterm :
      (fun i : I => wordVectorCreationCLM e (lp.single (E := fun _ : I => ℂ) 2 i (u i))) =
        (fun i : I => u i • wordCreation (H := H) i) := by
    funext i
    have hi : lp.single (E := fun _ : I => ℂ) 2 i (u i) =
        u i • lp.single (E := fun _ : I => ℂ) 2 i 1 := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hi, map_smul, wordVectorCreationCLM_apply, wordVectorCreation_single]
  rw [hterm, wordVectorCreationCLM_apply] at h
  exact h

variable {A : Type*} [CStarAlgebra A]

theorem wordCoefficientRepresentation_mul_vectorCreation
    (e : H ≃ₗᵢ[ℂ] L2 J ℂ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (ρ : A →⋆ₐ[ℂ] (L2 I ℂ →L[ℂ] L2 I ℂ)) (a : A) (u : L2 I ℂ) :
    wordCoefficientRepresentation e π ρ a * wordVectorCreation e u =
      wordVectorCreation e (ρ a u) := by
  apply ContinuousLinearMap.ext
  intro v
  let x : W := wordBlockOperator (π a) (wordLeadingRepresentation e ρ a)
    (wordVectorCreation e u v)
  let y : W := wordVectorCreation e (ρ a u) v
  change x = y
  have h₀ : (E₀).adjoint x = (E₀).adjoint y := by
    dsimp only [x, y]
    rw [wordEmptyEmbedding_adjoint_wordBlockOperator]
    simp only [wordEmptyEmbedding_adjoint_apply, wordVectorCreation_apply_nil, map_zero]
  have h₁ : (E₁).adjoint x = (E₁).adjoint y := by
    apply (wordLeadingCoordinateEquiv e).injective
    apply lp.ext
    funext w
    apply lp.ext
    funext j
    dsimp only [x, y]
    simp only [wordNonemptyEmbedding_adjoint_wordBlockOperator, wordLeadingRepresentation_apply,
      wordVectorCreation_leadingCoordinates, map_smul]
  calc
    x = E₀ ((E₀).adjoint x) + E₁ ((E₁).adjoint x) := (word_vacuum_nonempty_decomposition x).symm
    _ = E₀ ((E₀).adjoint y) + E₁ ((E₁).adjoint y) := by rw [h₀, h₁]
    _ = y := word_vacuum_nonempty_decomposition y

#print axioms wordVectorCreationCLM
#print axioms wordVectorCreation_single
#print axioms wordCoefficientRepresentation_mul_vectorCreation

end Toolkit.Foundations.Operator

