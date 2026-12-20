module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.JamesSourceAPI
public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishRangeHomeomorph
public import Papers.ComplexityPolishSubgroups20261115.TPropPi3Local
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

@[expose] public section

noncomputable section

namespace Papers.ComplexityPolishSubgroups20261115.SchauderCoefficients

open Filter Function Set Topology TopologicalSpace BorelHierarchy

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The coefficient set in the manuscript, using successive initial partial sums. -/
def coefficientSpace (b : SchauderBasis ℝ X) : Set (ℕ → ℝ) :=
  {a | ∃ x : X, Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, a i • b i) atTop (𝓝 x)}

/-- The actual coordinate functionals, with the product topology on the sequence space. -/
def coefficientMap (b : SchauderBasis ℝ X) : X →L[ℝ] (ℕ → ℝ) :=
  ContinuousLinearMap.pi b.coord

@[simp] theorem coefficientMap_apply (b : SchauderBasis ℝ X) (x : X) (i : ℕ) :
    coefficientMap b x i = b.coord i x := rfl

theorem coefficientMap_continuous (b : SchauderBasis ℝ X) : Continuous (coefficientMap b) :=
  (coefficientMap b).continuous

theorem coefficientMap_injective (b : SchauderBasis ℝ X) : Injective (coefficientMap b) := by
  intro x y h
  refine tendsto_nhds_unique (b.tendsto_proj x) ((b.tendsto_proj y).congr ?_)
  intro n
  simp only [SchauderBasis.proj_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [show b.coord i y = b.coord i x from congrFun h.symm i]

/-- A convergent basis series has exactly the coordinates of its limit. -/
theorem tendsto_partialSums_iff (b : SchauderBasis ℝ X) (a : ℕ → ℝ) (x : X) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, a i • b i) atTop (𝓝 x) ↔
      a = coefficientMap b x := by
  classical
  constructor
  · intro h
    funext i
    have hCoord :
        Tendsto (fun n : ℕ ↦ b.coord i (∑ j ∈ Finset.range n, a j • b j))
          atTop (𝓝 (b.coord i x)) :=
      (b.coord i).continuous.continuousAt.tendsto.comp h
    have hEventually :
        (fun n : ℕ ↦ b.coord i (∑ j ∈ Finset.range n, a j • b j)) =ᶠ[atTop]
          fun _ ↦ a i := by
      filter_upwards [eventually_gt_atTop i] with n hi
      simp only [map_sum, map_smul, b.ortho, Pi.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji.symm]
      · exact fun hn ↦ (hn (Finset.mem_range.mpr hi)).elim
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hEventually.symm) hCoord
  · rintro rfl
    exact (b.tendsto_proj x).congr fun n ↦ b.proj_apply n x

theorem coefficientSpace_eq_range (b : SchauderBasis ℝ X) :
    coefficientSpace b = range (coefficientMap b) := by
  ext a
  exact exists_congr fun x ↦ (tendsto_partialSums_iff b a x).trans eq_comm

local instance coefficientScalarPolish : PolishSpace (Multiplicative ℝ) :=
  inferInstanceAs (PolishSpace ℝ)
local instance coefficientScalarTopologicalGroup : IsTopologicalGroup (Multiplicative ℝ) where
local instance coefficientSequenceTopologicalGroup : IsTopologicalGroup (ℕ → Multiplicative ℝ) :=
  Pi.topologicalGroup

/-- The coefficient map as a group homomorphism, with additive groups written multiplicatively. -/
def coefficientHom (b : SchauderBasis ℝ X) : Multiplicative X →* (ℕ → Multiplicative ℝ) :=
  { toFun := coefficientMap b
    map_one' := (coefficientMap b).map_zero
    map_mul' := (coefficientMap b).map_add }

theorem coefficientHom_continuous (b : SchauderBasis ℝ X) : Continuous (coefficientHom b) :=
  coefficientMap_continuous b

variable [CompleteSpace X]

/-- The transported Polish group topology is on the coefficient carrier itself. -/
def coefficientPolishSubgroup (b : SchauderBasis ℝ X) :
    PolishSubgroup (ℕ → Multiplicative ℝ) := by
  let : SeparableSpace X := James.separableSpace_of_schauderBasis b
  let : PolishSpace (Multiplicative X) := inferInstanceAs (PolishSpace X)
  exact PolishSubgroup.ofContinuousInjectiveHom (coefficientHom b)
    (coefficientHom_continuous b) (coefficientMap_injective b)

theorem coefficientPolishSubgroup_carrier (b : SchauderBasis ℝ X) :
    (coefficientPolishSubgroup b).subgroup.carrier = coefficientSpace b :=
  (coefficientSpace_eq_range b).symm

def coefficientHomeomorph (b : SchauderBasis ℝ X) :
    @Homeomorph (Multiplicative X) (coefficientPolishSubgroup b).subgroup
      inferInstance (coefficientPolishSubgroup b).topology := by
  let : SeparableSpace X := James.separableSpace_of_schauderBasis b
  let : PolishSpace (Multiplicative X) := inferInstanceAs (PolishSpace X)
  exact PolishSubgroup.rangeHomeomorph (G := ℕ → Multiplicative ℝ)
    (Z := Multiplicative X) (coefficientHom b) (coefficientHom_continuous b)
    (coefficientMap_injective b)

@[simp] theorem coe_coefficientHomeomorph_apply (b : SchauderBasis ℝ X) (x : X) :
    (coefficientHomeomorph b x).val = coefficientMap b x := by
  let : SeparableSpace X := James.separableSpace_of_schauderBasis b
  let : PolishSpace (Multiplicative X) := inferInstanceAs (PolishSpace X)
  exact PolishSubgroup.coe_rangeHomeomorph_apply (G := ℕ → Multiplicative ℝ)
    (Z := Multiplicative X) (coefficientHom b) (coefficientHom_continuous b)
    (coefficientMap_injective b) x

/-- The negative answer to Ding's question for real Schauder coefficient spaces,
by the manuscript's Δ₃ Polish-subgroup result. -/
theorem coefficientSpace_deltaThree_difference (b : SchauderBasis ℝ X)
    (h : IsDelta 3 (coefficientSpace b)) :
    IsDifferencePi (ℕ → ℝ) 2 (coefficientSpace b) ∧
      IsDifferenceSigma 2 (coefficientSpace b) ∧
      ∃ A B : Set (ℕ → ℝ), IsSigma (ℕ → ℝ) 2 A ∧ IsPi (ℕ → ℝ) 2 B ∧
        coefficientSpace b = A ∩ B := by
  let H := coefficientPolishSubgroup b
  have hCarrier : (H.subgroup : Set (ℕ → Multiplicative ℝ)) = coefficientSpace b :=
    coefficientPolishSubgroup_carrier b
  have hPi : IsPi (ℕ → Multiplicative ℝ) 3 (H.subgroup : Set _) := hCarrier.symm ▸ h.2
  have hSigma : IsSigma (ℕ → Multiplicative ℝ) 3 (H.subgroup : Set _) := hCarrier.symm ▸ h.1
  obtain ⟨A, B, hA, hB, hEq⟩ := (prop_pi3_local H hPi).2.2 hSigma
  let A₀ : Set (ℕ → ℝ) := A
  let B₀ : Set (ℕ → ℝ) := B
  have hA₀ : IsSigma (ℕ → ℝ) 2 A₀ := hA
  have hB₀ : IsPi (ℕ → ℝ) 2 B₀ := hB
  have hDecomp : coefficientSpace b = A₀ ∩ B₀ := hCarrier.symm.trans hEq
  have hDiff : IsDifferencePi (ℕ → ℝ) 2 (coefficientSpace b) := by
    refine ⟨B₀, A₀ᶜ, hB₀, ?_, ?_⟩
    · simpa only [IsPi, compl_compl] using hA₀
    · simpa only [Set.sdiff_eq, compl_compl, inter_comm] using hDecomp
  exact ⟨hDiff, isDifferencePi_iff_isDifferenceSigma.mp hDiff, A₀, B₀, hA₀, hB₀, hDecomp⟩

end Papers.ComplexityPolishSubgroups20261115.SchauderCoefficients
