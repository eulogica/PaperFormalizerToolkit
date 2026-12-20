module
public import Papers.PedersenFellMooreRanks.Helpers.IndependentIntertwinerEvaluation
public import Papers.PedersenFellMooreRanks.Helpers.FiniteMultiplicityRankBound
public import Papers.PedersenFellMooreRanks.Helpers.IntegratedIntertwiners

/-! # Actual multiplicity bounds integrated operator ranks

Paper-owned checked proof helpers. No literature axiom is introduced.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]
set_option backward.isDefEq.respectTransparency false in
/-- For finite-dimensional unitary representations π and σ, if [π is irreducible](hyp:hπ)
and [the nonnegative integer m is at most the multiplicity of π in σ](hyp:hm), then
[for every group-algebra element a, m times the rank of its integrated operator in π
is at most the rank of its integrated operator in σ](goal). -/
lemma unitaryMultiplicity_mul_integrated_finrank_le
    (π σ : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H] [FiniteDimensional ℂ σ.H]
    (hπ : π.IsIrreducible) (m : ℕ) (hm : (m : ℕ∞) ≤ unitaryMultiplicity π σ)
    (a : GroupAlgebra G) :
    m * Module.finrank ℂ (LinearMap.range ((groupIntegratedRepresentation G π).ρ a).toLinearMap) ≤
      Module.finrank ℂ (LinearMap.range ((groupIntegratedRepresentation G σ).ρ a).toLinearMap) := by
  classical
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : FiniteDimensional ℂ (intertwinerSpace π σ) := intertwinerSpace_finiteDimensional π σ
  have hm' : m ≤ Module.finrank ℂ (intertwinerSpace π σ) := by
    simpa only [unitaryMultiplicity, linearDimension, if_pos (inferInstance :
      FiniteDimensional ℂ (intertwinerSpace π σ)), ENat.natCast_le_natCast] using hm
  obtain ⟨T, hT⟩ := exists_linearIndependent_of_le_finrank hm'
  let U : (Fin m → π.H) →ₗ[ℂ] σ.H :=
    ∑ i : Fin m, (T i).1.toLinearMap.comp (LinearMap.proj i)
  have hUapply (v : Fin m → π.H) : U v = ∑ i, (T i).1 (v i) := by
    simp [U]
  have hU : Function.Injective U := by
    intro v w hvw
    apply unitary_familyEvaluation_injective π σ hπ T hT
    exact (hUapply v).symm.trans (hvw.trans (hUapply w))
  apply multiplicity_mul_finrank_range_le m _ _ U hU
  intro ξ
  simp only [hUapply]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hTi := (Classical.choose_spec (intertwinerSpace_exists π σ) (T i).1).mp (T i).2
  exact (congrArg (fun S : π.H →L[ℂ] σ.H ↦ S (ξ i))
    (integratedForm_intertwines G π σ (T i).1 hTi a)).symm
end Papers.PedersenFellMooreRanks


