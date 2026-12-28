module
public import Papers.PedersenFellMooreRanks.Helpers.IrreducibleDilation
public import Papers.PedersenFellMooreRanks.Helpers.FullGroupCStarAnalyticClaims

/-!
# *-homomorphisms prescribed on a family of representations

A C*-algebra is determined in norm by its irreducible representations, and a group C*-algebra by
the unitary representations of the group. A *-homomorphism into such an algebra can therefore be
prescribed through its compositions with the representations: it is enough to solve the
corresponding equations on a dense set.
-/

@[expose] public section

universe u v w x

namespace Papers.PedersenFellMooreRanks

open Filter Topology Set
open scoped InnerProductSpace CStarAlgebra

/-- [Every element of a C*-algebra](hyp:b) [attains its norm in some irreducible
representation](goal), when [the element is not zero](hyp:hb). -/
theorem exists_irreducible_norm_eq {B : Type u} [NonUnitalCStarAlgebra B] {b : B} (hb : b ≠ 0) :
    ∃ π : IrreducibleHilbertRepresentation.{u, u} B, ‖π.1.ρ b‖ = ‖b‖ := by
  have h1 : Metric.infDist b ((⊥ : TwoSidedIdeal B) : Set B) = ‖b‖ := by
    have h2 : ((⊥ : TwoSidedIdeal B) : Set B) = {0} := by
      ext x
      exact TwoSidedIdeal.mem_bot B
    rw [h2, Metric.infDist_singleton, dist_zero_right]
  obtain ⟨Φ, hΦ, -, h3⟩ := Toolkit.Tricks.Analysis.Normed.exists_isPureState_eq_infDist_sq
    (⊥ : TwoSidedIdeal B) b (by rw [h1]; exact norm_pos_iff.mpr hb)
  obtain ⟨π, ξ, h6, hξ⟩ := exists_irreducible_of_pureState hΦ
  refine ⟨π, le_antisymm (NonUnitalStarAlgHom.norm_apply_le π.1.ρ b) ?_⟩
  have h4 : ‖π.1.ρ b ξ‖ ^ 2 = ‖b‖ ^ 2 := by
    have h5 := hξ (star b * b)
    rw [h3, h1, map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K] at h5
    exact Complex.ofReal_injective (by push_cast; exact h5)
  have h5 : ‖π.1.ρ b ξ‖ = ‖b‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h4
  calc ‖b‖ = ‖π.1.ρ b ξ‖ := h5.symm
    _ ≤ ‖π.1.ρ b‖ * ‖ξ‖ := (π.1.ρ b).le_opNorm ξ
    _ ≤ ‖π.1.ρ b‖ := mul_le_of_le_one_right (norm_nonneg _) h6

/-- Let [(πᵢ) be a family of *-homomorphisms on a C*-algebra B that determines the norm of
B](hyp:hπ), and [(σᵢ) a family of *-homomorphisms on a C*-algebra A with the same
targets](hyp:σ). [If for all a in a dense set there is b in B with πᵢ(b) = σᵢ(a) for all
i](hyp:hD,h), then [some *-homomorphism J from A to B satisfies πᵢ ∘ J = σᵢ for all i](goal). -/
theorem exists_starHom_of_family {A : Type v} [NonUnitalCStarAlgebra A] {B : Type u}
    [NonUnitalCStarAlgebra B] {I : Type w} {K : I → Type x} [∀ i, NonUnitalCStarAlgebra (K i)]
    (π : ∀ i, B →⋆ₙₐ[ℂ] K i) (σ : ∀ i, A →⋆ₙₐ[ℂ] K i)
    (hπ : ∀ (b : B) (C : ℝ), 0 ≤ C → (∀ i, ‖π i b‖ ≤ C) → ‖b‖ ≤ C) {D : Set A} (hD : Dense D)
    (h : ∀ a ∈ D, ∃ b, ∀ i, π i b = σ i a) :
    ∃ J : A →⋆ₙₐ[ℂ] B, ∀ i a, π i (J a) = σ i a := by
  have huniq {b c : B} (hbc : ∀ i, π i b = π i c) : b = c := by
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    exact hπ _ 0 le_rfl fun i ↦ by rw [map_sub, hbc, sub_self, norm_zero]
  have hex (a : A) : ∃ b, ∀ i, π i b = σ i a := by
    obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp (hD a)
    choose t ht using fun n ↦ h (s n) (hs n)
    have h1 : CauchySeq t := by
      refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε / 2) (by positivity)
      refine ⟨N, fun m hm n hn ↦ lt_of_le_of_lt ?_ (half_lt_self hε)⟩
      rw [dist_eq_norm]
      refine hπ _ _ (by positivity) fun i ↦ ?_
      rw [map_sub, ht, ht, ← map_sub]
      refine (NonUnitalStarAlgHom.norm_apply_le (σ i) _).trans ?_
      rw [← dist_eq_norm]
      exact (hN m hm n hn).le
    obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete h1
    refine ⟨b, fun i ↦ ?_⟩
    have h2 := ((map_continuous (π i)).tendsto b).comp hb
    have h3 := ((map_continuous (σ i)).tendsto a).comp hlim
    exact tendsto_nhds_unique h2 (h3.congr fun n ↦ (ht n i).symm)
  choose J hJ using hex
  refine ⟨{ toFun := J, map_smul' := fun c a ↦ ?_, map_zero' := ?_, map_add' := fun a b ↦ ?_,
            map_mul' := fun a b ↦ ?_, map_star' := fun a ↦ ?_ }, fun i a ↦ hJ a i⟩
  · exact huniq fun i ↦ by rw [hJ, map_smul, MonoidHom.id_apply, map_smul, hJ]
  · exact huniq fun i ↦ by rw [hJ, map_zero, map_zero]
  · exact huniq fun i ↦ by rw [hJ, map_add, map_add, hJ, hJ]
  · exact huniq fun i ↦ by rw [hJ, map_mul, map_mul, hJ, hJ]
  · exact huniq fun i ↦ by rw [hJ, map_star, map_star, hJ]

section Group

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- [Every nonzero element of the full group C*-algebra](hyp:ha) [attains its norm in the
integrated form of an irreducible unitary representation of the group](goal). -/
theorem exists_irreducible_unitary_norm_eq {a : FullGroupCStarAlgebra G} (ha : a ≠ 0) :
    ∃ π : IrreducibleGroupRepresentation.{u, u} G, ‖integratedForm G π.1 a‖ = ‖a‖ := by
  obtain ⟨τ, hτ⟩ := exists_irreducible_norm_eq ha
  obtain ⟨ρ, hρ, h1⟩ := exists_group_representation G τ.1
  have h2 : (integratedHilbertRepresentation G (unitaryOfContractive hρ)).IsIrreducible := by
    refine ⟨τ.2.1, fun V hV hinv ↦ τ.2.2 V hV fun b ξ hξ ↦ ?_⟩
    rw [← h1]
    exact hinv b ξ hξ
  refine ⟨⟨unitaryOfContractive hρ, (isIrreducible_integrated_iff G _).mpr h2⟩, ?_⟩
  rw [← hτ, ← h1]
  rfl

/-- [A bound for the norms of an element in all irreducible unitary representations of the
group](hyp:h) [bounds its norm in the full group C*-algebra](goal). -/
theorem norm_le_of_forall_irreducible {a : FullGroupCStarAlgebra G} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ π : IrreducibleGroupRepresentation.{u, u} G, ‖integratedForm G π.1 a‖ ≤ C) :
    ‖a‖ ≤ C := by
  by_cases ha : a = 0
  · rwa [ha, norm_zero]
  · obtain ⟨π, hπ⟩ := exists_irreducible_unitary_norm_eq G ha
    rw [← hπ]
    exact h π

end Group

end Papers.PedersenFellMooreRanks
