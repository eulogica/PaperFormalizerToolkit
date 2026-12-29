module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchBorelActionClassification
public import Papers.ComplexityPolishSubgroups20261115.Helpers.PermutationOrbitCollapse

/-!
# The collapse of Hjorth, Kechris and Louveau for non-Archimedean groups

A non-Archimedean Polish group has a countable basis that is invariant under right translations: the
right cosets of a countable family of open subgroups. So the collapse from additive class three to
additive class two holds for the orbit relations of all the Borel actions of such groups on Polish
spaces, in particular for the closed subgroups of the group of all permutations of the natural
numbers, as in the theorem of Hjorth, Kechris and Louveau (*Borel equivalence relations induced by
actions of the symmetric group*, Theorem 4.1(ii)).
-/

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.NonarchAction

open Set Topology TopologicalSpace BorelHierarchy

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- The inverse of a left coset, which is a right coset. -/
def rightCosetSet {U : ℕ → OpenSubgroup Γ} (q : Cosets U) : Set Γ := {h | h⁻¹ ∈ cosetSet q}

theorem isTopologicalBasis_rightCosetSet [IsTopologicalGroup Γ] {U : ℕ → OpenSubgroup Γ}
    (hU : ∀ V ∈ 𝓝 (1 : Γ), ∃ n, (U n : Set Γ) ⊆ V) :
    IsTopologicalBasis (range fun q : Cosets U ↦ rightCosetSet q) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun a O ha hO ↦ ?_
  · rintro _ ⟨q, rfl⟩
    exact (isOpen_cosetSet q).preimage continuous_inv
  · have h1 : (fun g : Γ ↦ g⁻¹ * a) ⁻¹' O ∈ 𝓝 (1 : Γ) :=
      (hO.preimage (continuous_inv.mul continuous_const)).mem_nhds (by simpa using ha)
    obtain ⟨n, hn⟩ := hU _ h1
    refine ⟨_, ⟨⟨n, (a⁻¹ : Γ)⟩, rfl⟩, rfl, fun h hh ↦ ?_⟩
    have h2 : (a⁻¹)⁻¹ * h⁻¹ ∈ U n := QuotientGroup.eq.mp (Eq.symm hh)
    simpa [mul_assoc] using hn h2

theorem rightCosetSet_invariant {U : ℕ → OpenSubgroup Γ} (q : Cosets U) (g : Γ) :
    ∃ q' : Cosets U, ∀ h, h ∈ rightCosetSet q' ↔ h * g⁻¹ ∈ rightCosetSet q := by
  refine ⟨g⁻¹ • q, fun h ↦ ?_⟩
  have h1 := mem_cosetSet_smul_iff g⁻¹ (g * h⁻¹) q
  rw [inv_mul_cancel_left] at h1
  change h⁻¹ ∈ cosetSet (g⁻¹ • q) ↔ (h * g⁻¹)⁻¹ ∈ cosetSet q
  rwa [mul_inv_rev, inv_inv]

/-- **The collapse of Hjorth, Kechris and Louveau**, for Borel actions of non-Archimedean Polish
groups: if the orbit relation is potentially of additive class three, then it is potentially of
additive class two. -/
theorem potentialSigma_two_of_three [NonarchimedeanGroup Γ] [PolishSpace Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [mX : MeasurableSpace X] [bX : BorelSpace X] [MulAction Γ X]
    (hact : Measurable fun p : Γ × X ↦ p.1 • p.2)
    (h : PotentialComplexity.Sigma 3 {p : X × X | ∃ g : Γ, g • p.1 = p.2}) :
    PotentialComplexity.Sigma 2 {p : X × X | ∃ g : Γ, g • p.1 = p.2} := by
  obtain ⟨U, hU⟩ := exists_openSubgroup_sequence (G := Γ)
  have : Countable (Cosets U) := (cosetEnumeration U).injective.countable
  obtain ⟨t, hPolish, hBorel, h⟩ := h
  obtain ⟨t', h1, h2, h3⟩ := @PermutationOrbitCollapse.exists_topology_isSigma_two Γ X
    (Cosets U) _ _ _ _ _ t hPolish mX
    (@BorelSpace.mk X t mX (bX.measurable_eq.trans hBorel.symm)) _ _ _ hact _
    (isTopologicalBasis_rightCosetSet hU) rightCosetSet_invariant h
  exact ⟨t', h1, h2.trans hBorel, h3⟩

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.NonarchAction

open Papers.ComplexityPolishSubgroups20261115 in
#print axioms CountableStructures.NonarchAction.potentialSigma_two_of_three
