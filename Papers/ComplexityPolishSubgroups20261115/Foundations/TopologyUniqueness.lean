module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.AutomaticContinuity
public import Mathlib.Topology.Order

/-!
# Uniqueness of the compatible intrinsic Polish group topology

The identity homomorphism is Borel in both directions when the two Borel structures agree.
The exact registered published automatic-continuity theorem makes it continuous in both
directions. Thus uniqueness is proved, not inserted as a field of PolishSubgroup.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open TopologicalSpace

universe u

/-- Equal Borel structures on Polish group topologies make the identity continuous. -/
-- @node: helper:polish-topology-identity-continuous
theorem continuous_id_of_polish_borel_eq {Z : Type u} [Group Z]
    (t₁ t₂ : TopologicalSpace Z) (p₁ : @PolishSpace Z t₁) (p₂ : @PolishSpace Z t₂)
    (g₁ : @IsTopologicalGroup Z t₁ inferInstance)
    (g₂ : @IsTopologicalGroup Z t₂ inferInstance)
    (hb : @borel Z t₁ = @borel Z t₂) : @Continuous Z Z t₁ t₂ id := by
  have bm : @BaireMeasurableMap Z Z t₁ t₂ id := by
    apply @baireMeasurableMap_of_measurable Z Z t₁ t₂ (@borel Z t₁) (@borel Z t₂)
      (@BorelSpace.mk Z t₁ (@borel Z t₁) rfl)
      (@BorelSpace.mk Z t₂ (@borel Z t₂) rfl) id
    apply measurable_iff_comap_le.2
    simpa only [MeasurableSpace.comap_id] using le_of_eq hb.symm
  have b₁ : @BaireSpace Z t₁ := by
    let : TopologicalSpace Z := t₁
    let : PolishSpace Z := p₁
    infer_instance
  have s₂ : @SeparableSpace Z t₂ := by
    let : TopologicalSpace Z := t₂
    let : PolishSpace Z := p₂
    infer_instance
  exact @Literature.kechrisAutomaticContinuity Z Z inferInstance inferInstance t₁ t₂ g₁ g₂
    b₁ s₂ (MonoidHom.id Z) bm

/-- Compatible Polish group topologies on a fixed group are equal. -/
theorem polish_group_topology_unique {Z : Type u} [Group Z]
    (t₁ t₂ : TopologicalSpace Z) (p₁ : @PolishSpace Z t₁) (p₂ : @PolishSpace Z t₂)
    (g₁ : @IsTopologicalGroup Z t₁ inferInstance)
    (g₂ : @IsTopologicalGroup Z t₂ inferInstance)
    (hb : @borel Z t₁ = @borel Z t₂) : t₁ = t₂ := by
  apply le_antisymm
  · exact continuous_id_iff_le.1 (continuous_id_of_polish_borel_eq t₁ t₂ p₁ p₂ g₁ g₂ hb)
  · exact continuous_id_iff_le.1 (continuous_id_of_polish_borel_eq t₂ t₁ p₂ p₁ g₂ g₁ hb.symm)

namespace PolishSubgroup

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The subgroup carrier determines all intrinsic Polish-subgroup data uniquely. -/
theorem eq_of_subgroup_eq (H K : PolishSubgroup G) (h : H.subgroup = K.subgroup) : H = K := by
  cases H with
  | mk S t₁ p₁ g₁ b₁ e₁ =>
    cases K with
    | mk T t₂ p₂ g₂ b₂ e₂ =>
      cases h
      have ht := polish_group_topology_unique t₁ t₂ p₁ p₂ g₁ g₂ (e₁.trans e₂.symm)
      cases ht
      rfl

end PolishSubgroup

#print axioms continuous_id_of_polish_borel_eq
#print axioms polish_group_topology_unique
#print axioms PolishSubgroup.eq_of_subgroup_eq

end Papers.ComplexityPolishSubgroups20261115
