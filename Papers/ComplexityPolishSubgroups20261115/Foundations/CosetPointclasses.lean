module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelOperations
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Actual coset relations and potential pointclasses

Potential complexity is defined using a Polish topology on the SAME space, with the SAME
Borel structure, as in source 609--620. It is not defined by Borel reducibility. The general
equivalence with reducibility remains a separate proof obligation. The continuous coset
map supplies the easy directions of source Theorem 3.3 and Proposition 3.4.

The subgroup here is an ordinary Subgroup; no intrinsic compatible Polish topology is assumed.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set

universe u

namespace PotentialComplexity

variable {X : Type u} [TopologicalSpace X]

/-- Same-space Polish topology preserving the original Borel structure, additive pointclass. -/
def Sigma (α : Ordinal.{0}) (R : Set (X × X)) : Prop :=
  let originalBorel := borel X
  ∃ t : TopologicalSpace X,
    letI : TopologicalSpace X := t
    PolishSpace X ∧ borel X = originalBorel ∧ BorelHierarchy.IsSigma (X × X) α R

/-- Same-space Polish topology preserving the original Borel structure, multiplicative class. -/
def Pi (α : Ordinal.{0}) (R : Set (X × X)) : Prop :=
  let originalBorel := borel X
  ∃ t : TopologicalSpace X,
    letI : TopologicalSpace X := t
    PolishSpace X ∧ borel X = originalBorel ∧ BorelHierarchy.IsPi (X × X) α R

/-- Same-space Polish topology preserving the original Borel structure, first difference. -/
def DifferencePi (α : Ordinal.{0}) (R : Set (X × X)) : Prop :=
  let originalBorel := borel X
  ∃ t : TopologicalSpace X,
    letI : TopologicalSpace X := t
    PolishSpace X ∧ borel X = originalBorel ∧ BorelHierarchy.IsDifferencePi (X × X) α R

omit [TopologicalSpace X] in
/-- A change of compatible Polish topology with the same Borel sets has a Borel identity map.
This is the identity-reduction direction, without assuming the converse refinement theorem. -/
theorem measurable_identity_of_borel_eq (t s : TopologicalSpace X)
    (h : @borel X s = @borel X t) :
    @Measurable X X (@borel X t) (@borel X s) id := by
  rw [h]
  exact measurable_id

end PotentialComplexity

namespace CosetComplexity

variable {G : Type u} [Group G]

/-- The actual left-coset relation, with source orientation x⁻¹*y in H. -/
def relation (H : Subgroup G) : Set (G × G) := {p | p.1⁻¹ * p.2 ∈ H}

theorem relation_mul_right_iff (H : Subgroup G) (x h : G) :
    (x, x * h) ∈ relation H ↔ h ∈ H := by
  simp [relation]

theorem relation_equivalence (H : Subgroup G) :
    Equivalence (fun x y : G ↦ (x, y) ∈ relation H) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp [relation]
  · intro x y hxy
    change y⁻¹ * x ∈ H
    change x⁻¹ * y ∈ H at hxy
    simpa only [mul_inv_rev, inv_inv] using H.inv_mem hxy
  · intro x y z hxy hyz
    change x⁻¹ * z ∈ H
    change x⁻¹ * y ∈ H at hxy
    change y⁻¹ * z ∈ H at hyz
    simpa only [mul_assoc, mul_inv_cancel_left] using H.mul_mem hxy hyz

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem isSigma_relation_iff (H : Subgroup G) (α : Ordinal.{0}) :
    BorelHierarchy.IsSigma (G × G) α (relation H) ↔
      BorelHierarchy.IsSigma G α (H : Set G) := by
  constructor
  · intro h
    have hc : Continuous (fun x : G ↦ ((1 : G), x)) :=
      continuous_const.prodMk continuous_id
    simpa [relation] using h.preimage hc
  · intro h
    exact h.preimage (continuous_fst.inv.mul continuous_snd)

theorem isPi_relation_iff (H : Subgroup G) (α : Ordinal.{0}) :
    BorelHierarchy.IsPi (G × G) α (relation H) ↔
      BorelHierarchy.IsPi G α (H : Set G) := by
  constructor
  · intro h
    have hc : Continuous (fun x : G ↦ ((1 : G), x)) :=
      continuous_const.prodMk continuous_id
    simpa [relation] using h.preimage hc
  · intro h
    exact h.preimage (continuous_fst.inv.mul continuous_snd)

theorem isDifferencePi_relation_iff (H : Subgroup G) (α : Ordinal.{0}) :
    BorelHierarchy.IsDifferencePi (G × G) α (relation H) ↔
      BorelHierarchy.IsDifferencePi G α (H : Set G) := by
  constructor
  · intro h
    have hc : Continuous (fun x : G ↦ ((1 : G), x)) :=
      continuous_const.prodMk continuous_id
    simpa [relation] using h.preimage hc
  · intro h
    exact h.preimage (continuous_fst.inv.mul continuous_snd)

variable [PolishSpace G]

-- @node: helper:coset-potential-sigma-forward
theorem potentialSigma_of_isSigma (H : Subgroup G) (α : Ordinal.{0})
    (hH : BorelHierarchy.IsSigma G α (H : Set G)) :
    PotentialComplexity.Sigma α (relation H) :=
  ⟨inferInstance, inferInstance, rfl, (isSigma_relation_iff H α).mpr hH⟩

-- @node: helper:coset-potential-pi-forward
theorem potentialPi_of_isPi (H : Subgroup G) (α : Ordinal.{0})
    (hH : BorelHierarchy.IsPi G α (H : Set G)) :
    PotentialComplexity.Pi α (relation H) :=
  ⟨inferInstance, inferInstance, rfl, (isPi_relation_iff H α).mpr hH⟩

-- @node: helper:coset-potential-difference-forward
theorem potentialDifferencePi_of_isDifferencePi (H : Subgroup G) (α : Ordinal.{0})
    (hH : BorelHierarchy.IsDifferencePi G α (H : Set G)) :
    PotentialComplexity.DifferencePi α (relation H) :=
  ⟨inferInstance, inferInstance, rfl, (isDifferencePi_relation_iff H α).mpr hH⟩

#check PotentialComplexity.Sigma
set_option pp.explicit true in
#print PotentialComplexity.Sigma
set_option pp.explicit true in
#print PotentialComplexity.measurable_identity_of_borel_eq
#check relation_mul_right_iff
#check potentialSigma_of_isSigma
#print axioms relation_equivalence
#print axioms isSigma_relation_iff
#print axioms isPi_relation_iff
#print axioms isDifferencePi_relation_iff
#print axioms potentialSigma_of_isSigma
#print axioms potentialPi_of_isPi
#print axioms potentialDifferencePi_of_isDifferencePi

end CosetComplexity

end Papers.ComplexityPolishSubgroups20261115
