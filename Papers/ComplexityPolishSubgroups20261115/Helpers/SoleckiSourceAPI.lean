module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiNeighborhoodAPI
public import Papers.ComplexityPolishSubgroups20261115.Foundations.TopologyUniqueness

/-!
# Conditional consumers of the precise published first-stage statement

The source statement remains an explicit argument, not an asserted axiom. These
helpers are not the unconditional missing-architecture constructor and cannot clear
that gate. In particular, the canonical-topology and full neighborhood-basis
conclusions are proved locally from compatible Borel data and the sequence criterion.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.Solecki

open Set Filter
open scoped Topology Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [PolishSpace G]

/-- Choose the actual compatible Polish subgroup only under the explicit source statement. -/
noncomputable def ofFirstStageStatement (H : PolishSubgroup G)
    (hsource : Solecki1999FirstStageStatement H) : PolishSubgroup G := hsource.choose

theorem ofFirstStageStatement_spec (H : PolishSubgroup G)
    (hsource : Solecki1999FirstStageStatement H) :
    let K := ofFirstStageStatement H hsource
    (K.subgroup : Set G) = firstCarrier H ∧
      BorelHierarchy.IsPi G 3 (K.subgroup : Set G) ∧
      ∃ h : H.subgroup ≤ K.subgroup,
        @Dense K.subgroup K.topology (Set.range (PolishSubgroup.inclusion h)) ∧
        (∀ A : Set G, BorelHierarchy.IsPi G 3 A → (H.subgroup : Set G) ⊆ A →
          @IsMeagre K.subgroup K.topology {x : K.subgroup | (x : G) ∉ A}) ∧
        ∃ V : ℕ → Set H.subgroup, GoodBasis H V ∧ FirstSequentialStatement H K V :=
  hsource.choose_spec

/-- The chosen carrier is exactly the formula, not an arbitrary subgroup proxy. -/
theorem ofFirstStageStatement_carrier (H : PolishSubgroup G)
    (hsource : Solecki1999FirstStageStatement H) :
    ((ofFirstStageStatement H hsource).subgroup : Set G) = firstCarrier H :=
  (ofFirstStageStatement_spec H hsource).1

/-- Compatibility with the ambient Borel structure is part of the actual chosen witness. -/
theorem ofFirstStageStatement_borel (H : PolishSubgroup G)
    (hsource : Solecki1999FirstStageStatement H) :
    let K := ofFirstStageStatement H hsource
    @borel K.subgroup K.topology =
      MeasurableSpace.comap (fun x : K.subgroup ↦ (x : G)) (borel G) :=
  (ofFirstStageStatement H hsource).borel_eq

/-- Equality of carriers determines the compatible topology by the checked local
Borel-identity/automatic-continuity theorem; no canonical-topology axiom is assumed. -/
theorem ofFirstStageStatement_unique (H K : PolishSubgroup G)
    (hsource : Solecki1999FirstStageStatement H)
    (hK : (K.subgroup : Set G) = firstCarrier H) :
    ofFirstStageStatement H hsource = K := by
  apply PolishSubgroup.eq_of_subgroup_eq
  exact SetLike.coe_injective ((ofFirstStageStatement_carrier H hsource).trans hK.symm)

/-- Full right-translated ambient closures give the source manuscript's actual
intrinsic neighborhood basis, proved from Claim2 and ordinary topological lemmas. -/
theorem ofFirstStageStatement_hasBasis (H : PolishSubgroup G)
    (hsource : Solecki1999FirstStageStatement H)
    (x : (ofFirstStageStatement H hsource).subgroup) :
    let K := ofFirstStageStatement H hsource
    (@nhds K.subgroup K.topology x).HasBasis
      (fun W : Set H.subgroup ↦ @IsOpen H.subgroup H.topology W ∧ (1 : H.subgroup) ∈ W)
      (fun W ↦ {y : K.subgroup | (y : G) ∈ translatedAmbientClosure H W (x : G)}) := by
  obtain ⟨_h, _hdense, _habs, V, hV, hseq⟩ := (ofFirstStageStatement_spec H hsource).2.2
  exact translated_closure_hasBasis hV hseq x

set_option pp.explicit true in
#check ofFirstStageStatement_hasBasis
#print axioms ofFirstStageStatement_carrier
#print axioms ofFirstStageStatement_borel
#print axioms ofFirstStageStatement_unique
#print axioms ofFirstStageStatement_hasBasis

end Papers.ComplexityPolishSubgroups20261115.Solecki
