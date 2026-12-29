module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtBoundStatement
public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtCountableOperations
public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtStarCover
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Vaught transforms preserve the Borel classes

Gao, Invariant Descriptive Set Theory (Chapman & Hall/CRC, 2009), Theorem 3.2.7, p. 78: the
nonmeagre transform preserves the additive classes and the comeagre transform preserves the
multiplicative ones. The proof is by induction on the additive class.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set TopologicalSpace

universe u v

namespace VaughtTransforms

/-- For [a set of an additive Borel class](hyp:hA) in a space with a continuous action of a
Polish group and [a nonempty](hyp:hne) [open set](hyp:hV) of the group, [the nonmeagre transform
of the set belongs to the same additive class](goal). -/
theorem isSigma_delta_of_isSigma {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] {α : Ordinal.{0}} {A : Set X} (hA : BorelHierarchy.IsSigma X α A)
    {V : Set G} (hV : IsOpen V) (hne : V.Nonempty) :
    BorelHierarchy.IsSigma X α (delta V A) := by
  induction hA generalizing V with
  | @openSet A hA =>
    refine BorelHierarchy.IsSigma.openSet ?_
    have hEq : delta V A = ⋃ g ∈ V, (fun x ↦ g • x) ⁻¹' A := by
      ext x
      simp only [mem_iUnion, mem_preimage, exists_prop]
      have hO : IsOpen {g : G | g ∈ V ∧ g • x ∈ A} :=
        hV.inter (hA.preimage (continuous_id.smul continuous_const))
      constructor
      · intro hx
        by_contra! h
        refine hx (IsMeagre.empty.mono fun g hg ↦ h g hg.1 hg.2)
      · rintro ⟨g, hg⟩
        exact not_isMeagre_of_isOpen hO ⟨g, hg⟩
    rw [hEq]
    exact isOpen_biUnion fun g _ ↦ hA.preimage (continuous_const_smul g)
  | @lowerUnion α β A hβ hA ih =>
    let : MeasurableSpace X := borel X
    have : BorelSpace X := ⟨rfl⟩
    let : MeasurableSpace G := borel G
    have : BorelSpace G := ⟨rfl⟩
    have hSections (n : ℕ) (x : X) : BaireMeasurableSet {g : G | g • x ∈ A n} := by
      have hM : MeasurableSet (A n) := by simpa using ((hA n).measurable X).compl
      exact (hM.preimage (f := fun g : G ↦ g • x)
        (continuous_id.smul continuous_const).measurable).baireMeasurableSet
    have : Nonempty (BasicWithin V) := by
      obtain ⟨g, hg⟩ := hne
      obtain ⟨W, hW, hgW, -⟩ :=
        (isBasis_countableBasis G).exists_subset_of_mem_open (mem_univ g) isOpen_univ
      exact ⟨⟨⟨W, hW⟩, ⟨g, hg, hgW⟩⟩⟩
    obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × BasicWithin V)
    have hEq : delta V (⋃ n, A n) =
        ⋃ k, star (V ∩ ((e k).2.1 : Set G)) (A (e k).1) := by
      rw [delta_iUnion, he.iUnion_comp
        (fun p : ℕ × BasicWithin V ↦ star (V ∩ (p.2.1 : Set G)) (A p.1)), iUnion_prod']
      exact iUnion_congr fun n ↦ delta_eq_iUnion_star V hV (A n) (hSections n)
    rw [hEq]
    refine BorelHierarchy.IsSigma.lowerUnion (fun k ↦ β (e k).1) _ (fun k ↦ hβ _) fun k ↦ ?_
    rw [compl_star]
    exact ih _ (hV.inter ((isBasis_countableBasis G).isOpen (e k).2.1.2)) (e k).2.2

end VaughtTransforms

namespace Literature

/-- Gao 2009, Theorem 3.2.7, p. 78: the nonmeagre transform with [a nonempty](hyp:_hne)
[open](hyp:hV) parameter preserves the additive Borel classes, and [the comeagre transform
preserves the multiplicative ones](goal). -/
theorem gaoVaughtTransformBound (G : Type u) (X : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] [TopologicalSpace X] [PolishSpace X] [MulAction G X]
    [ContinuousSMul G X] (α : CountableOrdinal) (_hα : 1 ≤ α.val) (V : Set G) (hV : IsOpen V)
    (hne : V.Nonempty) (A : Set X) :
    (BorelHierarchy.IsSigma X α.val A →
        BorelHierarchy.IsSigma X α.val (VaughtTransforms.delta V A)) ∧
      (BorelHierarchy.IsPi X α.val A →
        BorelHierarchy.IsPi X α.val (VaughtTransforms.star V A)) := by
  refine ⟨fun hA ↦ VaughtTransforms.isSigma_delta_of_isSigma hA hV hne, fun hA ↦ ?_⟩
  rw [BorelHierarchy.IsPi, VaughtTransforms.compl_star]
  exact VaughtTransforms.isSigma_delta_of_isSigma hA hV hne

/-- The theorem in the form of the statement module. -/
theorem gao327 : Gao327Statement.{u, v} := gaoVaughtTransformBound

end Literature

namespace VaughtTransforms

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [PolishSpace G] [TopologicalSpace X] [PolishSpace X] [MulAction G X]
  [ContinuousSMul G X]

/-- The nonmeagre-section transform preserves the actual positive Sigma pointclass. -/
-- @node: helper:gao-vaught-sigma-bound
theorem isSigma_delta (α : CountableOrdinal) (hα : 1 ≤ α.val)
    (V : Set G) (hV : IsOpen V) (hne : V.Nonempty) (A : Set X)
    (hA : BorelHierarchy.IsSigma X α.val A) :
    BorelHierarchy.IsSigma X α.val (delta V A) :=
  (Literature.gaoVaughtTransformBound G X α hα V hV hne A).1 hA

/-- The comeagre-section transform preserves the actual positive Pi pointclass. -/
-- @node: helper:gao-vaught-pi-bound
theorem isPi_star (α : CountableOrdinal) (hα : 1 ≤ α.val)
    (V : Set G) (hV : IsOpen V) (hne : V.Nonempty) (A : Set X)
    (hA : BorelHierarchy.IsPi X α.val A) :
    BorelHierarchy.IsPi X α.val (star V A) :=
  (Literature.gaoVaughtTransformBound G X α hα V hV hne A).2 hA

end VaughtTransforms

set_option pp.explicit true in
#print Literature.gaoVaughtTransformBound
#check Literature.gao327
#check VaughtTransforms.isSigma_delta
#check VaughtTransforms.isPi_star
#print axioms Literature.gaoVaughtTransformBound
#print axioms Literature.gao327
#print axioms VaughtTransforms.isSigma_delta
#print axioms VaughtTransforms.isPi_star

end Papers.ComplexityPolishSubgroups20261115
