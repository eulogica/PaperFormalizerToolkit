module

public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# The closed diagonal construction of a countable intersection

This is the actual product/diagonal mechanism of manuscript Lemma 2.1. It takes continuous
injective homomorphisms into a common Hausdorff group, forms the closed group of compatible
families, and identifies its common-value image with the intersection of the ranges.
It is not an assumption that intersections are Polish subgroups.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Function Set

variable {G : Type*} [Group G] {X : ℕ → Type*} [∀ n, Group (X n)]

/-- Families with one common image value in the ambient group. -/
def compatibleFamilies (f : ∀ n, X n →* G) : Subgroup (∀ n, X n) where
  carrier := {x | ∀ n, f n (x n) = f 0 (x 0)}
  one_mem' := by intro n; simp
  mul_mem' := by
    intro x y hx hy n
    simp only [Pi.mul_apply, map_mul, hx n, hy n]
  inv_mem' := by
    intro x hx n
    simp only [Pi.inv_apply, map_inv, hx n]

/-- The common value of a compatible family. -/
def commonValueHom (f : ∀ n, X n →* G) : compatibleFamilies f →* G where
  toFun := fun x ↦ f 0 (x.val 0)
  map_one' := by simp
  map_mul' := by intro x y; simp

/-- Injectivity of the coordinate homomorphisms makes the common-value homomorphism injective. -/
theorem commonValueHom_injective (f : ∀ n, X n →* G) (hf : ∀ n, Injective (f n)) :
    Injective (commonValueHom f) := by
  intro x y h
  apply Subtype.ext
  funext n
  exact hf n ((x.property n).trans (h.trans (y.property n).symm))

/-- The image is exactly the countable intersection of the original images. -/
theorem commonValueHom_range (f : ∀ n, X n →* G) :
    (commonValueHom f).range = ⨅ n, (f n).range := by
  classical
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    simp only [Subgroup.mem_iInf]
    intro n
    exact ⟨x.val n, x.property n⟩
  · intro hg
    have hpre : ∀ n, ∃ x : X n, f n x = g := by
      intro n
      exact (Subgroup.mem_iInf.1 hg n)
    choose x hx using hpre
    exact ⟨⟨x, fun n ↦ (hx n).trans (hx 0).symm⟩, hx 0⟩

section Topology

variable [TopologicalSpace G] [T2Space G] [∀ n, TopologicalSpace (X n)]

/-- The compatibility condition defines a closed subset of the product. -/
theorem isClosed_compatibleFamilies (f : ∀ n, X n →* G) (hf : ∀ n, Continuous (f n)) :
    IsClosed (compatibleFamilies f : Set (∀ n, X n)) := by
  change IsClosed {x : ∀ n, X n | ∀ n, f n (x n) = f 0 (x 0)}
  simp only [ofPred_forall]
  exact isClosed_iInter fun n ↦
    isClosed_eq ((hf n).comp (continuous_apply n)) ((hf 0).comp (continuous_apply 0))

omit [T2Space G] in
/-- The common-value homomorphism is continuous in the actual subspace-of-product topology. -/
theorem commonValueHom_continuous (f : ∀ n, X n →* G) (hf : ∀ n, Continuous (f n)) :
    Continuous (commonValueHom f) := by
  exact (hf 0).comp ((continuous_apply 0).comp continuous_subtype_val)

/-- The closed compatibility group of countably many Polish groups is a Polish space. -/
theorem compatibleFamilies_polishSpace [∀ n, PolishSpace (X n)]
    (f : ∀ n, X n →* G) (hf : ∀ n, Continuous (f n)) :
    PolishSpace (compatibleFamilies f) :=
  (isClosed_compatibleFamilies f hf).polishSpace

end Topology

#check commonValueHom_range
#check compatibleFamilies_polishSpace
#print axioms commonValueHom_range
#print axioms commonValueHom_injective
#print axioms isClosed_compatibleFamilies
#print axioms commonValueHom_continuous
#print axioms compatibleFamilies_polishSpace

end Papers.ComplexityPolishSubgroups20261115
