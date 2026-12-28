module

public import Papers.PedersenFellMooreRanks.Helpers.PahorC0Decomposition
public import Papers.PedersenFellMooreRanks.Helpers.CStarSurjectiveDual
public import Papers.LiminaryCharacterization20261113.Helpers.HomogeneousC0Decomposition

/-!
# Algebras of type I with locally constant dimension

Let A be a C*-algebra of type I such that the irreducible representations of any given dimension,
finite or infinite, form an open subset of the dual. Then A is the c₀ direct sum of the ideals that
belong to these open sets, and all irreducible representations of each of these ideals have the
same dimension.
-/

@[expose] public section

universe v

namespace Papers.PedersenFellMooreRanks

open Set Filter Topology
open LiminaryCharacterization20261113 (ClosedIdeal idealOfSet idealOfSet_isClosed idealOpenSet
  idealOpenSet_idealOfSet_eq closedIdealAlgebra dimensionWeight orthogonalIdealC0Equivalence
  eq_zero_of_disjoint_dualIdealOpen c0Sum Spectrum)

/-- [The two descriptions of the c₀ direct sum agree](goal): the bounded families whose norms vanish
at infinity are the norm limits of the finitely supported families. -/
lemma c0Sum_eq_closedSubalgebra {ι : Type*} (D : ι → Type v) [∀ i, NonUnitalCStarAlgebra (D i)] :
    c0Sum D = CStarC0Sum.closedSubalgebra D := by
  refine SetLike.ext fun f ↦ Iff.trans ?_ (CStarC0Sum.mem_iff_finite_norm_ge D f).symm
  change Tendsto (fun i ↦ ‖f i‖) cofinite (𝓝 0) ↔ _
  rw [Metric.tendsto_nhds]
  refine forall₂_congr fun ε _ ↦ ?_
  rw [eventually_cofinite]
  simp only [dist_zero_right, norm_norm, not_lt]

variable {A : Type v} [NonUnitalCStarAlgebra A]

/-- [The image of a C*-algebra of type I](hyp:hA) [under a surjective *-homomorphism](hyp:hP) [is of
type I](goal). -/
lemma isTypeIAlgebra_of_surjective {B : Type v} [NonUnitalCStarAlgebra B] (hA : IsTypeIAlgebra A)
    (P : A →⋆ₙₐ[ℂ] B) (hP : Function.Surjective P) : IsTypeIAlgebra B := fun π T hT ↦ by
  obtain ⟨a, ha⟩ := hA ⟨surjectivePullbackRepresentation P hP π.1,
    surjectivePullback_irreducible P hP π⟩ T hT
  exact ⟨P a, ha⟩

/-- [If the irreducible representations of any given dimension form an open subset of the
dual](hyp:hd) [of a C*-algebra of type I](hyp:hA), then [the algebra is a c₀ direct sum of
homogeneous algebras of type I](goal). -/
theorem nonempty_homogeneousC0Decomposition (hA : IsTypeIAlgebra A)
    (hd : ∀ d : ℕ∞, IsOpen {t : AlgebraDual.{v, v} A | algebraDimension A t = d}) :
    Nonempty (HomogeneousC0Decomposition A) := by
  classical
  let V (d : ℕ∞) : Set (Spectrum A) := {t | dimensionWeight A t = d}
  have hV (d : ℕ∞) : IsOpen (V d) := by
    rw [← (dualHomeomorphLiminary A).isOpen_preimage]
    convert hd d using 1
    ext t
    exact Eq.congr_left (representationDimension_dualToLiminary t)
  let I (i : ULift.{v + 1} ℕ∞) : ClosedIdeal A := ⟨idealOfSet (V i.down), idealOfSet_isClosed _⟩
  have hI (i : ULift.{v + 1} ℕ∞) : idealOpenSet (I i).1 = V i.down :=
    idealOpenSet_idealOfSet_eq (hV i.down)
  have hIJ : ∀ i j, i ≠ j → ∀ a ∈ (I i).1, ∀ b ∈ (I j).1, a * b = 0 := by
    intro i j hij a ha b hb
    have hdis : Disjoint (idealOpenSet (I i).1) (idealOpenSet (I j).1) := by
      rw [hI, hI]
      exact Set.disjoint_left.mpr fun t ht hs ↦ hij (ULift.ext _ _ (ht.symm.trans hs))
    exact eq_zero_of_disjoint_dualIdealOpen (I i) (I j) hdis (a * b)
      ((I i).1.mul_mem_right a b ha) ((I j).1.mul_mem_left a b hb)
  have hcover : (⋃ i, idealOpenSet (I i).1) = Set.univ :=
    Set.eq_univ_of_forall fun t ↦ Set.mem_iUnion.mpr ⟨⟨dimensionWeight A t⟩, by
      rw [hI]
      exact rfl⟩
  obtain ⟨e⟩ : Nonempty (A ≃⋆ₐ[ℂ] CStarC0Sum fun i ↦ closedIdealAlgebra (I i)) := by
    have h1 : Nonempty (A ≃⋆ₐ[ℂ] c0Sum fun i ↦ closedIdealAlgebra (I i)) :=
      ⟨(orthogonalIdealC0Equivalence I hIJ hcover).symm⟩
    rw [c0Sum_eq_closedSubalgebra] at h1
    exact h1
  let P (i : ULift.{v + 1} ℕ∞) : A →⋆ₙₐ[ℂ] closedIdealAlgebra (I i) :=
    (CStarC0Sum.evaluation (fun i ↦ closedIdealAlgebra (I i)) i).comp
      (e : A →⋆ₙₐ[ℂ] CStarC0Sum fun i ↦ closedIdealAlgebra (I i))
  have hP (i : ULift.{v + 1} ℕ∞) : Function.Surjective (P i) :=
    (CStarC0Sum.evaluation_surjective _ i).comp e.surjective
  refine ⟨{ index := ULift.{v + 1} ℕ∞
            algebra := fun i ↦ closedIdealAlgebra (I i)
            cstar := fun i ↦ inferInstance
            dimension := fun i ↦ i.down
            typeI := fun i ↦ isTypeIAlgebra_of_surjective hA (P i) (hP i)
            homogeneous := fun i t ↦ ?_
            equivalence := e }⟩
  have h1 := (hI i).subset (LiminaryCharacterization20261113.Helpers.idealDualHomeomorph (I i).1
    (I i).2 (dualToLiminary _ t)).2
  rw [← representationDimension_dualToLiminary]
  refine Eq.trans ?_ h1
  exact (LiminaryCharacterization20261113.Helpers.representationDimension_idealDualHomeomorph
    (I i).1 (I i).2 _).symm

end Papers.PedersenFellMooreRanks
