module
public import Papers.PedersenFellMooreRanks.Helpers.TensorIrreducible
public import Papers.PedersenFellMooreRanks.Helpers.MinimalProjection
public import Papers.PedersenFellMooreRanks.Helpers.GroupRanks

/-!
# Irreducible representations of a product group

Let G and L be locally compact groups, one of which is a Moore group or is second countable and of
type I. Every irreducible unitary representation R of G × L is then equivalent to π ⊗ σ for some
irreducible representations π of G and σ of L.

If G is that group, let φ be the integrated form of the restriction of R to G. Its image is prime:
the closed subspace of the vectors that φ(a)φ(x) kills for all x is invariant under both groups. So
the image contains a nonzero projection p such that pφ(b)p is always a multiple of p. As p commutes
with the operators of L, the representation R is a tensor product.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open Topology Set
open scoped TensorProduct InnerProductSpace CStarAlgebra

section Sandwich

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Let p be [a projection](hyp:hp) in the image of the integrated form of a unitary representation
π. [If pπ(b)p is a multiple of p for every b in the group C*-algebra](hyp:h), then [so is pπ(g)p for
every g in G](goal). -/
lemma sandwich_op_eq_smul (π : GroupUnitaryRepresentation G) {a : FullGroupCStarAlgebra G}
    (hp : integratedForm G π a * integratedForm G π a = integratedForm G π a)
    (h : ∀ b, ∃ w : ℂ, integratedForm G π a * integratedForm G π b * integratedForm G π a =
      w • integratedForm G π a) (g : G) :
    ∃ w : ℂ, integratedForm G π a * π.op g * integratedForm G π a = w • integratedForm G π a := by
  let p := integratedForm G π a
  let S : Submodule ℂ (π.H →L[ℂ] π.H) := Submodule.span ℂ {p}
  have hS : IsClosed (S : Set (π.H →L[ℂ] π.H)) := S.closed_of_finiteDimensional
  have h1 (b : FullGroupCStarAlgebra G) : p * (π.op g * integratedForm G π b) * p ∈ S := by
    refine (fullGroupCStarL1_denseRange G).induction_on (p := fun b ↦
      p * (π.op g * integratedForm G π b) * p ∈ S) b (hS.preimage ?_) fun f ↦ ?_
    · exact (continuous_const.mul (continuous_const.mul (map_continuous _))).mul continuous_const
    · have h2 : π.op g * integratedForm G π (fullGroupCStarCompletionMap G
          (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule f)) =
          integratedForm G π (fullGroupCStarCompletionMap G
            (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule
              (HaarConvolution.leftTranslation MeasureTheory.Measure.haar g f))) := by
        rw [integratedForm_canonical, integratedForm_canonical]
        ext ξ
        exact (π.isContractiveRepresentation.integratedForm_leftTranslation g f ξ).symm
      obtain ⟨w, hw⟩ := h (fullGroupCStarCompletionMap G
        (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule
          (HaarConvolution.leftTranslation MeasureTheory.Measure.haar g f)))
      rw [← h2] at hw
      exact Submodule.mem_span_singleton.mpr ⟨w, hw.symm⟩
  obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.mp (h1 a)
  refine ⟨w, ?_⟩
  rw [mul_assoc, mul_assoc, hp, ← mul_assoc] at hw
  exact hw.symm

end Sandwich

variable {G L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L]

section Prime

variable [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space L] in
/-- [The operators of L commute with the integrated form of the restriction to G](goal). -/
lemma leftForm_apply_op (R : GroupUnitaryRepresentation (G × L)) (a : FullGroupCStarAlgebra G)
    (l : L) (ξ : R.H) : leftForm R a (R.op (1, l) ξ) = R.op (1, l) (leftForm R a ξ) := by
  refine ((integratedForm_intertwines_iff G (productLeftRepresentation G L R)
    (productLeftRepresentation G L R) (R.op (1, l))).mp (fun g (ξ : R.H) ↦ ?_) a ξ).symm
  change R.op (1, l) (R.op (g, 1) ξ) = R.op (g, 1) (R.op (1, l) ξ)
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← R.map_mul, ← R.map_mul]
  simp

omit [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space L] in
/-- [The integrated form of the restriction to G of a unitary representation of G × L is
nondegenerate](goal). -/
lemma leftForm_nondegenerate (R : GroupUnitaryRepresentation (G × L)) {T : R.H →L[ℂ] R.H}
    (hT : ∀ a ξ, T (leftForm R a ξ) = 0) : T = 0 := by
  have h1 := blackadar_integrated_form_nondegenerate G (productLeftRepresentation G L R)
  have h2 : (⨆ a : FullGroupCStarAlgebra G, LinearMap.range (integratedForm G
      (productLeftRepresentation G L R) a).toLinearMap).topologicalClosure ≤
        LinearMap.ker T.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun a ↦ ?_) T.isClosed_ker
    rintro _ ⟨ξ, rfl⟩
    exact hT a ξ
  rw [h1] at h2
  exact ContinuousLinearMap.ext fun ξ ↦ h2 (Submodule.mem_top (x := ξ))

/-- [In an irreducible unitary representation of G × L](hyp:hR) [the integrated form of the
restriction to G has prime image](goal). -/
lemma leftForm_prime {R : GroupUnitaryRepresentation (G × L)} (hR : R.IsIrreducible)
    (a b : FullGroupCStarAlgebra G) (h : ∀ x, leftForm R (a * x * b) = 0) :
    leftForm R a = 0 ∨ leftForm R b = 0 := by
  let V : Submodule ℂ R.H :=
    { carrier := {ξ | ∀ x, leftForm R a (leftForm R x ξ) = 0}
      zero_mem' := fun x ↦ by rw [map_zero, map_zero]
      add_mem' := fun {ξ η} hξ hη x ↦ by rw [map_add, map_add, hξ x, hη x, add_zero]
      smul_mem' := fun c ξ hξ x ↦ by rw [map_smul, map_smul, hξ x, smul_zero] }
  have hV : IsClosed (V : Set R.H) := by
    have h1 : (V : Set R.H) = ⋂ x, {ξ | leftForm R a (leftForm R x ξ) = 0} := by
      ext ξ
      simp [V]
    rw [h1]
    exact isClosed_iInter fun x ↦ isClosed_eq (by fun_prop) continuous_const
  have h1 : ∀ g : G, ∀ ξ ∈ V, R.op (g, 1) ξ ∈ V := by
    refine (integratedForm_invariant_iff G (productLeftRepresentation G L R) (V := V) hV).mpr
      fun x ξ hξ y ↦ ?_
    have h2 := hξ (y * x)
    rw [map_mul] at h2
    exact h2
  have h2 (q : G × L) (ξ : R.H) (hξ : ξ ∈ V) : R.op q ξ ∈ V := by
    have h3 : R.op q ξ = R.op (1, q.2) (R.op (q.1, 1) ξ) := by
      rw [← mul_apply_eq_comp, ← R.map_mul]
      simp
    rw [h3]
    intro x
    rw [leftForm_apply_op, leftForm_apply_op, h1 q.1 ξ hξ x, map_zero]
  rcases hR.2 V hV h2 with h3 | h3
  · right
    ext ξ
    have h4 : leftForm R b ξ ∈ V := fun x ↦ by
      have h5 := congrArg (fun T : R.H →L[ℂ] R.H ↦ T ξ) (h x)
      rw [map_mul, map_mul] at h5
      exact h5
    rw [h3] at h4
    exact h4
  · left
    refine leftForm_nondegenerate R fun x ξ ↦ ?_
    have h4 : ξ ∈ V := h3 ▸ Submodule.mem_top
    exact h4 x

end Prime

variable (G) in
/-- For [a locally compact group G](hyp:G), the [condition](goal) under which the irreducible
representations of G × L are proved to be tensor products, for every locally compact group L: G is a
Moore group, or G is second countable and of type I. -/
def IsMooreOrCountableTypeI : Prop :=
  IsMooreGroup G ∨ SecondCountableTopology G ∧ IsTypeIGroup G

/-- [Every irreducible unitary representation of G × L](hyp:hR) is, [if G is a Moore group or is
second countable and of type I](hyp:hG), [equivalent to the tensor product of an irreducible
representation of G and an irreducible representation of L](goal). -/
theorem exists_tensor_equivalent_of_left
    (hG : IsMooreOrCountableTypeI G)
    {R : GroupUnitaryRepresentation (G × L)} (hR : R.IsIrreducible) :
    ∃ (π : GroupUnitaryRepresentation G) (σ : GroupUnitaryRepresentation L),
      π.IsIrreducible ∧ σ.IsIrreducible ∧
        GroupRepresentationUnitaryEquivalent (G × L) (tensorGroupRepresentation G L π σ) R := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have h0 : ∃ a, leftForm R a ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : (1 : R.H →L[ℂ] R.H) = 0 := leftForm_nondegenerate R fun a ξ ↦ by
      rw [h a]
      rfl
    obtain ⟨ξ, hξ⟩ := @exists_ne _ hR.1 0
    exact hξ (congrArg (fun T : R.H →L[ℂ] R.H ↦ T ξ) h1)
  obtain ⟨a, ha0, has, haa, ha⟩ : ∃ a, leftForm R a ≠ 0 ∧ IsSelfAdjoint (leftForm R a) ∧
      leftForm R a * leftForm R a = leftForm R a ∧
        ∀ b, ∃ w : ℂ, leftForm R a * leftForm R b * leftForm R a = w • leftForm R a := by
    rcases hG with hG | ⟨hG, hI⟩
    · exact exists_minimalProjection_of_finite (leftForm_prime hR) h0
        (groupAlgebra_preliminary G hG)
    · exact exists_minimalProjection_of_separable (leftForm_prime hR) h0
        (groupAlgebra_separable G hG) hI
  refine exists_tensor_equivalent_of_projection hR ha0 has
    (fun ξ ↦ congrArg (fun T : R.H →L[ℂ] R.H ↦ T ξ) haa) (leftForm_apply_op R a) fun g ↦ ?_
  obtain ⟨w, hw⟩ := sandwich_op_eq_smul (productLeftRepresentation G L R) haa ha g
  exact ⟨w, fun ξ ↦ congrArg (fun T : R.H →L[ℂ] R.H ↦ T ξ) hw⟩

section Swap

/-- For [a unitary representation R of G × L](hyp:R), [the same representation of L × G](goal). -/
def swapRepresentation (R : GroupUnitaryRepresentation (G × L)) :
    GroupUnitaryRepresentation (L × G) where
  H := R.H
  op := fun q ↦ R.op q.swap
  map_one := R.map_one
  map_mul := fun p q ↦ R.map_mul p.swap q.swap
  isUnitary := fun q ↦ R.isUnitary q.swap
  stronglyContinuous := fun ξ ↦ (R.stronglyContinuous ξ).comp continuous_swap

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L] in
/-- [An irreducible representation of G × L](hyp:hR) [remains irreducible if the factors are
interchanged](goal). -/
lemma swapRepresentation_isIrreducible {R : GroupUnitaryRepresentation (G × L)}
    (hR : R.IsIrreducible) : (swapRepresentation R).IsIrreducible :=
  ⟨hR.1, fun V hV h ↦ hR.2 V hV fun q ↦ h q.swap⟩

/-- [If σ ⊗ π is equivalent to R with the factors interchanged, for irreducible
representations](hyp:hR,hπ,hσ,h), then [π ⊗ σ is equivalent to R](goal). -/
lemma tensor_equivalent_of_swap {R : GroupUnitaryRepresentation (G × L)} (hR : R.IsIrreducible)
    {π : GroupUnitaryRepresentation G} {σ : GroupUnitaryRepresentation L} (hπ : π.IsIrreducible)
    (hσ : σ.IsIrreducible) (h : GroupRepresentationUnitaryEquivalent (L × G)
      (tensorGroupRepresentation L G σ π) (swapRepresentation R)) :
    GroupRepresentationUnitaryEquivalent (G × L) (tensorGroupRepresentation G L π σ) R := by
  obtain ⟨U, hU⟩ := h
  have h0 : Dense (Submodule.span ℂ (range (id : π.H → π.H)) : Set π.H) := by
    rw [range_id, Submodule.span_univ]
    exact dense_univ
  have hdense := dense_span_pureTensor (F := σ.H) h0
  let U' : TensorHilbert L G σ π →ₗᵢ[ℂ] R.H := U.toLinearIsometry
  have hU' (q : G × L) (η : σ.H) (ξ : π.H) :
      U' (pureTensor L G σ π (σ.op q.2 η) (π.op q.1 ξ)) =
        R.op q (U' (pureTensor L G σ π η ξ)) := by
    refine Eq.trans (congrArg U ?_) (hU q.swap (pureTensor L G σ π η ξ))
    exact (tensorGroupRepresentation_op_pureTensor L G σ π q.swap η ξ).symm
  obtain ⟨T, hT⟩ := exists_isometry_of_gram hdense
    (y := fun p : π.H × σ.H ↦ U' (pureTensor L G σ π p.2 p.1)) fun p q ↦ by
      rw [U'.inner_map_map, inner_tensorRightVector]
      exact (inner_tensorRightVector (E := σ.H) (F := π.H) p.2 q.2 p.1 q.1).trans (mul_comm _ _)
  have hT' (ξ : π.H) (η : σ.H) :
      T (pureTensor G L π σ ξ η) = U' (pureTensor L G σ π η ξ) := hT (ξ, η)
  have := hπ.1
  have := hσ.1
  obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : π.H)
  obtain ⟨η₀, hη₀⟩ := exists_ne (0 : σ.H)
  refine (tensorGroupRepresentation_isIrreducible hπ hσ).unitaryEquivalent hR
    T.toContinuousLinearMap (fun g ↦ ?_) fun h2 ↦ ?_
  · refine fun x ↦ congrArg (fun S : TensorHilbert G L π σ →L[ℂ] R.H ↦ S x)
      (ext_pureTensor (S := T.toContinuousLinearMap.comp ((tensorGroupRepresentation G L π σ).op g))
        (T := (R.op g).comp T.toContinuousLinearMap) fun ξ η ↦ ?_)
    refine (congrArg T (tensorGroupRepresentation_op_pureTensor G L π σ g ξ η)).trans ?_
    rw [hT', hU']
    exact (congrArg (R.op g) (hT' ξ η)).symm
  · have h3 : T (pureTensor G L π σ ξ₀ η₀) = 0 :=
      congrArg (fun S : TensorHilbert G L π σ →L[ℂ] R.H ↦ S (pureTensor G L π σ ξ₀ η₀)) h2
    exact pureTensor_ne_zero hξ₀ hη₀ (T.injective (h3.trans (map_zero T).symm))

end Swap

/-- [Every irreducible unitary representation of G × L](hyp:hR) is, [if one of the two groups is a
Moore group or is second countable and of type I](hyp:h), [equivalent to the tensor product of an
irreducible representation of G and an irreducible representation of L](goal). -/
theorem exists_tensor_equivalent
    (h : IsMooreOrCountableTypeI G ∨ IsMooreOrCountableTypeI L)
    {R : GroupUnitaryRepresentation (G × L)} (hR : R.IsIrreducible) :
    ∃ (π : GroupUnitaryRepresentation G) (σ : GroupUnitaryRepresentation L),
      π.IsIrreducible ∧ σ.IsIrreducible ∧
        GroupRepresentationUnitaryEquivalent (G × L) (tensorGroupRepresentation G L π σ) R := by
  rcases h with h | h
  · exact exists_tensor_equivalent_of_left h hR
  · obtain ⟨σ, π, hσ, hπ, h1⟩ :=
      exists_tensor_equivalent_of_left h (swapRepresentation_isIrreducible hR)
    exact ⟨π, σ, hπ, hσ, tensor_equivalent_of_swap hR hπ hσ h1⟩

end Papers.PedersenFellMooreRanks
