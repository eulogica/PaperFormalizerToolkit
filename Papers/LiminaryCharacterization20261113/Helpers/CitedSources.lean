module

public import Papers.LiminaryCharacterization20261113.Helpers.Spectra
public import Papers.LiminaryCharacterization20261113.Helpers.Representations
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Topology.Baire.Lemmas

/-! # Disclosed cited logical gates

These definitions state borrowed results. They do not prove or axiomatize them.
-/

@[expose] public section

universe u v w

namespace Papers.LiminaryCharacterization20261113

open Set Filter Helpers
open scoped Topology ENNReal ZeroAtInfty InnerProductSpace ComplexOrder

namespace Helpers.KernelModelPrototype


open Set
open scoped InnerProductSpace ComplexOrder

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- For [an irreducible nondegenerate representation](hyp:π) and [a vector in its
Hilbert space](hyp:ξ), the [positive coefficient functional](goal) assigns to each algebra
element the inner product of the vector with its image under that element. -/
noncomputable def representationVectorFunctional
    (π : HilbertRepresentation.{u, v} A) (ξ : π.H) : A →ₚ[ℂ] ℂ where
  toFun a := inner ℂ ξ (π.ρ a ξ)
  map_add' a b := by
    simp only [map_add, add_apply, inner_add_right]
  map_smul' c a := by
    simp only [map_smul, smul_apply, inner_smul_right, smul_eq_mul, RingHom.id_apply]
  monotone' a b hab := by
    apply sub_nonneg.mp
    rw [← inner_sub_right, ← sub_apply, ← map_sub]
    obtain ⟨c, hc⟩ :=
      CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hab)
    rw [hc, map_mul, map_star, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rw [inner_self_eq_norm_sq_to_K]
    positivity

/-- The coefficient functional associated with a representation and a vector, evaluated at
an algebra element, [equals the inner product of that vector with its image under the
represented element](goal). -/
-- keep: This GNS coefficient identity supports later vector-state arguments.
theorem representationVectorFunctional_apply
    (π : HilbertRepresentation.{u, v} A) (ξ : π.H) (a : A) :
    representationVectorFunctional π ξ a = inner ℂ ξ (π.ρ a ξ) := rfl

/-- For [a representation](hyp:π) and [a vector in its Hilbert space](hyp:ξ), the
[complex linear orbit map](goal) sends each algebra element to its action on the vector. -/
noncomputable def orbitLinearMap (π : HilbertRepresentation.{u, v} A) (ξ : π.H) : A →ₗ[ℂ] π.H where
  toFun a := π.ρ a ξ
  map_add' a b := by simp only [map_add, add_apply]
  map_smul' c a := by simp only [map_smul, smul_apply, RingHom.id_apply]

/-- For [a representation](hyp:π) and [a vector in its Hilbert space](hyp:ξ), the
[linear map from the associated algebraic GNS space to the representation space](goal)
sends the class of an algebra element to that element's action on the vector. -/
noncomputable def preGNSOrbitMap (π : HilbertRepresentation.{u, v} A) (ξ : π.H) :
    (representationVectorFunctional π ξ).PreGNS →ₗ[ℂ] π.H :=
  (orbitLinearMap π ξ).comp (representationVectorFunctional π ξ).ofPreGNS.toLinearMap

/-- For every element of the algebraic GNS space associated with a representation and a
vector, [the norm of its orbit-map image equals its original seminorm](goal). -/
theorem preGNSOrbitMap_norm (π : HilbertRepresentation.{u, v} A) (ξ : π.H)
    (b : (representationVectorFunctional π ξ).PreGNS) :
    ‖preGNSOrbitMap π ξ b‖ = ‖b‖ := by
  let f := representationVectorFunctional π ξ
  let a := f.ofPreGNS b
  have hinner : f (star a * a) = inner ℂ (π.ρ a ξ) (π.ρ a ξ) := by
    change inner ℂ ξ (π.ρ (star a * a) ξ) = _
    rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  change ‖π.ρ a ξ‖ = ‖b‖
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (π.ρ a ξ),
    norm_eq_sqrt_re_inner (𝕜 := ℂ) b,
    PositiveLinearMap.preGNS_inner_def]
  simpa [f, a] using congrArg Real.sqrt (congrArg Complex.re hinner.symm)

omit [PartialOrder A] [StarOrderedRing A] in
/-- If [a vector is nonzero](hyp:hξ) in an irreducible nondegenerate representation,
[the closure of its algebraic orbit is the entire representation space](goal). -/
theorem orbitRange_topologicalClosure_eq_top (π : HilbertRepresentation.{u, v} A)
    (ξ : π.H) (hξ : ξ ≠ 0) :
    (LinearMap.range (orbitLinearMap π ξ)).topologicalClosure = ⊤ := by
  classical
  let R : Submodule ℂ π.H := LinearMap.range (orbitLinearMap π ξ)
  have hRne : R ≠ ⊥ := by
    intro hR
    let F : π.H →L[ℂ] ℂ := innerSL ℂ ξ
    have hall : ∀ b : A, π.ρ b ξ = 0 := by
      intro b
      by_contra hb
      have hmem : π.ρ b ξ ∈ R := ⟨b, rfl⟩
      have hzero : π.ρ b ξ ∈ (⊥ : Submodule ℂ π.H) := by
        simpa [hR] using hmem
      exact hb (by simpa using hzero)
    have horth : ∀ a x, F (π.ρ a x) = 0 := by
      intro a x
      have hstar : π.ρ (star a) ξ = 0 := hall (star a)
      change inner ℂ ξ (π.ρ a x) = 0
      rw [← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, ← map_star, hstar, inner_zero_left]
    let S : Submodule ℂ π.H :=
      Submodule.span ℂ (Set.range fun p : A × π.H ↦ π.ρ p.1 p.2)
    have hS : S ≤ F.ker := by
      apply Submodule.span_le.2
      rintro y ⟨⟨a, x⟩, rfl⟩
      exact horth a x
    have hclosure : S.topologicalClosure ≤ F.ker :=
      Submodule.topologicalClosure_minimal S hS F.isClosed_ker
    have hξS : ξ ∈ S.topologicalClosure := by
      change ξ ∈ (Submodule.span ℂ
        (Set.range fun p : A × π.H ↦ π.ρ p.1 p.2)).topologicalClosure
      rw [π.nondegenerate]
      exact Submodule.mem_top
    have hFξ : F ξ = 0 := hclosure hξS
    have hzero : inner ℂ ξ ξ = 0 := by
      change inner ℂ ξ ξ = 0 at hFξ
      exact hFξ
    exact hξ (inner_self_eq_zero.mp hzero)
  have hmap (a : A) : R.map (π.ρ a).toLinearMap ≤ R := by
    rintro y ⟨z, ⟨b, rfl⟩, rfl⟩
    refine ⟨a * b, ?_⟩
    simp [orbitLinearMap, map_mul, mul_apply_eq_comp]
  have hinv : ∀ (a : A) (x : π.H), x ∈ R.topologicalClosure →
      π.ρ a x ∈ R.topologicalClosure := by
    intro a x hx
    exact ((R.topologicalClosure_map (π.ρ a)).trans
      (Submodule.topologicalClosure_mono (hmap a))) ⟨x, hx, rfl⟩
  have hclosed : IsClosed (R.topologicalClosure : Set π.H) :=
    Submodule.isClosed_topologicalClosure R
  rcases π.irreducible R.topologicalClosure hclosed hinv with hbot | htop
  · have hle : R ≤ (⊥ : Submodule ℂ π.H) := by
      rw [← hbot]
      exact Submodule.le_topologicalClosure R
    exact False.elim (hRne (bot_unique hle))
  · exact htop

/-- If [the chosen vector is nonzero](hyp:hξ) in an irreducible nondegenerate representation,
[the map from its algebraic GNS space to the representation space has dense range](goal). -/
theorem preGNSOrbitMap_denseRange (π : HilbertRepresentation.{u, v} A)
    (ξ : π.H) (hξ : ξ ≠ 0) : DenseRange (preGNSOrbitMap π ξ) := by
  let f := representationVectorFunctional π ξ
  have hrange : Set.range (preGNSOrbitMap π ξ) = Set.range (orbitLinearMap π ξ) := by
    ext y
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨f.ofPreGNS b, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨f.toPreGNS a, by simp [f, preGNSOrbitMap, orbitLinearMap]⟩
  change Dense (Set.range (preGNSOrbitMap π ξ))
  rw [hrange]
  change Dense (LinearMap.range (orbitLinearMap π ξ) : Set π.H)
  rw [dense_iff_closure_eq]
  simpa only [Submodule.topologicalClosure_coe, Submodule.top_coe] using
    congrArg (fun S : Submodule ℂ π.H ↦ (S : Set π.H))
      (orbitRange_topologicalClosure_eq_top π ξ hξ)

/-- For [a representation](hyp:π) and [a vector in its Hilbert space](hyp:ξ), the
[bounded complex linear orbit map](goal) sends the class of an algebra element in the
associated algebraic GNS space to its action on the vector. -/
noncomputable def preGNSOrbitCLM (π : HilbertRepresentation.{u, v} A) (ξ : π.H) :
    (representationVectorFunctional π ξ).PreGNS →L[ℂ] π.H :=
  (preGNSOrbitMap π ξ).mkContinuous 1 (by
    intro b
    rw [preGNSOrbitMap_norm]
    simp)

/-- For any representation and vector, [the bounded orbit map from the associated
algebraic GNS space preserves distances](goal). -/
theorem preGNSOrbitCLM_isometry (π : HilbertRepresentation.{u, v} A) (ξ : π.H) :
    Isometry (preGNSOrbitCLM π ξ) := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (preGNSOrbitMap π ξ x) (preGNSOrbitMap π ξ y) = dist x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, preGNSOrbitMap_norm]

/-- For [a representation](hyp:π) and [a vector in its Hilbert space](hyp:ξ), the
[completed orbit map](goal) is the continuous linear extension of the algebraic orbit map
to the associated GNS Hilbert space. -/
noncomputable def preGNSOrbitExtension (π : HilbertRepresentation.{u, v} A) (ξ : π.H) :
    (representationVectorFunctional π ξ).GNS →L[ℂ] π.H :=
  (preGNSOrbitCLM π ξ).fromCompletion

/-- For any representation and vector, [the extended orbit map from the associated
GNS Hilbert space to the original representation space preserves distances](goal). -/
theorem preGNSOrbitExtension_isometry (π : HilbertRepresentation.{u, v} A) (ξ : π.H) :
    Isometry (preGNSOrbitExtension π ξ) := by
  simpa [preGNSOrbitExtension, ContinuousLinearMap.coe_fromCompletion] using
    (preGNSOrbitCLM_isometry π ξ).completion_extension

/-- If [the chosen vector is nonzero](hyp:hξ) in an irreducible nondegenerate representation,
[the extended map from its GNS Hilbert space has dense range in the representation space](goal). -/
theorem preGNSOrbitExtension_denseRange (π : HilbertRepresentation.{u, v} A)
    (ξ : π.H) (hξ : ξ ≠ 0) : DenseRange (preGNSOrbitExtension π ξ) := by
  apply Dense.mono ?_ (preGNSOrbitMap_denseRange π ξ hξ)
  rintro y ⟨b, rfl⟩
  refine ⟨(b : (representationVectorFunctional π ξ).GNS), ?_⟩
  simp [preGNSOrbitExtension, preGNSOrbitCLM]

/-- If [the chosen vector is nonzero](hyp:hξ) in an irreducible nondegenerate representation,
[every vector in the representation space is the image of a vector in the associated
GNS Hilbert space under the extended orbit map](goal). -/
theorem preGNSOrbitExtension_surjective (π : HilbertRepresentation.{u, v} A)
    (ξ : π.H) (hξ : ξ ≠ 0) : Function.Surjective (preGNSOrbitExtension π ξ) := by
  have hclosed : IsClosed (Set.range (preGNSOrbitExtension π ξ)) :=
    (preGNSOrbitExtension_isometry π ξ).isClosedEmbedding.isClosed_range
  have hrange : Set.range (preGNSOrbitExtension π ξ) = Set.univ := by
    rw [← hclosed.closure_eq]
    exact (preGNSOrbitExtension_denseRange π ξ hξ).closure_eq
  intro y
  have hy : y ∈ Set.range (preGNSOrbitExtension π ξ) := by
    rw [hrange]
    simp
  rcases hy with ⟨x, hx⟩
  exact ⟨x, hx⟩

/-- For [an irreducible nondegenerate representation](hyp:π), [a vector in its Hilbert
space](hyp:ξ), and [the assumption that this vector is nonzero](hyp:hξ), the
[unitary identification of its GNS Hilbert space with the original representation space](goal)
is obtained by [taking the underlying linear map of the completed orbit map](step:1) and
[viewing this surjective distance-preserving map as a unitary equivalence](step:2). -/
noncomputable def gnsOrbitUnitary (π : HilbertRepresentation.{u, v} A) (ξ : π.H)
    (hξ : ξ ≠ 0) :
    (representationVectorFunctional π ξ).GNS ≃ₗᵢ[ℂ] π.H := by
  let L := (preGNSOrbitExtension π ξ).toLinearMap
  exact LinearIsometryEquiv.ofSurjective
    (L.toLinearIsometry (preGNSOrbitExtension_isometry π ξ))
    (preGNSOrbitExtension_surjective π ξ hξ)

omit [PartialOrder A] [StarOrderedRing A] in
/-- Given [a representation](hyp:π) and [a complex linear distance-preserving bijection
from another Hilbert space to its representation space](hyp:e), the
[transported operator representation](goal) acts by moving a vector to the original space,
applying the original operator, and moving the result back. -/
noncomputable def transportRepresentationHom
    (π : HilbertRepresentation.{u, v} A) {K : Type w}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : K ≃ₗᵢ[ℂ] π.H) : A →⋆ₙₐ[ℂ] (K →L[ℂ] K) :=
  (e.symm.conjStarAlgEquiv.toNonUnitalStarAlgHom).comp π.ρ

omit [PartialOrder A] [StarOrderedRing A] in
/-- Evaluating the transported representation at an algebra element and a vector
[gives the result of moving the vector through the unitary identification, applying the
original representation, and moving back through the inverse identification](goal). -/
@[simp]
theorem transportRepresentationHom_apply
    (π : HilbertRepresentation.{u, v} A) {K : Type w}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : K ≃ₗᵢ[ℂ] π.H) (a : A) (x : K) :
    transportRepresentationHom π e a x = e.symm (π.ρ a (e x)) := by
  simp [transportRepresentationHom]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Given [an irreducible nondegenerate representation](hyp:π), [a complex linear
distance-preserving bijection from another Hilbert space to its representation space](hyp:e),
and [the assumption that the new space contains distinct vectors](hyp:hK), the
[transported irreducible nondegenerate representation](goal) acts on the new space by
conjugating each original operator through this bijection. -/
noncomputable def transportRepresentation
    (π : HilbertRepresentation.{u, v} A) {K : Type w}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : K ≃ₗᵢ[ℂ] π.H) (hK : Nontrivial K) :
    HilbertRepresentation.{u, w} A := by
  classical
  let ρ := transportRepresentationHom π e
  have hact (a : A) (x : K) : e (ρ a x) = π.ρ a (e x) := by
    simp [ρ]
  let T : Submodule ℂ π.H :=
    Submodule.span ℂ (Set.range fun p : A × π.H ↦ π.ρ p.1 p.2)
  let S : Submodule ℂ K :=
    Submodule.span ℂ (Set.range fun p : A × K ↦ ρ p.1 p.2)
  have hgens :
      e.symm.toLinearIsometry.toLinearMap ''
        Set.range (fun p : A × π.H ↦ π.ρ p.1 p.2) =
        Set.range (fun p : A × K ↦ ρ p.1 p.2) := by
    ext z
    constructor
    · rintro ⟨y, ⟨⟨a, x⟩, rfl⟩, rfl⟩
      refine ⟨⟨a, e.symm x⟩, ?_⟩
      apply e.injective
      simpa using hact a (e.symm x)
    · rintro ⟨⟨a, x⟩, rfl⟩
      refine ⟨π.ρ a (e x), ⟨⟨a, e x⟩, rfl⟩, ?_⟩
      simp [ρ]
  have hspan : T.map e.symm.toLinearIsometry.toLinearMap = S := by
    change (Submodule.span ℂ _).map e.symm.toLinearIsometry.toLinearMap = _
    rw [Submodule.map_span, hgens]
  have hT : T.topologicalClosure = ⊤ := by
    simpa [T] using π.nondegenerate
  have hS : S.topologicalClosure = ⊤ := by
    have h := DenseRange.topologicalClosure_map_submodule
      (f := e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      (e.symm.surjective.denseRange) hT
    change (T.map e.symm.toLinearIsometry.toLinearMap).topologicalClosure = ⊤ at h
    rw [hspan] at h
    exact h
  refine {
    H := K
    ρ := ρ
    nontrivial := hK
    nondegenerate := hS
    irreducible := ?_
  }
  intro W hWclosed hWinvariant
  let Wπ : Submodule ℂ π.H := W.map e.toLinearIsometry.toLinearMap
  have hWcoe : (Wπ : Set π.H) = e.symm ⁻¹' (W : Set K) := by
    ext y
    simp only [Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, hxy⟩
      change e x = y at hxy
      subst y
      simpa using hx
    · intro hy
      exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
  have hWπclosed : IsClosed (Wπ : Set π.H) := by
    rw [hWcoe]
    exact hWclosed.preimage e.symm.continuous
  have hWπinvariant : ∀ (a : A) (y : π.H), y ∈ Wπ → π.ρ a y ∈ Wπ := by
    intro a y hy
    change y ∈ W.map e.toLinearIsometry.toLinearMap at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨ρ a x, hWinvariant a x hx, hact a x⟩
  have hinj : Function.Injective (fun V : Submodule ℂ K ↦
      V.map e.toLinearIsometry.toLinearMap) :=
    Submodule.map_injective_of_injective e.injective
  rcases π.irreducible Wπ hWπclosed hWπinvariant with hbot | htop
  · left
    apply hinj
    simpa [Wπ] using hbot
  · right
    apply hinj
    have hmaptop : (⊤ : Submodule ℂ K).map e.toLinearIsometry.toLinearMap = ⊤ := by
      rw [Submodule.map_top]
      exact LinearMap.range_eq_top.mpr e.surjective
    change W.map e.toLinearIsometry.toLinearMap =
      (⊤ : Submodule ℂ K).map e.toLinearIsometry.toLinearMap
    rw [hmaptop]
    simpa [Wπ] using htop

omit [PartialOrder A] [StarOrderedRing A] in
/-- Assuming [the new Hilbert space contains distinct vectors](hyp:hK),
[the transported representation acts on an algebra element and a vector by moving the
vector to the original space, applying the original operator, and moving back](goal). -/
@[simp]
theorem transportRepresentation_apply
    (π : HilbertRepresentation.{u, v} A) {K : Type w}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : K ≃ₗᵢ[ℂ] π.H) (hK : Nontrivial K) (a : A) (x : K) :
    (transportRepresentation π e hK).ρ a x = e.symm (π.ρ a (e x)) := by
  rfl

omit [PartialOrder A] [StarOrderedRing A] in
/-- For [a complex inner product space](hyp:E), the [inner product on its copy in a larger
type universe](goal) is the original inner product applied to the corresponding vectors. -/
@[instance_reducible]
noncomputable def uliftInnerProductSpace (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] : InnerProductSpace ℂ (ULift.{w} E) where
  inner x y := inner ℂ x.down y.down
  norm_sq_eq_re_inner x := by
    exact norm_sq_eq_re_inner (𝕜 := ℂ) x.down
  conj_inner_symm x y := inner_conj_symm (𝕜 := ℂ) x.down y.down
  add_left x y z := inner_add_left (𝕜 := ℂ) x.down y.down z.down
  smul_left x y r := inner_smul_left (𝕜 := ℂ) x.down y.down r

omit [PartialOrder A] [StarOrderedRing A] in
/-- Every irreducible nondegenerate representation [has another such representation with
the same kernel whose Hilbert space lies in any type universe containing the algebra's
universe](goal), regardless of the size of the original Hilbert space. -/
theorem exists_kernel_model
    (π : HilbertRepresentation.{u, v} A) :
    ∃ σ : HilbertRepresentation.{u, max u w} A, σ.kernel = π.kernel := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  letI : Nontrivial π.H := π.nontrivial
  classical
  obtain ⟨ξ, hξ⟩ : ∃ ξ : π.H, ξ ≠ 0 := by
    rcases exists_pair_ne π.H with ⟨x, y, hxy⟩
    exact ⟨x - y, sub_ne_zero.mpr hxy⟩
  let f := representationVectorFunctional π ξ
  let K : Type (max u w) := ULift.{max u w} f.GNS
  letI : InnerProductSpace ℂ K := uliftInnerProductSpace (E := f.GNS)
  let U : K ≃ₗᵢ[ℂ] π.H :=
    (LinearIsometryEquiv.ulift (R := ℂ) (E := f.GNS)).trans
      (gnsOrbitUnitary π ξ hξ)
  have hK : Nontrivial K := by
    rcases exists_pair_ne π.H with ⟨x, y, hxy⟩
    refine ⟨⟨U.symm x, U.symm y, ?_⟩⟩
    intro h
    exact hxy (by simpa using congrArg U h)
  let σ : HilbertRepresentation.{u, max u w} A := transportRepresentation π U hK
  have hunitary : σ.UnitaryEquivalent π := by
    refine ⟨U, ?_⟩
    intro a x
    calc
      U (σ.ρ a x) = U (U.symm (π.ρ a (U x))) := by
        simpa [σ] using congrArg U (transportRepresentation_apply π U hK a x)
      _ = π.ρ a (U x) := U.apply_symm_apply _
  exact ⟨σ, HilbertRepresentation.kernel_eq_of_unitaryEquivalent hunitary⟩




end Helpers.KernelModelPrototype

/-- Every irreducible nondegenerate representation [has a representation with the same
kernel on a Hilbert space in any type universe containing the algebra's universe](goal).

The source Hilbert space may lie in an arbitrary, unrelated universe.
This is a universe-adequacy obligation, not an additional assumption on the algebra:
use a nonzero cyclic vector and complete its orbit quotient of `A`. -/
lemma HilbertRepresentation.exists_kernel_model {A : Type u} [NonUnitalCStarAlgebra A]
    (π : HilbertRepresentation.{u, v} A) :
    ∃ σ : HilbertRepresentation.{u, max u w} A, σ.kernel = π.kernel := by
  exact Helpers.KernelModelPrototype.exists_kernel_model π

/-- The [primitive-spectrum Baire assertion](goal) says that the primitive spectrum of every
complex C*-algebra, with its Jacobson topology, is a Baire space: every countable intersection
of dense open sets is dense.

B. Blackadar (2006), *Operator Algebras*, II.6.5.14,
`blackadar_operator_2006`, DOI 10.1007/3-540-28517-2.
The primitive spectrum of every C*-algebra, with its Jacobson topology, is Baire.
Hilbert carriers are taken in `Type (u + 1)` for `A : Type u`.
`HilbertRepresentation.exists_kernel_model` explicitly supplies every primitive kernel
from any representation universe; this is the full spectrum, not a small-universe subspace. -/
-- @node: lem:primitive-spectrum-baire
def PrimitiveSpectrumBaire : Sort 0 :=
  ∀ (A : Type u) (inst : NonUnitalCStarAlgebra A), -- @realizes A(arbitrary C*-algebra)
    letI := inst
    BaireSpace (Helpers.PrimitiveSpectrum.{u, u + 1} A)

/-- For [a bounded linear operator on a complex inner product space](hyp:T), the
[extended nonnegative trace](goal) is the supremum, over all finite orthonormal families,
of the sums of the nonnegative parts of the real diagonal inner products. -/
noncomputable def positiveOperatorTrace {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (_he : Orthonormal ℂ e),
    ∑ j : Fin n, ENNReal.ofReal (inner ℂ (T (e j)) (e j)).re
  -- @realizes \Tr(unnormalized positive trace, supremum of finite orthonormal sums)

/-- For [an element of a complex C*-algebra](hyp:a) and [a class of irreducible
representations](hyp:t), the [representation trace](goal) is the extended nonnegative trace
of the operator representing that element in a chosen representative of the class. -/
noncomputable def representationTrace {A : Type u} [NonUnitalCStarAlgebra A]
    (a : A) (t : Spectrum A) : ℝ≥0∞ :=
  positiveOperatorTrace ((Quotient.out t).ρ a)

/-- The [Archbold–Somerset trace estimate assertion](goal) says that for every complex
C*-algebra, every convergent net of irreducible representation classes indexed by a nonempty
directed preorder, and every positive algebra element, the supremum of trace sums over
finite sets of limits of the entire net is at most the lower limit of the traces along the net.

R. J. Archbold and D. W. B. Somerset (1993), Theorem 2.4, p. 89,
`archbold_transition_1993`, DOI 10.7146/math.scand.a-12458.
The algebra is arbitrary; no separability restriction is imposed. -/
-- @node: lem:trace-estimate
def ArchboldSomersetTraceEstimate : Sort 0 :=
  ∀ (A : Type u) (inst : NonUnitalCStarAlgebra A),
    letI := inst
    ∀ (ι : Type v) (ord : Preorder ι),
      letI := ord
      IsDirected ι (· ≤ ·) → Nonempty ι →
      ∀ z : ι → Spectrum A, (∃ t, Tendsto z atTop (𝓝 t)) →
      ∀ a : A, Positive a →
        (⨆ F : Finset {t : Spectrum A | Tendsto z atTop (𝓝 t)},
          ∑ t ∈ F, representationTrace a t.1) ≤
          liminf (fun i ↦ representationTrace a (z i)) atTop
      -- @realizes \alpha(arbitrary directed net index, not an ordinal)
      -- @realizes L(all limits of the entire net)
      -- @realizes \pi_i(classes forming the net of irreducible representations)

/-- The [homogeneous local triviality assertion](goal) says that for every separable complex
C*-algebra whose irreducible representations all have the same positive finite dimension,
each point and open neighborhood in its spectrum admit a smaller neighborhood that
[is open](step:1), [contains the point](step:2), [lies in the original neighborhood](step:3),
and [has an associated ideal isomorphic, as a complex algebra with adjoint, to the continuous
matrix-valued functions vanishing at infinity on that smaller neighborhood](step:4).

J. M. G. Fell (1961), Theorem 3.2, `fell_structure_1961`,
DOI 10.1007/BF02545788. Local trivializations of the matrix bundle yield this
neighborhood restriction of the homogeneous-algebra structure theorem. -/
-- @node: lem:homogeneous-local-structure
def FellHomogeneousLocalTriviality : Sort 0 :=
  ∀ (B : Type u) (inst : NonUnitalCStarAlgebra B),
    letI := inst
    Separability B → ∀ n : ℕ, 1 ≤ n → IsHomogeneous B n →
      ∀ (t : Spectrum B) (U : Set (Spectrum B)), IsOpen U → t ∈ U →
        ∃ V : Set (Spectrum B), IsOpen V ∧ t ∈ V ∧ V ⊆ U ∧
          Nonempty ((idealSubalgebra (idealOfSet V) (idealOfSet_isClosed V)) ≃⋆ₐ[ℂ]
            C₀(V, CStarMatrix (Fin n) (Fin n) ℂ))
      -- @realizes n(positive finite homogeneous dimension)

end Papers.LiminaryCharacterization20261113
