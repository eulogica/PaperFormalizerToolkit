module
public import Papers.PedersenFellMooreRanks.Helpers.MaximalCStarTensorProduct
public import Papers.PedersenFellMooreRanks.Helpers.StarHomFamily
public import Papers.LiminaryCharacterization20261113.Helpers.IdealRepresentationExtension

/-!
# Irreducible representations of a maximal tensor product

The maximal tensor product of two C*-algebras A and B, not necessarily unital, is a closed ideal
of the maximal tensor product of their unitizations. An irreducible representation of an ideal
extends to the whole algebra. Restricting the extension to the two factors gives nondegenerate
representations of A and B on the same space, with commuting ranges, whose products are the
values of the given representation at elementary tensors.
-/

@[expose] public section

universe u v w
set_option backward.isDefEq.respectTransparency false
namespace Papers.PedersenFellMooreRanks

open Set Filter Topology
open scoped TensorProduct CStarAlgebra

namespace NonUnitalTensorModel

variable {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The [canonical map of the unitization of A into the ambient algebra](goal) sends x to x ⊗ 1. -/
noncomputable def leftUnital : Unitization ℂ A →⋆ₐ[ℂ] Ambient (A := A) (B := B) where
  toFun x := GroupApproximation.CStarTensor.maxTensorIn (Unitization ℂ A) (Unitization ℂ B)
    (x ⊗ₜ[ℂ] 1)
  map_one' := by rw [← Algebra.TensorProduct.one_def, map_one]
  map_mul' x y := by rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  map_zero' := by rw [TensorProduct.zero_tmul, map_zero]
  map_add' x y := by rw [TensorProduct.add_tmul, map_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', map_smul,
      ← Algebra.TensorProduct.one_def, map_one, Algebra.algebraMap_eq_smul_one]
  map_star' x := by rw [← map_star, TensorProduct.star_tmul, star_one]

/-- The [canonical map of the unitization of B into the ambient algebra](goal) sends y to 1 ⊗ y. -/
noncomputable def rightUnital : Unitization ℂ B →⋆ₐ[ℂ] Ambient (A := A) (B := B) where
  toFun y := GroupApproximation.CStarTensor.maxTensorIn (Unitization ℂ A) (Unitization ℂ B)
    (1 ⊗ₜ[ℂ] y)
  map_one' := by rw [← Algebra.TensorProduct.one_def, map_one]
  map_mul' x y := by rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  map_zero' := by rw [TensorProduct.tmul_zero, map_zero]
  map_add' x y := by rw [TensorProduct.tmul_add, map_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, map_smul,
      ← Algebra.TensorProduct.one_def, map_one, Algebra.algebraMap_eq_smul_one]
  map_star' x := by rw [← map_star, TensorProduct.star_tmul, star_one]

/-- [The two canonical maps have commuting ranges, and their products are the elementary
tensors](goal). -/
lemma leftUnital_mul_rightUnital (x : Unitization ℂ A) (y : Unitization ℂ B) :
    leftUnital x * rightUnital y =
        GroupApproximation.CStarTensor.maxTensorIn (Unitization ℂ A) (Unitization ℂ B)
          (x ⊗ₜ[ℂ] y) ∧
      rightUnital y * leftUnital x =
        GroupApproximation.CStarTensor.maxTensorIn (Unitization ℂ A) (Unitization ℂ B)
          (x ⊗ₜ[ℂ] y) := by
  let j := GroupApproximation.CStarTensor.maxTensorIn (Unitization ℂ A) (Unitization ℂ B)
  constructor
  · change j (x ⊗ₜ[ℂ] 1) * j (1 ⊗ₜ[ℂ] y) = _
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  · change j (1 ⊗ₜ[ℂ] y) * j (x ⊗ₜ[ℂ] 1) = _
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- [The elementary tensor map is jointly continuous](goal). -/
lemma continuous_elementary :
    Continuous fun p : A × B ↦ elementary (A := A) (B := B) p.1 p.2 := by
  refine Continuous.subtype_mk (f := fun p : A × B ↦ raw (A := A) (B := B) p.1 p.2) ?_ _
  have h1 (p : A × B) : raw (A := A) (B := B) p.1 p.2 =
      leftUnital (p.1 : Unitization ℂ A) * rightUnital (p.2 : Unitization ℂ B) :=
    (leftUnital_mul_rightUnital _ _).1.symm
  simp only [h1]
  have h2 : Continuous (leftUnital (A := A) (B := B)) := map_continuous _
  have h3 : Continuous (rightUnital (A := A) (B := B)) := map_continuous _
  have h4 : Continuous fun a : A ↦ (a : Unitization ℂ A) :=
    (Unitization.isometry_inr (𝕜 := ℂ)).continuous
  have h5 : Continuous fun b : B ↦ (b : Unitization ℂ B) :=
    (Unitization.isometry_inr (𝕜 := ℂ)).continuous
  exact (h2.comp (h4.comp continuous_fst)).mul (h3.comp (h5.comp continuous_snd))

/-- [The unitization of a C*-algebra contains the algebra as an ideal: a product with an element of
the algebra lies in the algebra](goal). -/
lemma exists_inr_eq_mul {C : Type*} [NonUnitalCStarAlgebra C] (x : Unitization ℂ C) (c : C) :
    (∃ d : C, x * (c : Unitization ℂ C) = (d : Unitization ℂ C)) ∧
      ∃ d : C, (c : Unitization ℂ C) * x = (d : Unitization ℂ C) := by
  constructor
  · refine ⟨(x * (c : Unitization ℂ C)).snd, Unitization.ext ?_ rfl⟩
    simp
  · refine ⟨((c : Unitization ℂ C) * x).snd, Unitization.ext ?_ rfl⟩
    simp

/-- [The closed span of the elementary tensors absorbs products from both sides](goal). -/
lemma mul_mem_closedSpan (z : Ambient (A := A) (B := B)) {x : Ambient (A := A) (B := B)}
    (hx : x ∈ closedSpan (A := A) (B := B)) :
    z * x ∈ closedSpan (A := A) (B := B) ∧ x * z ∈ closedSpan (A := A) (B := B) := by
  have hcl : IsClosed (closedSpan (A := A) (B := B) : Set (Ambient (A := A) (B := B))) :=
    closedSpan_isClosed
  -- Elementary tensors on both sides.
  have h1 (p : Unitization ℂ A) (q : Unitization ℂ B) (a : A) (b : B) :
      GroupApproximation.CStarTensor.maxTensorIn (Unitization ℂ A) (Unitization ℂ B)
          (p ⊗ₜ[ℂ] q) * raw a b ∈ closedSpan (A := A) (B := B) ∧
        raw a b * GroupApproximation.CStarTensor.maxTensorIn (Unitization ℂ A) (Unitization ℂ B)
          (p ⊗ₜ[ℂ] q) ∈ closedSpan (A := A) (B := B) := by
    obtain ⟨⟨a1, ha1⟩, a2, ha2⟩ := exists_inr_eq_mul p a
    obtain ⟨⟨b1, hb1⟩, b2, hb2⟩ := exists_inr_eq_mul q b
    unfold raw
    rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, ha1, ha2, hb1, hb2]
    exact ⟨raw_mem_closedSpan a1 b1, raw_mem_closedSpan a2 b2⟩
  -- General elements on the left factor, elementary tensors on the right.
  have h2 (a : A) (b : B) : z * raw a b ∈ closedSpan (A := A) (B := B) ∧
      raw a b * z ∈ closedSpan (A := A) (B := B) := by
    refine (GroupApproximation.CStarTensor.denseRange_maxTensorIn (A := Unitization ℂ A)
      (B := Unitization ℂ B)).induction_on (p := fun z ↦
        z * raw a b ∈ closedSpan (A := A) (B := B) ∧
          raw a b * z ∈ closedSpan (A := A) (B := B)) z ?_ fun t ↦ ?_
    · exact (hcl.preimage (continuous_id.mul continuous_const)).inter
        (hcl.preimage (continuous_const.mul continuous_id))
    · induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, zero_mul, mul_zero, zero_mem, and_self]
      | tmul p q => exact h1 p q a b
      | add s t hs ht =>
        rw [map_add, add_mul, mul_add]
        exact ⟨add_mem hs.1 ht.1, add_mem hs.2 ht.2⟩
  have h3 (y : Ambient (A := A) (B := B))
      (hy : y ∈ Submodule.span ℂ (Set.range (fun ab : A × B ↦ raw ab.1 ab.2))) :
      z * y ∈ closedSpan (A := A) (B := B) ∧ y * z ∈ closedSpan (A := A) (B := B) := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨ab, rfl⟩ := hy
      exact h2 ab.1 ab.2
    | zero => simp only [zero_mul, mul_zero, zero_mem, and_self]
    | add y y' h h' i1 i2 =>
      rw [mul_add, add_mul]
      exact ⟨add_mem i1.1 i2.1, add_mem i1.2 i2.2⟩
    | smul c y h i1 =>
      rw [mul_smul_comm, smul_mul_assoc]
      exact ⟨SMulMemClass.smul_mem c i1.1, SMulMemClass.smul_mem c i1.2⟩
  have h4 : (closedSpan (A := A) (B := B) : Set (Ambient (A := A) (B := B))) ⊆
      {x | z * x ∈ closedSpan (A := A) (B := B) ∧ x * z ∈ closedSpan (A := A) (B := B)} :=
    closure_minimal (fun y hy ↦ h3 y hy)
      ((hcl.preimage (continuous_const.mul continuous_id)).inter
        (hcl.preimage (continuous_id.mul continuous_const)))
  exact h4 hx

/-- The [closed span of the elementary tensors as a two-sided ideal](goal) of the maximal tensor
product of the unitizations. -/
noncomputable def ideal : TwoSidedIdeal (Ambient (A := A) (B := B)) :=
  TwoSidedIdeal.mk' (closedSpan (A := A) (B := B) : Set (Ambient (A := A) (B := B)))
    (zero_mem (closedSpan (A := A) (B := B))) (fun hx hy ↦ add_mem hx hy)
    (fun hx ↦ neg_mem hx) (fun hy ↦ (mul_mem_closedSpan _ hy).1)
    (fun hx ↦ (mul_mem_closedSpan _ hx).2)

/-- [An element lies in the ideal exactly when it lies in the closed span](goal). -/
lemma mem_ideal {x : Ambient (A := A) (B := B)} :
    x ∈ ideal (A := A) (B := B) ↔ x ∈ closedSpan (A := A) (B := B) :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-- [The ideal is closed](goal). -/
lemma isClosed_ideal :
    IsClosed ((ideal (A := A) (B := B) : TwoSidedIdeal _) : Set (Ambient (A := A) (B := B))) := by
  have h1 : ((ideal (A := A) (B := B) : TwoSidedIdeal _) : Set (Ambient (A := A) (B := B))) =
      closedSpan (A := A) (B := B) := Set.ext fun _ ↦ mem_ideal
  rw [h1]
  exact closedSpan_isClosed

end NonUnitalTensorModel

/-- For [an irreducible representation τ of a C*-algebra](hyp:τ) and [a surjective *-homomorphism i
onto that algebra](hyp:hi), the [composition of τ with i](goal) is an irreducible representation. -/
noncomputable def pullbackSurjective {C : Type u} {D : Type v} [NonUnitalCStarAlgebra C]
    [NonUnitalCStarAlgebra D] (τ : IrreducibleHilbertRepresentation.{u, w} C)
    (i : D →⋆ₙₐ[ℂ] C) (hi : Function.Surjective i) :
    Papers.LiminaryCharacterization20261113.Helpers.HilbertRepresentation.{v, w} D where
  H := τ.1.H
  ρ := τ.1.ρ.comp i
  nontrivial := τ.2.1
  nondegenerate := by
    refine top_le_iff.mp ?_
    rw [← τ.1.nondegenerate]
    refine Submodule.topologicalClosure_mono (iSup_le fun a ↦ ?_)
    rintro _ ⟨ξ, rfl⟩
    obtain ⟨y, rfl⟩ := hi a
    exact Submodule.subset_span ⟨(y, ξ), rfl⟩
  irreducible W hW h := τ.2.2 W hW fun a x hx ↦ by
    obtain ⟨y, rfl⟩ := hi a
    exact h y x hx

/-- [A closed subspace](hyp:hV) [that contains the ranges of all operators at elementary
tensors](hyp:h) in a nondegenerate representation of the maximal tensor product [is the whole
space](goal). -/
lemma eq_top_of_elementary_mem {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B]
    (τ : HilbertRepresentation.{max u v, w} (MaximalCStarTensorProduct (A := A) (B := B)))
    (V : Submodule ℂ τ.H) (hV : IsClosed (V : Set τ.H))
    (h : ∀ a b ξ, τ.ρ (maximalCStarTensorProductElementary a b) ξ ∈ V) : V = ⊤ := by
  refine top_le_iff.mp ?_
  rw [← τ.nondegenerate]
  refine Submodule.topologicalClosure_minimal _ (iSup_le fun m ↦ ?_) hV
  rintro _ ⟨ξ, rfl⟩
  have h4 : IsClosed {m : MaximalCStarTensorProduct (A := A) (B := B) | τ.ρ m ξ ∈ V} :=
    hV.preimage (continuous_starHom_apply τ.ρ ξ)
  have h5 (x : MaximalCStarTensorProduct (A := A) (B := B)) (hx : x ∈ Submodule.span ℂ
      (Set.range (fun ab : A × B ↦ maximalCStarTensorProductElementary ab.1 ab.2))) :
      τ.ρ x ξ ∈ V := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ab, rfl⟩ := hx
      exact h ab.1 ab.2 ξ
    | zero =>
      rw [map_zero]
      exact V.zero_mem
    | add x y hx hy ihx ihy =>
      rw [map_add]
      exact V.add_mem ihx ihy
    | smul c x hx ih =>
      rw [map_smul]
      exact V.smul_mem c ih
  exact closure_minimal (fun x hx ↦ h5 x hx) h4
    ((maximalCStarTensorProductData (A := A) (B := B)).dense_span.closure_eq.symm ▸ mem_univ m)

open NonUnitalTensorModel in
/-- [For every irreducible representation τ of the maximal tensor product of A and B](hyp:τ) [there
are representations φ of A and ψ of B on the same Hilbert space with
τ(a ⊗ b) = φ(a)ψ(b) = ψ(b)φ(a)](goal). -/
lemma exists_factors {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B]
    (τ : IrreducibleHilbertRepresentation.{max u v, w}
      (MaximalCStarTensorProduct (A := A) (B := B))) :
    ∃ (φ : A →⋆ₙₐ[ℂ] (τ.1.H →L[ℂ] τ.1.H)) (ψ : B →⋆ₙₐ[ℂ] (τ.1.H →L[ℂ] τ.1.H)),
      (∀ a b, φ a * ψ b = τ.1.ρ (maximalCStarTensorProductElementary a b)) ∧
      ∀ a b, ψ b * φ a = τ.1.ρ (maximalCStarTensorProductElementary a b) := by
  let I := ideal (A := A) (B := B)
  have hI : IsClosed (I : Set (Ambient (A := A) (B := B))) := isClosed_ideal
  let J := Papers.LiminaryCharacterization20261113.Helpers.idealSubalgebra I hI
  let i : J →⋆ₙₐ[ℂ] closedSpan (A := A) (B := B) :=
    { toFun := fun x ↦ ⟨x, mem_ideal.mp x.2⟩
      map_smul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_star' := fun _ ↦ rfl }
  have hi (x : closedSpan (A := A) (B := B)) : ∃ y : J, i y = x := ⟨⟨x, mem_ideal.mpr x.2⟩, rfl⟩
  let σ := pullbackSurjective.{max u v, max u v, w} (C := closedSpan (A := A) (B := B)) τ i hi
  let T : Ambient (A := A) (B := B) →⋆ₙₐ[ℂ] (τ.1.H →L[ℂ] τ.1.H) :=
    Papers.LiminaryCharacterization20261113.Helpers.idealExtensionStarAlgHom I hI σ
  have hT (a : A) (b : B) : T (raw a b) = τ.1.ρ (maximalCStarTensorProductElementary a b) :=
    Papers.LiminaryCharacterization20261113.Helpers.idealExtensionStarAlgHom_on_ideal I hI σ
      ⟨raw a b, mem_ideal.mpr (raw_mem_closedSpan a b)⟩
  refine ⟨T.comp ((leftUnital (A := A) (B := B)).toNonUnitalStarAlgHom.comp
      (Unitization.inrNonUnitalStarAlgHom ℂ A)),
    T.comp ((rightUnital (A := A) (B := B)).toNonUnitalStarAlgHom.comp
      (Unitization.inrNonUnitalStarAlgHom ℂ B)), fun a b ↦ ?_, fun a b ↦ ?_⟩
  · rw [← hT]
    refine (map_mul T (leftUnital (a : Unitization ℂ A))
      (rightUnital (b : Unitization ℂ B))).symm.trans ?_
    exact congrArg T (leftUnital_mul_rightUnital _ _).1
  · rw [← hT]
    refine (map_mul T (rightUnital (b : Unitization ℂ B))
      (leftUnital (a : Unitization ℂ A))).symm.trans ?_
    exact congrArg T (leftUnital_mul_rightUnital _ _).2

/-- [Every irreducible representation τ of the maximal tensor product of A and B](hyp:τ) [is given
by nondegenerate representations φ of A and ψ of B on the same Hilbert space, with commuting
ranges, by the formula τ(a ⊗ b) = φ(a)ψ(b)](goal). -/
theorem exists_commuting_factors {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B]
    (τ : IrreducibleHilbertRepresentation.{max u v, w}
      (MaximalCStarTensorProduct (A := A) (B := B))) :
    ∃ (φ : A →⋆ₙₐ[ℂ] (τ.1.H →L[ℂ] τ.1.H)) (ψ : B →⋆ₙₐ[ℂ] (τ.1.H →L[ℂ] τ.1.H)),
      (∀ a b, φ a * ψ b = ψ b * φ a) ∧
      (∀ a b, τ.1.ρ (maximalCStarTensorProductElementary a b) = φ a * ψ b) ∧
      (⨆ a, LinearMap.range (φ a).toLinearMap).topologicalClosure = ⊤ ∧
      (⨆ b, LinearMap.range (ψ b).toLinearMap).topologicalClosure = ⊤ := by
  obtain ⟨φ, ψ, h1, h2⟩ := exists_factors τ
  refine ⟨φ, ψ, fun a b ↦ (h1 a b).trans (h2 a b).symm, fun a b ↦ (h1 a b).symm, ?_, ?_⟩
  · refine eq_top_of_elementary_mem τ.1 _ (Submodule.isClosed_topologicalClosure _) fun a b ξ ↦ ?_
    rw [← h1]
    exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem a ⟨ψ b ξ, rfl⟩)
  · refine eq_top_of_elementary_mem τ.1 _ (Submodule.isClosed_topologicalClosure _) fun a b ξ ↦ ?_
    rw [← h2]
    exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem b ⟨φ a ξ, rfl⟩)

/-- Let [f be a continuous map of two variables](hyp:hf) [whose values span a dense
subspace](hyp:hspan). [A linear subspace D that contains f(a, b) for all a and b in two dense
sets](hyp:hS,hT,h) [is dense](goal). -/
lemma dense_of_apply_mem {A B E : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : A × B → E} (hf : Continuous f)
    (hspan : Dense (Submodule.span ℂ (Set.range f) : Set E)) {S : Set A} {T : Set B}
    (hS : Dense S) (hT : Dense T) (D : Submodule ℂ E) (h : ∀ a ∈ S, ∀ b ∈ T, f (a, b) ∈ D) :
    Dense (D : Set E) := by
  have h1 (p : A × B) : f p ∈ closure (D : Set E) :=
    map_mem_closure hf ((hS.prod hT) p) fun q hq ↦ h q.1 hq.1 q.2 hq.2
  have h3 : Submodule.span ℂ (Set.range f) ≤ D.topologicalClosure := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    exact h1 p
  exact dense_closure.mp (hspan.mono h3)

/-- Let [(πᵢ) be a family of representations of a C*-algebra C that determines the norm of
C](hyp:hπ), and [φᵢ and ψᵢ representations of A and B on the same spaces, with commuting
ranges](hyp:hcomm). [If for all a and b in dense sets there is c in C with πᵢ(c) = φᵢ(a)ψᵢ(b) for
all i](hyp:hS,hT,h), then [some *-homomorphism J from the maximal tensor product of A and B to C
satisfies πᵢ(J(a ⊗ b)) = φᵢ(a)ψᵢ(b) for all i, a and b](goal). -/
theorem exists_starHom_of_commuting_family {A : Type u} {B : Type u} {C : Type u}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C] {I : Type w}
    {H : I → Type u} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] (π : ∀ i, C →⋆ₙₐ[ℂ] (H i →L[ℂ] H i))
    (φ : ∀ i, A →⋆ₙₐ[ℂ] (H i →L[ℂ] H i)) (ψ : ∀ i, B →⋆ₙₐ[ℂ] (H i →L[ℂ] H i))
    (hπ : ∀ (c : C) (r : ℝ), 0 ≤ r → (∀ i, ‖π i c‖ ≤ r) → ‖c‖ ≤ r)
    (hcomm : ∀ i a b, φ i a * ψ i b = ψ i b * φ i a) {S : Set A} {T : Set B} (hS : Dense S)
    (hT : Dense T) (h : ∀ a ∈ S, ∀ b ∈ T, ∃ c, ∀ i, π i c = φ i a * ψ i b) :
    ∃ J : MaximalCStarTensorProduct (A := A) (B := B) →⋆ₙₐ[ℂ] C,
      ∀ i a b, π i (J (maximalCStarTensorProductElementary a b)) = φ i a * ψ i b := by
  choose Φ hΦ _ using fun i ↦ maximalCStarTensorProduct_universal (φ i) (ψ i) (hcomm i)
  let D : Submodule ℂ (MaximalCStarTensorProduct (A := A) (B := B)) :=
    { carrier := {m | ∃ x : C, ∀ i, π i x = Φ i m}
      zero_mem' := ⟨0, fun i ↦ by rw [map_zero, map_zero]⟩
      add_mem' := by
        rintro m n ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨x + y, fun i ↦ by rw [map_add, map_add, hx, hy]⟩
      smul_mem' := by
        rintro z m ⟨x, hx⟩
        exact ⟨z • x, fun i ↦ by rw [map_smul, map_smul, hx]⟩ }
  have hD : Dense (D : Set (MaximalCStarTensorProduct (A := A) (B := B))) :=
    dense_of_apply_mem (f := fun p : A × B ↦
      maximalCStarTensorProductElementary (A := A) (B := B) p.1 p.2)
        NonUnitalTensorModel.continuous_elementary
          (maximalCStarTensorProductData (A := A) (B := B)).dense_span hS hT D fun a ha b hb ↦ by
      obtain ⟨c, hc⟩ := h a ha b hb
      exact ⟨c, fun i ↦ (hc i).trans (hΦ i a b).symm⟩
  obtain ⟨J, hJ⟩ := exists_starHom_of_family π Φ hπ hD fun a ha ↦ ha
  exact ⟨J, fun i a b ↦ (hJ i _).trans (hΦ i a b)⟩

end Papers.PedersenFellMooreRanks
