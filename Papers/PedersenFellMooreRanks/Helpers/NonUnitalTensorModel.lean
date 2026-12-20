module
public import Papers.PedersenFellMooreRanks.Helpers.External.Sauers.Analysis.CStarMaxTensorNorm
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Topology.Algebra.StarSubalgebra
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Nonunital maximal tensor products from unitized unital tensor products

The unital maximal tensor product is the checked paper-owned Sauers port. The closed linear
span of tensors from the two nonunital factors is a C*-subalgebra. Commuting nonunital maps
are unitized, lifted by the proved unital universal property, and restricted to this span.
The scalar coordinate vanishes there, so the restricted lift takes values in the original target.
-/

@[expose] public section

universe u v w
set_option backward.isDefEq.respectTransparency false
namespace Papers.PedersenFellMooreRanks.NonUnitalTensorModel
open Set
open scoped TensorProduct CStarAlgebra
variable {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- For [a nonunital complex C*-algebra A](hyp:A) and [a nonunital complex C*-algebra
B](hyp:B), the [ambient algebra](goal) is the maximal tensor product of their unitizations,
where unitization means adjoining an identity element. -/
abbrev Ambient := GroupApproximation.CStarTensor.MaxTensorProduct
  (Unitization ℂ A) (Unitization ℂ B)

/-- For [a nonunital complex C*-algebra A](hyp:A) and [a nonunital complex C*-algebra
B](hyp:B), their unitized maximal tensor product has a [unital C*-algebra structure](goal). -/
noncomputable instance ambientCStar : CStarAlgebra (Ambient (A := A) (B := B)) :=
  GroupApproximation.CStarTensor.instCStarAlgebraMaxTensorProduct

/-- For [a nonunital complex C*-algebra A](hyp:A), [a nonunital complex C*-algebra
B](hyp:B), [an element a of A](hyp:a), and [an element b of B](hyp:b), the
[ambient elementary tensor](goal) is the tensor of a and b after adjoining identities to
both algebras. -/
noncomputable def raw (a : A) (b : B) : Ambient (A := A) (B := B) :=
  GroupApproximation.CStarTensor.maxTensorIn (Unitization ℂ A) (Unitization ℂ B)
    ((a : Unitization ℂ A) ⊗ₜ[ℂ] (b : Unitization ℂ B))

/-- For [a nonunital complex C*-algebra A](hyp:A) and [a nonunital complex C*-algebra
B](hyp:B), the [complex bilinear tensor map](goal) sends a pair of elements to their
elementary tensor in the maximal tensor product of the unitizations. -/
noncomputable def rawLinear : A →ₗ[ℂ] B →ₗ[ℂ] Ambient (A := A) (B := B) where
  toFun a := {
    toFun := raw a
    map_add' := by intro b c; simp [raw, TensorProduct.tmul_add]
    map_smul' := by intro c b; simp [raw] }
  map_add' := by
    intro a c
    ext b
    change raw (a+c) b = raw a b + raw c b
    simp [raw, TensorProduct.add_tmul]
  map_smul' := by
    intro c a
    ext b
    change raw (c • a) b = c • raw a b
    simp only [raw, Unitization.inr_smul, ← TensorProduct.smul_tmul', map_smul]

/-- For [two elements of A](hyp:a₁,a₂) and [two elements of B](hyp:b₁,b₂),
[the ambient tensor of their respective products equals the product of their paired
ambient tensors](goal). -/
lemma raw_mul (a₁ a₂ : A) (b₁ b₂ : B) :
    raw (a₁ * a₂) (b₁ * b₂) = raw a₁ b₁ * raw a₂ b₂ := by
  unfold raw
  rw [← map_mul]
  congr 1
  simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- For [an element a of A](hyp:a) and [an element b of B](hyp:b),
[the ambient tensor of their adjoints equals the adjoint of their ambient tensor](goal). -/
lemma raw_star (a : A) (b : B) : raw (star a) (star b) = star (raw a b) := by
  unfold raw
  rw [← map_star]
  congr 1
  simp [TensorProduct.star_tmul]

/-- For [a nonunital complex C*-algebra A](hyp:A) and [a nonunital complex C*-algebra
B](hyp:B), the [algebraic tensor span](goal) consists of all finite complex linear
combinations of their ambient elementary tensors, with multiplication and adjoints
inherited from the ambient algebra. -/
noncomputable def algebraicSpan : NonUnitalStarSubalgebra ℂ (Ambient (A := A) (B := B)) where
  carrier := Submodule.span ℂ (Set.range (fun ab : A × B ↦ raw ab.1 ab.2))
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' := by intro c x hx; exact Submodule.smul_mem _ c hx
  mul_mem' := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨⟨a,b⟩, rfl⟩ := hx
        induction hy using Submodule.span_induction with
        | mem y hy =>
            obtain ⟨⟨c,d⟩, rfl⟩ := hy
            rw [← raw_mul]
            exact Submodule.subset_span ⟨(a*c,b*d), rfl⟩
        | zero => simp
        | add y z hy hz ihy ihz =>
            rw [mul_add]
            exact Submodule.add_mem _ ihy ihz
        | smul c y hy ih =>
            rw [mul_smul_comm]
            exact Submodule.smul_mem _ c ih
    | zero => simp
    | add x z hx hz ihx ihz =>
        rw [add_mul]
        exact Submodule.add_mem _ ihx ihz
    | smul c x hx ih =>
        rw [smul_mul_assoc]
        exact Submodule.smul_mem _ c ih
  star_mem' := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨⟨a,b⟩, rfl⟩ := hx
        rw [← raw_star]
        exact Submodule.subset_span ⟨(star a, star b), rfl⟩
    | zero => simp
    | add x y hx hy ihx ihy =>
        rw [star_add]
        exact Submodule.add_mem _ ihx ihy
    | smul c x hx ih =>
        rw [star_smul]
        exact Submodule.smul_mem _ (star c) ih

/-- For [a nonunital complex C*-algebra A](hyp:A) and [a nonunital complex C*-algebra
B](hyp:B), the [closed tensor span](goal) is the norm closure of the finite complex linear
combinations of their ambient elementary tensors. -/
noncomputable def closedSpan : NonUnitalStarSubalgebra ℂ (Ambient (A := A) (B := B)) :=
  (algebraicSpan (A := A) (B := B)).topologicalClosure

/-- For [a nonunital complex C*-algebra A](hyp:A) and [a nonunital complex C*-algebra
B](hyp:B), the closed tensor span is [a closed subset of the ambient algebra](goal). -/
instance closedSpan_isClosed :
    IsClosed (closedSpan (A := A) (B := B) : Set (Ambient (A := A) (B := B))) :=
  NonUnitalStarSubalgebra.isClosed_topologicalClosure _

/-- For [a nonunital complex C*-algebra A](hyp:A) and [a nonunital complex C*-algebra
B](hyp:B), their closed tensor span carries the [inherited nonunital C*-algebra
structure](goal). -/
noncomputable instance closedSpanCStar : NonUnitalCStarAlgebra (closedSpan (A := A) (B := B)) :=
  inferInstance

/-- For [an element a of A](hyp:a) and [an element b of B](hyp:b),
[their ambient elementary tensor belongs to the closed tensor span](goal). -/
lemma raw_mem_closedSpan (a : A) (b : B) : raw a b ∈ closedSpan (A := A) (B := B) := by
  apply NonUnitalStarSubalgebra.le_topologicalClosure (algebraicSpan (A := A) (B := B))
  exact Submodule.subset_span ⟨(a,b), rfl⟩

/-- For [a nonunital complex C*-algebra A](hyp:A) and [a nonunital complex C*-algebra
B](hyp:B), the [elementary tensor map into the closed tensor span](goal) sends each pair
to its ambient elementary tensor, regarded as an element of that span, and is complex
linear in each argument. -/
noncomputable def elementary : A →ₗ[ℂ] B →ₗ[ℂ] closedSpan (A := A) (B := B) where
  toFun a := (rawLinear a).codRestrict (closedSpan (A := A) (B := B)).toSubmodule
    (raw_mem_closedSpan a)
  map_add' := by
    intro a b
    ext c
    exact congrArg (fun f : B →ₗ[ℂ] _ ↦ f c) (rawLinear.map_add a b)
  map_smul' := by
    intro c a
    ext b
    exact congrArg (fun f : B →ₗ[ℂ] _ ↦ f b) (rawLinear.map_smul c a)

/-- For [two elements of A](hyp:a₁,a₂) and [two elements of B](hyp:b₁,b₂),
[the elementary tensor of their respective products equals the product of their paired
elementary tensors in the closed tensor span](goal). -/
lemma elementary_mul (a₁ a₂ : A) (b₁ b₂ : B) :
    elementary (a₁ * a₂) (b₁ * b₂) = elementary a₁ b₁ * elementary a₂ b₂ := by
  apply Subtype.ext
  exact raw_mul a₁ a₂ b₁ b₂

/-- For [an element a of A](hyp:a) and [an element b of B](hyp:b),
[the elementary tensor of their adjoints equals the adjoint of their elementary tensor
in the closed tensor span](goal). -/
lemma elementary_star (a : A) (b : B) :
    elementary (star a) (star b) = star (elementary a b) := by
  apply Subtype.ext
  exact raw_star a b

/-- [Finite complex linear combinations of elementary tensors are dense in the closed
tensor span](goal): every element of that span can be approximated arbitrarily well in
norm by such combinations. -/
lemma dense_span_elementary : Dense
    ((Submodule.span ℂ (Set.range (fun ab : A × B ↦ elementary ab.1 ab.2))) :
      Set (closedSpan (A := A) (B := B))) := by
  let i : algebraicSpan (A := A) (B := B) → closedSpan (A := A) (B := B) :=
    Set.inclusion (show (algebraicSpan (A := A) (B := B) : Set (Ambient (A := A) (B := B))) ⊆
      (closedSpan (A := A) (B := B) : Set (Ambient (A := A) (B := B))) from
      NonUnitalStarSubalgebra.le_topologicalClosure _)
  have hi : DenseRange i := (denseRange_inclusion_iff _).mpr le_rfl
  apply hi.mono
  rintro z ⟨x, rfl⟩
  have hlift : ∀ (z : Ambient (A := A) (B := B))
      (hz : z ∈ Submodule.span ℂ (Set.range (fun ab : A × B ↦ raw ab.1 ab.2))),
      (⟨z, NonUnitalStarSubalgebra.le_topologicalClosure
        (algebraicSpan (A := A) (B := B)) hz⟩ : closedSpan (A := A) (B := B)) ∈
        Submodule.span ℂ (Set.range (fun ab : A × B ↦ elementary ab.1 ab.2)) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
        obtain ⟨ab, rfl⟩ := hz
        exact Submodule.subset_span ⟨ab, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add x y hx hy ihx ihy => exact Submodule.add_mem _ ihx ihy
    | smul c x hx ih => exact Submodule.smul_mem _ c ih
  exact hlift (x : Ambient (A := A) (B := B)) x.2

variable {D : Type w} [NonUnitalCStarAlgebra D]

/-- Given [a complex algebra homomorphism from A to D preserving adjoints](hyp:φ) and
[one from B to D preserving adjoints](hyp:ψ), if [every image of the first commutes with
every image of the second](hyp:hcomm), then [their extensions to the unitizations have
commuting images for every pair of inputs](goal). -/
lemma unitized_commute (φ : A →⋆ₙₐ[ℂ] D) (ψ : B →⋆ₙₐ[ℂ] D)
    (hcomm : ∀ a b, φ a * ψ b = ψ b * φ a) :
    ∀ x y, Commute (Unitization.starMap φ x) (Unitization.starMap ψ y) := by
  intro x y
  induction x using Unitization.ind with
  | inl_add_inr r a =>
      induction y using Unitization.ind with
      | inl_add_inr s b =>
          simp only [map_add, Unitization.starMap_inl, Unitization.starMap_inr]
          apply Commute.add_left
          · exact Algebra.commutes r _
          · apply Commute.add_right
            · exact (show Commute (algebraMap ℂ (Unitization ℂ D) s)
                ((φ a : D) : Unitization ℂ D) from Algebra.commutes s _).symm
            · change ((φ a : D) : Unitization ℂ D) * (ψ b : Unitization ℂ D) =
                (ψ b : Unitization ℂ D) * (φ a : Unitization ℂ D)
              rw [← Unitization.inr_mul, ← Unitization.inr_mul, hcomm]

/-- If [two complex algebra homomorphisms from the closed tensor span to D preserving
adjoints](hyp:p,q) [agree on every elementary tensor](hyp:h), then [they agree
everywhere](goal). -/
lemma hom_ext (p q : closedSpan (A := A) (B := B) →⋆ₙₐ[ℂ] D)
    (h : ∀ a b, p (elementary a b) = q (elementary a b)) : p = q := by
  have hclosed : IsClosed {x : closedSpan (A := A) (B := B) | p x = q x} :=
    isClosed_eq (map_continuous p) (map_continuous q)
  have heq : ((Submodule.span ℂ
      (Set.range (fun ab : A × B ↦ elementary ab.1 ab.2))) : Set (closedSpan (A := A) (B := B))) ⊆
      {x | p x = q x} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨⟨a,b⟩, rfl⟩ := hx
        exact h a b
    | zero => exact (map_zero p).trans (map_zero q).symm
    | add x y hx hy ihx ihy =>
        exact (map_add p x y).trans
          ((congrArg₂ (fun a b : D ↦ a+b) ihx ihy).trans (map_add q x y).symm)
    | smul c x hx ih =>
        exact (map_smul p c x).trans
          ((congrArg (fun a : D ↦ c • a) ih).trans (map_smul q c x).symm)
  apply DFunLike.ext
  intro x
  apply closure_minimal heq hclosed
  rw [dense_span_elementary.closure_eq]
  exact mem_univ x

/-- Given [a complex algebra homomorphism from A to D preserving adjoints](hyp:φ) and
[one from B to D preserving adjoints](hyp:ψ) whose [images commute with each
other](hyp:hcomm), [there is exactly one complex algebra homomorphism from the closed
tensor span to D preserving adjoints that sends each elementary tensor to the product
of the two corresponding images](goal). -/
lemma universal (φ : A →⋆ₙₐ[ℂ] D) (ψ : B →⋆ₙₐ[ℂ] D)
    (hcomm : ∀ a b, φ a * ψ b = ψ b * φ a) :
    ∃! p : closedSpan (A := A) (B := B) →⋆ₙₐ[ℂ] D,
      ∀ a b, p (elementary a b) = φ a * ψ b := by
  let F : Ambient (A := A) (B := B) →⋆ₐ[ℂ] Unitization ℂ D :=
    GroupApproximation.CStarTensor.maxTensorLift
      (Unitization.starMap φ) (Unitization.starMap ψ) (unitized_commute φ ψ hcomm)
  have hraw (a : A) (b : B) : F (raw a b) = ((φ a * ψ b : D) : Unitization ℂ D) := by
    change GroupApproximation.CStarTensor.maxTensorLift
      (Unitization.starMap φ) (Unitization.starMap ψ) (unitized_commute φ ψ hcomm)
      (GroupApproximation.CStarTensor.maxTensorIn (Unitization ℂ A) (Unitization ℂ B)
        ((a : Unitization ℂ A) ⊗ₜ[ℂ] (b : Unitization ℂ B))) = _
    rw [GroupApproximation.CStarTensor.maxTensorLift_tmul]
    simp
  let K : Submodule ℂ (Ambient (A := A) (B := B)) :=
    LinearMap.ker ((Unitization.fstHom ℂ D).toLinearMap.comp
      (F : Ambient (A := A) (B := B) →ₗ[ℂ] Unitization ℂ D))
  have hKclosed : IsClosed (K : Set (Ambient (A := A) (B := B))) := by
    change IsClosed {x | (F x).fst = 0}
    exact isClosed_eq (Unitization.continuous_fst.comp (map_continuous F)) continuous_const
  have hspan : (algebraicSpan (A := A) (B := B)).toSubmodule ≤ K := by
    apply Submodule.span_le.mpr
    rintro x ⟨⟨a,b⟩, rfl⟩
    change (F (raw a b)).fst = 0
    rw [hraw]
    exact Unitization.fst_inr ℂ _
  have hzero (x : closedSpan (A := A) (B := B)) : (F (x : Ambient)).fst = 0 := by
    have hclosure := closure_minimal hspan hKclosed
    exact hclosure x.2
  let F0 : closedSpan (A := A) (B := B) →⋆ₙₐ[ℂ] Unitization ℂ D :=
    F.toNonUnitalStarAlgHom.comp
      (NonUnitalStarSubalgebraClass.subtype (closedSpan (A := A) (B := B)))
  have hF0zero (x : closedSpan (A := A) (B := B)) : (F0 x).fst = 0 := hzero x
  let p : closedSpan (A := A) (B := B) →⋆ₙₐ[ℂ] D := {
    toFun := fun x ↦ (F0 x).snd
    map_zero' := by simp
    map_add' := by intro x y; simp
    map_mul' := by intro x y; simp [Unitization.snd_mul, hF0zero]
    map_smul' := by intro c x; simp
    map_star' := by intro x; simp only [map_star, Unitization.snd_star] }
  have hp (a : A) (b : B) : p (elementary a b) = φ a * ψ b := by
    change (F (raw a b)).snd = _
    rw [hraw]
    exact Unitization.snd_inr ℂ _
  refine ⟨p, hp, ?_⟩
  intro q hq
  apply hom_ext
  intro a b
  exact (hq a b).trans (hp a b).symm

end Papers.PedersenFellMooreRanks.NonUnitalTensorModel
