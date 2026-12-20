/-
Adapted from SauersML/group-approximation at b4cbab68177c23556f0db49f8a45a431729f6e23.
Released under Apache 2.0; the upstream LICENSE is preserved alongside this port.
Original file: GroupApproximation/Analysis/CStarMinTensorNorm.lean
Modified 2026-11-11: paper-local imports and Lean 4.33 module exposure; source hypotheses retained.
-/
module

public import Papers.PedersenFellMooreRanks.Helpers.External.Sauers.Analysis.CStarStateGNS
public import Papers.PedersenFellMooreRanks.Helpers.External.Sauers.Analysis.CStarTensorProductAlgebra
public import Papers.PedersenFellMooreRanks.Helpers.External.Sauers.Analysis.CStarSeminormQuotient

/-!
# The canonical minimal tensor norm, and `A ⊗_min B` as a C⋆-algebra

## What this module builds

The tensor lane's spatial norm is attached to a *chosen* pair of faithful
representations, and its roadmap (`CStarTensorProduct.lean`) records the
canonical alternative: a supremum over a **set-sized family of
representations manufactured from states**.  This module executes that
alternative.  With the norm-attaining states of `CStarStateSeparation` and
the jointly isometric GNS family of `CStarStateGNS`:

* `minTensorNorm` is the pointwise supremum, over all pairs of states
  `(φ, ψ)`, of the spatial seminorm of the pair of GNS representations
  `(gnsRep φ, gnsRep ψ)`;
* it is a C⋆-seminorm by the supremum recipe
  (`isCStarSeminorm_iSup_starRep`), a **norm** because the GNS family
  separates points (`eq_zero_of_forall_spatialHom_gnsRep_eq_zero` -- the
  family-quantified form of the spatial lane's injectivity argument), and a
  **cross norm on the nose**: `minTensorNorm (a ⊗ₜ b) = ‖a‖ * ‖b‖`
  (`minTensorNorm_tmul`), the full strength the fixed-pair spatial norm
  could state only against `‖π a‖ * ‖ρ b‖`;
* `MinTensorProduct A B` is the completion, a C⋆-algebra by the
  `WithCStarNorm` chain, with the algebraic tensor product embedded
  isometrically and densely by `minTensorIn`.

## What canonicity does and does not mean here

The construction depends on no choices: the index is *every* state of each
factor, so `MinTensorProduct A B` is a canonical functorial object -- this is
what makes the notation `⊗_min` honest as a *definition*.

* **Takesaki's identification** (Stage C.4 of the roadmap) is now
  **proved**: for any faithful pair `(π, ρ)` on complete Hilbert spaces the
  spatial norm equals `minTensorNorm`
  (`CStarTakesakiIdentification.spatialNorm_eq_minTensorNorm`, via the
  positivity-transfer half in `CStarTakesakiMinLe` and the cyclic half in
  `CStarTakesakiCyclic`).  `A ⊗_{π,ρ} B ≅ A ⊗_min B` for every faithful
  pair.
* **Minimality** -- that `minTensorNorm` is the least C⋆-norm on `A ⊙ B` --
  remains open and is not claimed.

## Manuscript status

Infrastructure; certifies no manuscript step on its own.  With this module
the object `⊗_min` that the exactness vocabulary needs *exists*; `SO.16` and
`RE.05` remain **MISSING** pending the noncommutative C⋆-quotient (for
`IsExact` to be statable), the maximal norm (for nuclearity), and the
research-scale inputs the standing record in `CStarExactness.lean` itemises.
-/

@[expose] public section

namespace GroupApproximation
namespace CStarTensor

open CStarState
open scoped TensorProduct InnerProductSpace

universe u v

variable {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]
  [Nontrivial A] [Nontrivial B]

/-! ## States exist -/

/-- For [a nontrivial C⋆-algebra](hyp:A), [the collection of states is nonempty](goal). -/
instance instNonemptyState : Nonempty (State A) :=
  ⟨(State.exists_star_mul_self (1 : A)).choose⟩

/-! ## The family of GNS pair representations -/

/-- For [a pair of states, one on each factor](hyp:p), [the associated spatial
representation](goal) acts on the tensor product of their Gelfand–Naimark–Segal Hilbert spaces
by tensoring the two representations. -/
noncomputable def gnsPairRep (p : State A × State B) :
    StarRep (A ⊗[ℂ] B) (p.1.GNSSpace ⊗[ℂ] p.2.GNSSpace) :=
  spatialRep p.1.gnsRep p.2.gnsRep

/-- [The canonical minimal tensor norm](goal) is the pointwise supremum, over all pairs of
states of the two factors, of the spatial seminorms of their Gelfand–Naimark–Segal
representations. -/
noncomputable def minTensorNorm : (A ⊗[ℂ] B) → ℝ :=
  iSupSeminorm fun p : State A × State B => (gnsPairRep p).seminorm

/-- [The minimal tensor norm of any algebraic tensor equals the supremum of its spatial
seminorms over all pairs of states of the factors](goal). -/
@[simp] theorem minTensorNorm_apply (x : A ⊗[ℂ] B) :
    minTensorNorm x
      = ⨆ p : State A × State B, spatialNorm p.1.gnsRep p.2.gnsRep x := rfl

/-- For each algebraic tensor, [its spatial seminorms arising from all pairs of states
are bounded above by a finite real number](goal). -/
theorem bddAbove_spatialNorm_gnsRep (x : A ⊗[ℂ] B) :
    BddAbove (Set.range fun p : State A × State B =>
      spatialNorm p.1.gnsRep p.2.gnsRep x) := by
  induction x using TensorProduct.induction_on with
  | zero =>
      refine ⟨0, ?_⟩
      rintro r ⟨p, rfl⟩
      show spatialNorm p.1.gnsRep p.2.gnsRep 0 ≤ 0
      rw [spatialNorm_apply, map_zero]
      exact le_of_eq ContinuousLinearMap.opNorm_zero
  | tmul a b =>
      refine ⟨‖a‖ * ‖b‖, ?_⟩
      rintro r ⟨p, rfl⟩
      show spatialNorm p.1.gnsRep p.2.gnsRep (a ⊗ₜ[ℂ] b) ≤ ‖a‖ * ‖b‖
      rw [spatialNorm_tmul]
      exact mul_le_mul (p.1.norm_gnsRep_apply_le a)
        (p.2.norm_gnsRep_apply_le b) (norm_nonneg _) (norm_nonneg a)
  | add y z hy hz =>
      obtain ⟨Cy, hCy⟩ := hy
      obtain ⟨Cz, hCz⟩ := hz
      refine ⟨Cy + Cz, ?_⟩
      rintro r ⟨p, rfl⟩
      have h1 : spatialNorm p.1.gnsRep p.2.gnsRep (y + z)
          ≤ spatialNorm p.1.gnsRep p.2.gnsRep y
            + spatialNorm p.1.gnsRep p.2.gnsRep z :=
        (spatialNorm_isCStarSeminorm _ _).add_le y z
      exact h1.trans (add_le_add (hCy ⟨p, rfl⟩) (hCz ⟨p, rfl⟩))

/-! ## The GNS family separates the tensor product

The four-step skeleton of `spatialHom_injective`, with the single faithful
pair replaced by the family of all state pairs and the vector-functional
separation replaced by `eq_zero_of_forall_state_inner_eq_zero`. -/

/-- If [every pair of states sends an algebraic tensor to the zero operator under the
tensor product of their Gelfand–Naimark–Segal representations](hyp:hx), then
[that tensor is zero](goal). -/
theorem eq_zero_of_forall_spatialHom_gnsRep_eq_zero {x : A ⊗[ℂ] B}
    (hx : ∀ (φ : State A) (ψ : State B),
      spatialHom φ.gnsRep ψ.gnsRep x = 0) : x = 0 := by
  classical
  set c := Module.Basis.ofVectorSpace ℂ B with hc
  -- Steps 1 and 2: every first-variable slice vanishes, by separation on `B`.
  have hslice : ∀ (φ : State A) (ξ ξ' : φ.GNSSpace),
      sliceRight (vecFunctional φ.gnsRep ξ ξ') x = 0 := by
    intro φ ξ ξ'
    refine eq_zero_of_forall_state_inner_eq_zero _ fun ψ η η' => ?_
    have h := inner_spatialHom_apply φ.gnsRep ψ.gnsRep ξ ξ' η η' x
    rw [hx φ ψ] at h
    simp only [zero_apply, inner_zero_right, vecFunctional_apply] at h
    exact h.symm
  -- Step 3: every second-variable coordinate slice vanishes, by separation
  -- on `A`.
  have hcoord : ∀ j, coordSlice c j x = 0 := by
    intro j
    refine eq_zero_of_forall_state_inner_eq_zero _ fun φ ξ ξ' => ?_
    have h1 := coord_sliceRight c j (vecFunctional φ.gnsRep ξ ξ') x
    rw [hslice φ ξ ξ'] at h1
    simp only [map_zero] at h1
    have h2 := h1.symm
    rw [vecFunctional_apply] at h2
    exact h2
  -- Step 4: all coordinate slices vanish, so `x = 0`.
  exact eq_zero_of_forall_coordSlice_eq_zero c hcoord

/-! ## The minimal norm is a C⋆-norm -/

/-- [The minimal tensor norm satisfies the C⋆-seminorm axioms](goal): it is nonnegative,
subadditive, submultiplicative, homogeneous under complex scaling, and satisfies the
C⋆-identity. -/
theorem isCStarSeminorm_minTensorNorm :
    IsCStarSeminorm (minTensorNorm (A := A) (B := B)) :=
  isCStarSeminorm_iSup_starRep inferInstance gnsPairRep
    bddAbove_spatialNorm_gnsRep

/-- [The minimal tensor norm is a C⋆-norm](goal): it satisfies the C⋆-seminorm axioms and
vanishes only at the zero tensor. -/
theorem isCStarNorm_minTensorNorm :
    IsCStarNorm (minTensorNorm (A := A) (B := B)) where
  isCStarSeminorm := isCStarSeminorm_minTensorNorm
  eq_zero x hx := by
    refine eq_zero_of_forall_spatialHom_gnsRep_eq_zero fun φ ψ => ?_
    have h1 : spatialNorm φ.gnsRep ψ.gnsRep x ≤ minTensorNorm x :=
      le_ciSup (bddAbove_spatialNorm_gnsRep x) ((φ, ψ) : State A × State B)
    rw [hx] at h1
    have h2 : spatialNorm φ.gnsRep ψ.gnsRep x = 0 :=
      le_antisymm h1 (norm_nonneg _)
    rw [spatialNorm_apply] at h2
    ext ξ
    have hξ : ‖spatialHom φ.gnsRep ψ.gnsRep x ξ‖ ≤ 0 := by
      calc ‖spatialHom φ.gnsRep ψ.gnsRep x ξ‖
          ≤ ‖spatialHom φ.gnsRep ψ.gnsRep x‖ * ‖ξ‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = 0 := by rw [h2, zero_mul]
    simpa using norm_le_zero_iff.mp hξ

/-- [The minimal norm of an elementary tensor is the product of the norms of its two
factors](goal). -/
theorem minTensorNorm_tmul (a : A) (b : B) :
    minTensorNorm (a ⊗ₜ[ℂ] b) = ‖a‖ * ‖b‖ := by
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun p => ?_
    show spatialNorm p.1.gnsRep p.2.gnsRep (a ⊗ₜ[ℂ] b) ≤ ‖a‖ * ‖b‖
    rw [spatialNorm_tmul]
    exact mul_le_mul (p.1.norm_gnsRep_apply_le a)
      (p.2.norm_gnsRep_apply_le b) (norm_nonneg _) (norm_nonneg a)
  · obtain ⟨φ, hφ⟩ := exists_state_norm_le_gnsRep a
    obtain ⟨ψ, hψ⟩ := exists_state_norm_le_gnsRep b
    have h1 : ‖a‖ * ‖b‖ ≤ spatialNorm φ.gnsRep ψ.gnsRep (a ⊗ₜ[ℂ] b) := by
      rw [spatialNorm_tmul]
      exact mul_le_mul hφ hψ (norm_nonneg b) (norm_nonneg _)
    exact h1.trans
      (le_ciSup (bddAbove_spatialNorm_gnsRep _) ((φ, ψ) : State A × State B))

/-! ## The object: `A ⊗_min B` -/

variable (A B) in
/-- For [the first C⋆-algebra](hyp:A) and [the second C⋆-algebra](hyp:B),
[the minimal normed algebraic tensor product](goal) is their algebraic tensor product
equipped with the canonical minimal C⋆-norm. -/
abbrev MinPreTensor : Type (max u v) :=
  WithCStarNorm (isCStarNorm_minTensorNorm (A := A) (B := B))

variable (A B) in
/-- For [the first C⋆-algebra](hyp:A) and [the second C⋆-algebra](hyp:B),
[their minimal tensor product](goal) is the completion of their algebraic tensor product
in the canonical minimal C⋆-norm. -/
def MinTensorProduct : Type (max u v) :=
  UniformSpace.Completion (MinPreTensor A B)

/-- [The minimal tensor product carries a C⋆-algebra structure](goal), with its norm
and operations obtained by completing the algebraic tensor product in the minimal norm. -/
noncomputable instance instCStarAlgebraMinTensorProduct :
    CStarAlgebra (MinTensorProduct A B) :=
  completionCStarAlgebraOfIsCStarNorm isCStarNorm_minTensorNorm

variable (A B) in
/-- For [the first C⋆-algebra](hyp:A) and [the second C⋆-algebra](hyp:B),
[the canonical map into their minimal tensor product](goal) sends each algebraic tensor
to its image in the completion and preserves addition, multiplication, complex scalars,
the identity, and the involution. -/
noncomputable def minTensorIn :
    (A ⊗[ℂ] B) →⋆ₐ[ℂ] MinTensorProduct A B :=
  (CStarCompletion.coeStarAlgHom (MinPreTensor A B)).comp
    (WithCStarNorm.retagStarAlgHom isCStarNorm_minTensorNorm)

/-- [The norm of an algebraic tensor's canonical image in the minimal tensor product
equals its minimal tensor norm](goal). -/
theorem norm_minTensorIn (x : A ⊗[ℂ] B) :
    ‖minTensorIn A B x‖ = minTensorNorm x :=
  UniformSpace.Completion.norm_coe _

-- keep: Preserve norm_minTensorIn_tmul as public API of the recorded Sauers proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- [The norm of the canonical image of an elementary tensor in the minimal tensor
product equals the product of the norms of its two factors](goal). -/
theorem norm_minTensorIn_tmul (a : A) (b : B) :
    ‖minTensorIn A B (a ⊗ₜ[ℂ] b)‖ = ‖a‖ * ‖b‖ := by
  rw [norm_minTensorIn, minTensorNorm_tmul]

-- keep: Preserve minTensorIn_injective as public API of the recorded Sauers proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- [The canonical map from the algebraic tensor product into the minimal tensor
product is injective](goal): two tensors with the same image are equal. -/
theorem minTensorIn_injective :
    Function.Injective (minTensorIn A B) := by
  intro x y hxy
  have hz : ‖minTensorIn A B (x - y)‖ = 0 := by
    rw [map_sub, hxy, sub_self, norm_zero]
  rw [norm_minTensorIn] at hz
  exact sub_eq_zero.mp (isCStarNorm_minTensorNorm.eq_zero _ hz)

-- keep: Preserve denseRange_minTensorIn as public API of the recorded Sauers proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- [The image of the algebraic tensor product is dense in the minimal tensor
product](goal): every element of the completion can be approximated by canonical images
of algebraic tensors. -/
theorem denseRange_minTensorIn :
    DenseRange (minTensorIn A B) :=
  UniformSpace.Completion.denseRange_coe.comp
    (WithCStarNorm.retagStarAlgHom_surjective
      isCStarNorm_minTensorNorm).denseRange
    (UniformSpace.Completion.continuous_coe _)

end CStarTensor
end GroupApproximation
