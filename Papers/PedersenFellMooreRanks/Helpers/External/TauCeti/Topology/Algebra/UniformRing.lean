/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Topology.Algebra.UniformRing
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.Topology.Algebra.Star.Completion

/-! Extracted nonunital completion structures from exact upstream lines 270-369.
Unrelated ring-equivalence and flatness declarations are omitted. -/

public section

namespace UniformSpace.Completion

noncomputable section NonUnital

open IsDenseInducing Function

/-! ### Multiplication -/

section Mul

variable {α : Type*} [UniformSpace α]

/-- Multiplication on the completion: the extension by continuity of multiplication on the dense
image of `α`. For a ring with unit it is Mathlib's `UniformSpace.Completion.mul`. -/
instance instMul [Mul α] : Mul (Completion α) :=
  ⟨curry <| (isDenseInducing_coe.prodMap isDenseInducing_coe).extend ((↑) ∘ uncurry (· * ·))⟩

/-- For a uniform space with continuous multiplication, [including a product of two elements
in the completion equals multiplying their images in the completion](goal). -/
@[norm_cast]
theorem coe_mul' [Mul α] [ContinuousMul α] (a b : α) :
    ((a * b : α) : Completion α) = a * b :=
  ((isDenseInducing_coe.prodMap isDenseInducing_coe).extend_eq
      ((continuous_coe α).comp continuous_mul) (a, b)).symm

variable [NonUnitalNonAssocRing α] [IsTopologicalRing α] [IsUniformAddGroup α]

/-- Multiplication on the completion of a nonunital topological ring is continuous. -/
instance instContinuousMulOfNonUnital : ContinuousMul (Completion α) where
  continuous_mul := by
    let m := (AddMonoidHom.mul : α →+ α →+ α).compr₂ toCompl
    have : Continuous fun p : α × α => m p.1 p.2 := (continuous_coe α).comp continuous_mul
    have di : IsDenseInducing (toCompl : α → Completion α) := isDenseInducing_coe
    exact (di.extend_Z_bilin di this :)

/-- The completion of a nonunital, nonassociative topological ring is a nonunital,
nonassociative ring. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (Completion α) where
  zero_mul a :=
    Completion.induction_on a (isClosed_eq (by fun_prop) continuous_const)
      fun a => by rw [← coe_zero, ← coe_mul', zero_mul]
  mul_zero a :=
    Completion.induction_on a (isClosed_eq (by fun_prop) continuous_const)
      fun a => by rw [← coe_zero, ← coe_mul', mul_zero]
  left_distrib a b c :=
    Completion.induction_on₃ a b c (isClosed_eq (by fun_prop) (by fun_prop))
      fun a b c => by simp only [← coe_add, ← coe_mul', mul_add]
  right_distrib a b c :=
    Completion.induction_on₃ a b c (isClosed_eq (by fun_prop) (by fun_prop))
      fun a b c => by simp only [← coe_add, ← coe_mul', add_mul]

/-- The completion of a nonunital topological ring is a topological ring. -/
instance instIsTopologicalRing : IsTopologicalRing (Completion α) where

/-- Scalars that associate with multiplication on `α` associate with it on the completion. -/
instance instIsScalarTowerMul {R : Type*} [Monoid R] [DistribMulAction R α]
    [UniformContinuousConstSMul R α] [IsScalarTower R α α] :
    IsScalarTower R (Completion α) (Completion α) where
  smul_assoc r a b :=
    Completion.induction_on₂ a b
      (isClosed_eq ((continuous_fst.const_smul r).mul continuous_snd)
        ((continuous_fst.mul continuous_snd).const_smul r))
      fun a b => by simp only [smul_eq_mul, ← coe_smul, ← coe_mul', smul_mul_assoc]

/-- Scalars that commute with multiplication on `α` commute with it on the completion. -/
instance instSMulCommClassMul {R : Type*} [Monoid R] [DistribMulAction R α]
    [UniformContinuousConstSMul R α] [SMulCommClass R α α] :
    SMulCommClass R (Completion α) (Completion α) where
  smul_comm r a b :=
    Completion.induction_on₂ a b
      (isClosed_eq ((continuous_fst.mul continuous_snd).const_smul r)
        (continuous_fst.mul (continuous_snd.const_smul r)))
      fun a b => by simp only [smul_eq_mul, ← coe_smul, ← coe_mul', mul_smul_comm]

end Mul

section NonUnitalRing

variable {α : Type*} [UniformSpace α] [NonUnitalRing α] [IsTopologicalRing α]
  [IsUniformAddGroup α]

/-- The completion of a nonunital topological ring is a nonunital ring. -/
instance instNonUnitalRing : NonUnitalRing (Completion α) where
  __ : NonUnitalNonAssocRing (Completion α) := inferInstance
  mul_assoc a b c :=
    Completion.induction_on₃ a b c (isClosed_eq (by fun_prop) (by fun_prop))
      fun a b c => by simp only [← coe_mul', mul_assoc]

end NonUnitalRing

/-! ### Star rings -/

section StarRing

variable {α : Type*} [UniformSpace α] [NonUnitalNonAssocRing α] [IsTopologicalRing α]
  [IsUniformAddGroup α] [StarRing α] [ContinuousStar α]

/-- The completion of a nonunital topological star ring with continuous star is a star ring. -/
instance instStarRing : StarRing (Completion α) where
  star_add := star_add
  star_mul a b :=
    Completion.induction_on₂ a b (isClosed_eq (by fun_prop) (by fun_prop))
      fun a b => by simp only [← coe_mul', ← coe_star, star_mul]

end StarRing

end NonUnital

end UniformSpace.Completion
