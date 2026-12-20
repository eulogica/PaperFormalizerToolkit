/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Completion
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.Topology.Algebra.UniformRing

/-! Extracted nonunital normed-completion instance from exact upstream lines 68-77. -/

public section

open UniformSpace

/-- **The completion of a nonunital seminormed ring is a nonunital normed ring.** For a ring with
unit this is the nonunital part of Mathlib's `NormedRing` instance on the completion. -/
noncomputable instance UniformSpace.Completion.instNonUnitalNormedRing {R : Type*}
    [NonUnitalSeminormedRing R] : NonUnitalNormedRing (Completion R) where
  __ : NormedAddCommGroup (Completion R) := inferInstance
  __ : NonUnitalRing (Completion R) := inferInstance
  norm_mul_le x y := by
    induction x, y using Completion.induction_on₂ with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih a b => simpa only [← Completion.coe_mul', Completion.norm_coe] using norm_mul_le a b
