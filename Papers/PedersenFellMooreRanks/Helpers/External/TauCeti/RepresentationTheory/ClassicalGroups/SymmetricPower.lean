/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.RepresentationTheory.ClassicalGroups.Standard
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.LinearAlgebra.SymmetricPower.Basis
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.RepresentationTheory.SymmetricPower

/-!
# Symmetric-power standard representation (extracted prefix)

Adapted from TauCeti commit a6027b1d24fcb935c53bd5b50d11b40991cda418.
This paper-owned port retains only the declarations needed by the SU(2) proof.
Module imports are rewritten for PaperFormalizerToolkit; the Lean 4.33.0 pin is retained.
-/

public section

open Matrix
open scoped TensorProduct

namespace TauCeti

variable (k : Type) (n d : ℕ)

section CommRing

variable [CommRing k]

/-- For [a commutative scalar ring](hyp:k), [a vector-space dimension](hyp:n), and
[a tensor degree](hyp:d), the [symmetric power of the standard representation](goal)
acts on symmetric tensors by applying the same invertible matrix to every factor. -/
noncomputable abbrev symPowerRep :
    Representation k (GL (Fin n) k) (Sym[k]^d (Fin n → k)) :=
  (stdRep k n).symmetricPower d


end CommRing
end TauCeti
