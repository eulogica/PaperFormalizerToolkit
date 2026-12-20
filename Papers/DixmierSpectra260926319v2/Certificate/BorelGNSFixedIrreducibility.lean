module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSFixedRepresentation
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrreducibleRepresentationGDelta

/-!
# Irreducibility of the fixed-space GNS action

The coordinate isometry intertwines the original and transported actions.
Closed invariant subspaces pull back to closed invariant subspaces of
the GNS representation, which is irreducible for a pure state.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed
open CollapseS2IrreducibleRepresentationGDelta

universe u

variable {A : Type u} [CStarAlgebra A]

local notation "Pure" => {f : WeakDual ℂ A // IsPureState f}

/-- The basis coordinate map intertwines the two representations. -/
theorem pureStateGNSFixedRep_intertwines {ι : Type*} {f : Pure} (d : PureStateGNSData f)
    (a : ℕ → A) (ha : DenseRange a) (e : PureStateGNSResidualIndex a f ≃ ι)
    (b : A) (v : d.rep.val.H) :
    let T := (reindexGNSHilbertBasis (pureStateGNSResidualHilbertBasis d a ha) e).repr
    pureStateGNSFixedRep d a ha e b (T v) = T (d.rep.val.hom b v) := by
  let T := (reindexGNSHilbertBasis (pureStateGNSResidualHilbertBasis d a ha) e).repr
  change T.conjStarAlgEquiv (d.rep.val.hom b) (T v) = T (d.rep.val.hom b v)
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply]

/-- The transported representation belongs to the fixed-space irreducible carrier. -/
theorem isIrreducibleRep_pureStateGNSFixedRep {ι : Type*} [Nontrivial (GNSModel ι)]
    {f : Pure} (d : PureStateGNSData f) (a : ℕ → A) (ha : DenseRange a)
    (e : PureStateGNSResidualIndex a f ≃ ι) :
    IsIrreducibleRep (pureStateGNSFixedRep d a ha e) := by
  intro K hClosed hInvariant
  let T := (reindexGNSHilbertBasis (pureStateGNSResidualHilbertBasis d a ha) e).repr
  let L : ClosedSubmodule ℂ d.rep.val.H :=
    (⟨K, hClosed⟩ : ClosedSubmodule ℂ (GNSModel ι)).comap
      T.toContinuousLinearEquiv.toContinuousLinearMap
  have hL (v : d.rep.val.H) : v ∈ L ↔ T v ∈ K := Iff.rfl
  have hStable (b : A) (v : d.rep.val.H) (hv : v ∈ L) : d.rep.val.hom b v ∈ L := by
    apply (hL _).mpr
    rw [← pureStateGNSFixedRep_intertwines d a ha e b v]
    exact hInvariant b (T v) ((hL v).mp hv)
  rcases d.rep.property.2 L hStable with hBot | hTop
  · left
    apply bot_unique
    intro y hy
    have hPull : T.symm y ∈ L := (hL _).mpr (by simpa only [T.apply_symm_apply] using hy)
    rw [hBot] at hPull
    have hZero : T.symm y = 0 := ClosedSubmodule.mem_bot.mp hPull
    exact (Submodule.mem_bot ℂ).mpr (by
      simpa only [T.apply_symm_apply, map_zero] using congrArg T hZero)
  · right
    apply top_unique
    intro y _
    have hPull : T.symm y ∈ L := by rw [hTop]; exact ClosedSubmodule.mem_top
    simpa only [T.apply_symm_apply] using (hL _).mp hPull

end Papers.DixmierSpectra260926319v2.Certificate
