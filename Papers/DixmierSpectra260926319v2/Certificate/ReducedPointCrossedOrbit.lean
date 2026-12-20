module

public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedProduct
public import Papers.DixmierSpectra260926319v2.Certificate.CrossedRegularCovariance
public import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Orbit points give equivalent reduced regular representations

Right translation intertwines both sets of generators. Equality of the
two resulting star homomorphisms extends to the closed generated algebra.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set
open scoped CStarAlgebra

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X] [CompactSpace X]

/-- The regular representations of two points in the same orbit are unitarily equivalent. -/
theorem reducedPointCrossedRightShift_intertwines
    (x : X) (g : Γ) (b : ReducedPointCrossedProduct Γ X) (v : CrossedPointL2 Γ) :
    regularPointRightShift g (reducedPointCrossedRepresentation Γ X x b v) =
      reducedPointCrossedRepresentation Γ X (g • x) b (regularPointRightShift g v) := by
  let W := regularPointRightShift g
  let f := W.conjStarAlgEquiv.toStarAlgHom.comp (reducedPointCrossedAmbientEval Γ X x)
  let h := reducedPointCrossedAmbientEval Γ X (g • x)
  have hClosed : IsClosed (StarAlgHom.equalizer f h : Set (ReducedPointCrossedAmbient Γ X)) := by
    change IsClosed {a : ReducedPointCrossedAmbient Γ X | f a = h a}
    exact isClosed_eq (map_continuous f) (map_continuous h)
  have hGen : (Set.range (reducedPointCrossedCoefficients Γ X) ∪
      Set.range (fun s : Γ => (reducedPointCrossedShift Γ X s :
        ReducedPointCrossedAmbient Γ X))).EqOn f h := by
    rintro z (⟨a, rfl⟩ | ⟨s, rfl⟩)
    · apply ContinuousLinearMap.ext
      intro w
      change W (regularPointDiagonal x a (W.symm w)) = regularPointDiagonal (g • x) a w
      have hStep : W (regularPointDiagonal x a (W.symm w)) =
          regularPointDiagonal (g • x) a (W (W.symm w)) :=
        regularPointRightShift_intertwines_diagonal x g a (W.symm w)
      exact hStep.trans (congrArg (fun v => regularPointDiagonal (g • x) a v)
        (W.apply_symm_apply w))
    · apply ContinuousLinearMap.ext
      intro w
      change W (regularPointLeftShift Γ s (W.symm w)) = regularPointLeftShift Γ s w
      have hStep : W (regularPointLeftShift Γ s (W.symm w)) =
          regularPointLeftShift Γ s (W (W.symm w)) :=
        regularPointRightShift_intertwines_left g s (W.symm w)
      exact hStep.trans (congrArg (fun v => regularPointLeftShift Γ s v)
        (W.apply_symm_apply w))
  have hEq : reducedPointCrossedSubalgebra Γ X ≤ StarAlgHom.equalizer f h :=
    StarSubalgebra.topologicalClosure_minimal (StarAlgHom.adjoin_le_equalizer f h hGen) hClosed
  have hOp := (StarAlgHom.mem_equalizer f h b.val).mp (hEq b.property)
  have hv := congrArg (fun T : CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ => T (W v)) hOp
  change W (reducedPointCrossedRepresentation Γ X x b (W.symm (W v))) =
    reducedPointCrossedRepresentation Γ X (g • x) b (W v) at hv
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hv

end Papers.DixmierSpectra260926319v2.Certificate
