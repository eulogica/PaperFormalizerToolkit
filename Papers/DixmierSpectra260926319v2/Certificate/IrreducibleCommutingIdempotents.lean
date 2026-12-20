module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrreducibleRepresentationGDelta
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Irreducibility and commuting idempotents

A commuting idempotent has a closed invariant range. Conversely, the
orthogonal projection onto a closed invariant subspace commutes with
a star representation.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open CollapseS2FixedDimensionRepresentationSpace CollapseS2IrreducibleRepresentationGDelta

variable {A H : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

theorem isIrreducibleRep_iff_commuting_idempotents (π : RepOn A H) :
    IsIrreducibleRep π ↔
      ∀ T : H →L[ℂ] H, (∀ v, T (T v) = T v) →
        (∀ a v, T (π a v) = π a (T v)) → T = 0 ∨ T = 1 := by
  constructor
  · intro hπ T hIdem hComm
    let K := LinearMap.range T.toLinearMap
    have hK (v : H) : v ∈ K ↔ T v = v := by
      constructor
      · rintro ⟨x, rfl⟩
        exact hIdem x
      · intro hv
        exact ⟨v, hv⟩
    have hclosed : IsClosed (K : Set H) := by
      have heq : (K : Set H) = {v | T v = v} := Set.ext hK
      rw [heq]
      exact isClosed_eq T.continuous continuous_id
    have hstable (a : A) (v : H) (hv : v ∈ K) : π a v ∈ K := by
      apply (hK _).2
      rw [hComm, (hK _).1 hv]
    rcases hπ K hclosed hstable with hbot | htop
    · left
      apply ContinuousLinearMap.ext
      intro x
      have hx : T x ∈ K := (hK _).2 (hIdem x)
      rw [hbot, Submodule.mem_bot] at hx
      exact hx
    · right
      apply ContinuousLinearMap.ext
      intro x
      apply (hK x).1
      rw [htop]
      trivial
  · intro hp K hclosed hstable
    letI : CompleteSpace K := hclosed.completeSpace_coe
    have hperp (a : A) (v : H) (hv : v ∈ Kᗮ) : π a v ∈ Kᗮ := by
      intro w hw
      rw [← (π a).adjoint_inner_left]
      have hw' : (π a).adjoint w ∈ K := by
        simpa only [map_star, ContinuousLinearMap.star_eq_adjoint] using hstable (star a) w hw
      exact hv _ hw'
    have hproj (a : A) (v : H) : K.starProjection (π a v) = π a (K.starProjection v) := by
      apply K.eq_starProjection_of_mem_orthogonal
        (hstable a _ (K.starProjection_apply_mem v))
      rw [← map_sub]
      exact hperp a _ (K.sub_starProjection_mem_orthogonal v)
    rcases hp K.starProjection
        (fun v => K.starProjection_eq_self_iff.2 (K.starProjection_apply_mem v)) hproj with
      hzero | hone
    · left
      apply le_antisymm _ bot_le
      intro v hv
      have heq := K.starProjection_eq_self_iff.2 hv
      rw [hzero, zero_apply] at heq
      exact (Submodule.mem_bot ℂ).mpr heq.symm
    · right
      apply le_antisymm le_top
      intro v _
      apply K.starProjection_eq_self_iff.1
      rw [hone, one_apply_eq_self]

#print axioms isIrreducibleRep_iff_commuting_idempotents

end Papers.DixmierSpectra260926319v2.Certificate

