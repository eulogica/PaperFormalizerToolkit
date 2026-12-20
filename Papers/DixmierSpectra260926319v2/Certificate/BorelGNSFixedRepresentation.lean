module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSRankedMatrix
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2FixedDimensionRepresentationSpace

/-!
# GNS representations on fixed Hilbert spaces

A cyclic representation of a unital algebra is unital. Transporting its
operators through the Hilbert basis identification gives a star algebra
homomorphism on the fixed ℓ² space. Its columns have the previously
computed ranked matrix coefficients.
-/

@[expose] public section

open InnerProductSpace

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed
open CollapseS2FixedDimensionRepresentationSpace

universe u

variable {A : Type u} [CStarAlgebra A]

local notation "Pure" => {f : WeakDual ℂ A // IsPureState f}

/-- The unit acts as the identity on the dense cyclic span and hence everywhere. -/
theorem PureStateGNSData.hom_one {f : Pure} (d : PureStateGNSData f) :
    d.rep.val.hom (1 : A) = 1 := by
  let F := d.rep.val.hom (1 : A)
  have hSpan : Set.EqOn (fun v : d.rep.val.H => F v) id
      (Submodule.span ℂ (Set.range (fun a : A => d.rep.val.hom a d.vector)) :
        Set d.rep.val.H) := by
    intro x hx
    change F x = x
    refine Submodule.span_induction (p := fun y _ => F y = y) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨b, rfl⟩
      change d.rep.val.hom (1 : A) (d.rep.val.hom b d.vector) = d.rep.val.hom b d.vector
      rw [← mul_apply_eq_comp, ← map_mul, one_mul]
    · exact map_zero F
    · intro y z _ _ hy hz
      rw [map_add, hy, hz]
    · intro c y _ hy
      rw [map_smul, hy]
  have hEq : (fun v : d.rep.val.H => F v) = id :=
    Continuous.ext_on d.cyclic F.continuous continuous_id hSpan
  apply ContinuousLinearMap.ext
  intro x
  rw [one_apply_eq_self]
  exact congrFun hEq x

/-- Bundle the GNS action as a unital star algebra homomorphism. -/
noncomputable def PureStateGNSData.unitalHom {f : Pure} (d : PureStateGNSData f) :
    RepOn A d.rep.val.H where
  toFun := d.rep.val.hom
  map_one' := d.hom_one
  map_mul' := map_mul d.rep.val.hom
  map_zero' := map_zero d.rep.val.hom
  map_add' := map_add d.rep.val.hom
  commutes' c := by
    change d.rep.val.hom (algebraMap ℂ A c) = algebraMap ℂ (d.rep.val.H →L[ℂ] d.rep.val.H) c
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, d.hom_one]
  map_star' := map_star d.rep.val.hom

/-- Reindex a Hilbert basis along an equivalence, preserving its vectors. -/
noncomputable def reindexGNSHilbertBasis {ι κ H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (e : ι ≃ κ) : HilbertBasis κ ℂ H := by
  let v (i : κ) := b (e.symm i)
  have hRange : Set.range v = Set.range (fun i => b i) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e i, by simp only [v, e.symm_apply_apply]⟩
  exact HilbertBasis.mk (b.orthonormal.comp e.symm e.symm.injective) (by
    change ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure
    rw [hRange, b.dense_span])

/-- The reindexed vector at a new index is the original basis vector at its preimage. -/
theorem reindexGNSHilbertBasis_apply {ι κ H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (e : ι ≃ κ) (i : κ) :
    reindexGNSHilbertBasis b e i = b (e.symm i) := by
  simp only [reindexGNSHilbertBasis, HilbertBasis.coe_mk, Function.comp_apply]

/-- The fixed Hilbert-space model for an index type of basis vectors. -/
noncomputable abbrev GNSModel (ι : Type*) := lp (fun _ : ι => ℂ) 2

/-- Transport the GNS representation to the fixed model using the ranked basis. -/
noncomputable def pureStateGNSFixedRep {ι : Type*} {f : Pure} (d : PureStateGNSData f)
    (a : ℕ → A) (ha : DenseRange a) (e : PureStateGNSResidualIndex a f ≃ ι) :
    RepOn A (GNSModel ι) :=
  (reindexGNSHilbertBasis (pureStateGNSResidualHilbertBasis d a ha) e).repr
    |>.conjStarAlgEquiv.toStarAlgHom.comp d.unitalHom

/-- The conjugated operator takes the basis column to the coordinates of
the original represented operator. -/
theorem pureStateGNSFixedRep_entry {ι : Type*} [DecidableEq ι] {f : Pure}
    (d : PureStateGNSData f) (a : ℕ → A) (ha : DenseRange a)
    (e : PureStateGNSResidualIndex a f ≃ ι) (b : A) (i j : ι) :
    (pureStateGNSFixedRep d a ha e b (lp.single 2 j 1)) i =
      inner ℂ (pureStateGNSResidualHilbertBasis d a ha (e.symm i))
        (d.rep.val.hom b (pureStateGNSResidualHilbertBasis d a ha (e.symm j))) := by
  let B := reindexGNSHilbertBasis (pureStateGNSResidualHilbertBasis d a ha) e
  change (B.repr.conjStarAlgEquiv (d.rep.val.hom b) (lp.single 2 j 1)) i = _
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, HilbertBasis.repr_symm_single,
    HilbertBasis.repr_apply_apply]
  simp only [B, reindexGNSHilbertBasis_apply]

end Papers.DixmierSpectra260926319v2.Certificate
