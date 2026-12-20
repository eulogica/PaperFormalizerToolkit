module

public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseCARMatrixStep

/-!
# The normed algebraic CAR limit

Use the repeated-block maps to form the algebraic direct limit. Each
element has a matrix representative. Its operator norm is well-defined
because the connecting maps are isometries. The ring norm and the
C-star identity follow by working in a common matrix stage.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open scoped Matrix.Norms.L2Operator

abbrev CARMatrix (n : ℕ) := Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ

/-- Iterates of the repeated-block connecting maps. -/
noncomputable def carStageMap (n m : ℕ) (h : n ≤ m) :
    CARMatrix n →⋆ₐ[ℂ] CARMatrix m :=
  Nat.leRecOn (C := fun k => CARMatrix n →⋆ₐ[ℂ] CARMatrix k) h
    (fun {k} f => (carMatrixStep k).comp f) (StarAlgHom.id ℂ (CARMatrix n))

theorem carStageMap_self (n : ℕ) : carStageMap n n le_rfl = StarAlgHom.id ℂ (CARMatrix n) :=
  Nat.leRecOn_self _

theorem carStageMap_succ {n m : ℕ} (h : n ≤ m) :
    carStageMap n (m + 1) (h.trans (Nat.le_succ _)) = (carMatrixStep m).comp (carStageMap n m h) :=
  Nat.leRecOn_succ h _

private theorem carStageMap_apply {n m : ℕ} (h : n ≤ m) (a : CARMatrix n) :
    carStageMap n m h a = Nat.leRecOn (C := CARMatrix) h (fun {k} => carMatrixStep k) a := by
  induction h with
  | refl =>
    rw [carStageMap_self, Nat.leRecOn_self] <;> rfl
  | step h ih =>
    rw [carStageMap_succ h, StarAlgHom.comp_apply, Nat.leRecOn_succ h, ih]

instance carStageDirectedSystem : DirectedSystem CARMatrix (carStageMap · · ·) where
  map_self := by
    intro n a
    change carStageMap n n le_rfl a = a
    rw [carStageMap_self] <;> rfl
  map_map := by
    intro k j i hij hjk a
    change carStageMap j k hjk (carStageMap i j hij a) = carStageMap i k (hij.trans hjk) a
    simp only [carStageMap_apply, Nat.leRecOn_trans hij hjk]

theorem carStageMap_isometry (n m : ℕ) (h : n ≤ m) : Isometry (carStageMap n m h) := by
  induction h with
  | refl =>
    rw [carStageMap_self]
    exact isometry_id
  | step h ih =>
    rw [carStageMap_succ h]
    exact (carMatrixStep_isometry _).comp ih

/-- Algebraic direct limit of the full matrix stages. -/
abbrev CARAlgebraic := DirectLimit CARMatrix carStageMap

/-- The canonical algebraic embedding of a CAR matrix stage. -/
noncomputable def carAlgebraicInclusion (n : ℕ) : CARMatrix n →⋆ₐ[ℂ] CARAlgebraic where
  toAlgHom := DirectLimit.Algebra.of CARMatrix carStageMap n
  map_star' a := (DirectLimit.star_def (f := carStageMap) n a).symm

theorem carAlgebraicInclusion_apply (n : ℕ) (a : CARMatrix n) :
    carAlgebraicInclusion n a = (⟦⟨n, a⟩⟧ : CARAlgebraic) := rfl

theorem carAlgebraicInclusion_comp {n m : ℕ} (h : n ≤ m) :
    (carAlgebraicInclusion m).comp (carStageMap n m h) = carAlgebraicInclusion n := by
  ext a
  exact DirectLimit.mk_apply n m a h

theorem carAlgebraicInclusion_injective (n : ℕ) : Function.Injective (carAlgebraicInclusion n) :=
  DirectLimit.mk_injective carStageMap (fun i j h => (carStageMap_isometry i j h).injective) n

theorem carAlgebraic_exists_inclusion (x : CARAlgebraic) :
    ∃ n a, x = carAlgebraicInclusion n a :=
  DirectLimit.exists_eq_mk carStageMap x

noncomputable def carAlgebraicNorm (x : CARAlgebraic) : ℝ :=
  DirectLimit.lift carStageMap (fun _ a => ‖a‖)
    (fun i j h a =>
      ((carStageMap_isometry i j h).norm_map_of_map_zero (map_zero _) a).symm) x

private theorem carAlgebraicNorm_inclusion (n : ℕ) (a : CARMatrix n) :
    carAlgebraicNorm (carAlgebraicInclusion n a) = ‖a‖ := rfl

noncomputable def carAlgebraicRingNorm : RingNorm CARAlgebraic where
  toFun := carAlgebraicNorm
  map_zero' := by rw [← map_zero (carAlgebraicInclusion 0), carAlgebraicNorm_inclusion, norm_zero]
  add_le' x y := by
    obtain ⟨n, a, b, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ carStageMap x y
    change carAlgebraicNorm (carAlgebraicInclusion n a + carAlgebraicInclusion n b) ≤ ‖a‖ + ‖b‖
    rw [← map_add, carAlgebraicNorm_inclusion]
    exact norm_add_le a b
  neg' x := by
    obtain ⟨n, a, rfl⟩ := carAlgebraic_exists_inclusion x
    rw [← map_neg, carAlgebraicNorm_inclusion, carAlgebraicNorm_inclusion, norm_neg]
  mul_le' x y := by
    obtain ⟨n, a, b, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ carStageMap x y
    change carAlgebraicNorm (carAlgebraicInclusion n a * carAlgebraicInclusion n b) ≤ ‖a‖ * ‖b‖
    rw [← map_mul, carAlgebraicNorm_inclusion]
    exact norm_mul_le a b
  eq_zero_of_map_eq_zero' x hx := by
    obtain ⟨n, a, rfl⟩ := carAlgebraic_exists_inclusion x
    change ‖a‖ = 0 at hx
    rw [norm_eq_zero.mp hx, map_zero]

noncomputable instance carAlgebraicNormedRing : NormedRing CARAlgebraic :=
  carAlgebraicRingNorm.toNormedRing

theorem norm_carAlgebraicInclusion (n : ℕ) (a : CARMatrix n) :
    ‖carAlgebraicInclusion n a‖ = ‖a‖ := rfl

noncomputable instance carAlgebraicNormedAlgebra : NormedAlgebra ℂ CARAlgebraic where
  __ := (inferInstance : Algebra ℂ CARAlgebraic)
  norm_smul_le z x := by
    obtain ⟨n, a, rfl⟩ := carAlgebraic_exists_inclusion x
    rw [← map_smul, norm_carAlgebraicInclusion, norm_carAlgebraicInclusion]
    exact (norm_smul z a).le

instance carAlgebraicCStarRing : CStarRing CARAlgebraic where
  norm_mul_self_le x := by
    obtain ⟨n, a, rfl⟩ := carAlgebraic_exists_inclusion x
    rw [← map_star, ← map_mul, norm_carAlgebraicInclusion, norm_carAlgebraicInclusion]
    exact CStarRing.norm_mul_self_le a

end Papers.DixmierSpectra260926319v2.Certificate
