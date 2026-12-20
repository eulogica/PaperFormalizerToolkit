module

public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The repeated-block CAR embeddings

The step from size `2 ^ n` to size `2 ^ (n + 1)` repeats a matrix
over the two values of the new coordinate and reindexes the product.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open scoped Matrix.Norms.L2Operator

def repeatMatrixBlock (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ]
      Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ where
  toAlgHom :=
    { toRingHom := (Matrix.blockDiagonalRingHom (Fin d) (Fin 2) ℂ).comp
        (Pi.constRingHom (Fin 2) (Matrix (Fin d) (Fin d) ℂ))
      commutes' := fun z => by
        change Matrix.blockDiagonal (fun _ : Fin 2 =>
          algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) z) =
            algebraMap ℂ (Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) z
        simp only [Algebra.algebraMap_eq_smul_one]
        change Matrix.blockDiagonal (z • (1 : Fin 2 → Matrix (Fin d) (Fin d) ℂ)) = z • 1
        rw [Matrix.blockDiagonal_smul, Matrix.blockDiagonal_one] }
  map_star' := fun M => by
    change Matrix.blockDiagonal (fun _ : Fin 2 => M.conjTranspose) =
      (Matrix.blockDiagonal (fun _ : Fin 2 => M)).conjTranspose
    rw [Matrix.blockDiagonal_conjTranspose]

private theorem repeatMatrixBlock_injective (d : ℕ) :
    Function.Injective (repeatMatrixBlock d) := by
  intro M N h
  apply Matrix.ext
  intro i j
  have hEntry := congrArg
    (fun P : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ => P (i, 0) (j, 0)) h
  change Matrix.blockDiagonal (fun _ : Fin 2 => M) (i, 0) (j, 0) =
    Matrix.blockDiagonal (fun _ : Fin 2 => N) (i, 0) (j, 0) at hEntry
  simpa only [Matrix.blockDiagonal_apply_eq] using hEntry

def reindexMatrixStarHom {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (e : I ≃ J) :
    Matrix I I ℂ →⋆ₐ[ℂ] Matrix J J ℂ where
  toAlgHom := (Matrix.reindexAlgEquiv ℂ ℂ e).toAlgHom
  map_star' M := by
    change Matrix.reindex e e (star M) = star (Matrix.reindex e e M)
    apply Matrix.ext
    intro i j
    rfl

def carStepIndex (n : ℕ) :
    Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)

/-- The connecting star homomorphism of the CAR matrix system. -/
def carMatrixStep (n : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →⋆ₐ[ℂ]
      Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  (reindexMatrixStarHom (carStepIndex n)).comp (repeatMatrixBlock (2 ^ n))

theorem carMatrixStep_injective (n : ℕ) : Function.Injective (carMatrixStep n) := by
  have h : Function.Injective (reindexMatrixStarHom (carStepIndex n)) :=
    (Matrix.reindexAlgEquiv ℂ ℂ (carStepIndex n)).injective
  exact h.comp (repeatMatrixBlock_injective (2 ^ n))

theorem carMatrixStep_isometry (n : ℕ) : Isometry (carMatrixStep n) :=
  NonUnitalStarAlgHom.isometry (carMatrixStep n) (carMatrixStep_injective n)

end Papers.DixmierSpectra260926319v2.Certificate
