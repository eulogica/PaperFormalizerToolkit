module

public import Toolkit.Foundations.Operator.L2ProductIndex
public import Toolkit.Foundations.Operator.HilbertWordCreation
public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSCodeSum
public import Mathlib.Logic.Denumerable

/-!
# Fixed output coordinates for Fock induction

Every positive finite or countably infinite vacuum dimension gives a
word Hilbert sum with a countably infinite orthonormal basis. Reindex
this basis by the natural numbers for the common output space.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator

variable {I J H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Reindex the square-summable Hilbert sum by an equivalence. -/
def l2ReindexEquiv (e : I ≃ J) : HilbertSumL2 I H ≃ₗᵢ[ℂ] HilbertSumL2 J H :=
  LinearIsometryEquiv.ofSurjective (l2ExtendLinearIsometry e.toEmbedding) (by
    intro w
    refine ⟨l2Extend e.symm.toEmbedding w, ?_⟩
    apply lp.ext
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    change l2Extend e.toEmbedding (l2Extend e.symm.toEmbedding w) (e i) = w (e i)
    calc
      l2Extend e.toEmbedding (l2Extend e.symm.toEmbedding w) (e i) =
          l2Extend e.symm.toEmbedding w i :=
        l2Extend_apply_image e.toEmbedding (l2Extend e.symm.toEmbedding w) i
      _ = w (e i) := by
        simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using
          l2Extend_apply_image e.symm.toEmbedding w (e i))

/-- Identify the word space for the fixed vacuum dimension with ℓ²(ℕ). -/
def fockGNSOutputEquiv (d : Option ℕ) :
    WordHilbertSum ℕ (GNSModel (GNSPositiveDimensionIndex d)) ≃ₗᵢ[ℂ] GNSModel ℕ := by
  classical
  let j : GNSPositiveDimensionIndex d := by
    cases d with
    | none => exact (0 : ℕ)
    | some n => exact (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))
  letI : Countable (GNSPositiveDimensionIndex d) := by
    cases d with
    | none => exact (inferInstance : Countable ℕ)
    | some n => exact (inferInstance : Countable (Fin (n + 1)))
  letI : Infinite (List ℕ × GNSPositiveDimensionIndex d) :=
    Infinite.of_injective (fun n : ℕ => ([n], j)) (by
      intro n m h
      exact (List.cons.inj (congrArg Prod.fst h)).1)
  let e : (List ℕ × GNSPositiveDimensionIndex d) ≃ ℕ :=
    Classical.choice inferInstance
  exact l2ProductIndexEquiv.trans (l2ReindexEquiv e)

#print axioms fockGNSOutputEquiv

end Papers.DixmierSpectra260926319v2.Certificate

