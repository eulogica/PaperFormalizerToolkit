module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic

/-! # Rank bound from an actual multiplicity embedding

Injecting m copies of an operator range into the target operator range proves
the multiplicity times rank bound. Existence of the intertwining embedding is
a hypothesis of this generic linear-algebra lemma, supplied by separate model proofs.
-/
@[expose] public section
namespace Papers.PedersenFellMooreRanks

/-- If [a linear map U embeds m copies of a finite-dimensional space injectively into another
finite-dimensional space](hyp:hU) and [applying S after U equals applying T in every copy
before U](hyp:hintertwine), then [m times the dimension of the range of T is at most the
dimension of the range of S](goal). -/
lemma multiplicity_mul_finrank_range_le
    {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K E] [FiniteDimensional K F]
    (m : ℕ) (T : E →ₗ[K] E) (S : F →ₗ[K] F)
    (U : (Fin m → E) →ₗ[K] F) (hU : Function.Injective U)
    (hintertwine : ∀ v, S (U v) = U (fun i ↦ T (v i))) :
    m * Module.finrank K (LinearMap.range T) ≤ Module.finrank K (LinearMap.range S) := by
  classical
  let R := LinearMap.range T
  let inc : (Fin m → R) →ₗ[K] (Fin m → E) :=
    LinearMap.pi (fun i ↦ R.subtype.comp (LinearMap.proj i))
  let V := U.comp inc
  have hVrange (v : Fin m → R) : V v ∈ LinearMap.range S := by
    let w : Fin m → E := fun i ↦ Classical.choose (v i).property
    refine ⟨U w, ?_⟩
    rw [hintertwine]
    apply congrArg U
    funext i
    exact Classical.choose_spec (v i).property
  let W := V.codRestrict (LinearMap.range S) hVrange
  have hinc : Function.Injective inc := by
    intro v w hvw
    funext i
    apply Subtype.ext
    exact congrFun hvw i
  have hV : Function.Injective V := hU.comp hinc
  have hW : Function.Injective W := by
    intro v w hvw
    apply hV
    exact congrArg Subtype.val hvw
  have hdim := LinearMap.finrank_le_finrank_of_injective hW
  simpa [Module.finrank_pi_fintype, R] using hdim

end Papers.PedersenFellMooreRanks


