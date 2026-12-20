module

public import Toolkit.Foundations.Operator.HilbertWordGaugeAlgebra

/-!
# The circle action on the generated word Toeplitz algebra

The circle conjugations restrict to automorphisms by applying the
invariance result to a phase and its inverse. The coefficient action
is fixed and the letter creators have degree one.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open scoped CStarAlgebra

variable {I J A H : Type*} [DecidableEq I] [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "W" => WordHilbertSum I H
local notation "Operators" => W →L[ℂ] W

variable (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ)
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
  (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 I ℂ →L[ℂ] HilbertSumL2 I ℂ))

local notation "K" => wordConcreteToeplitzModel e π ρ

def wordConcreteGaugeHom (z : Circle) : K →⋆ₐ[ℂ] K :=
  let F : Operators →⋆ₐ[ℂ] Operators :=
    (wordGaugeCircle (I := I) (H := H) z).conjStarAlgEquiv.toStarAlgHom
  let G : K →⋆ₐ[ℂ] Operators := F.comp (StarSubalgebra.subtype K)
  G.codRestrict K (fun b =>
    wordGauge_mapsTo_wordConcreteToeplitzModel e π ρ (z : ℂ) (Circle.norm_coe z) b.property)

private theorem wordConcreteGaugeHom_coe_apply (z : Circle) (b : K) :
    (wordConcreteGaugeHom e π ρ z b : Operators) =
      (wordGaugeCircle (I := I) (H := H) z).conjStarAlgEquiv (b : Operators) :=
  rfl

theorem wordConcreteGaugeHom_bijective (z : Circle) :
    Function.Bijective (wordConcreteGaugeHom e π ρ z) := by
  let U : W ≃ₗᵢ[ℂ] W := wordGaugeCircle (I := I) (H := H) z
  let V : Operators ≃⋆ₐ[ℂ] Operators := U.conjStarAlgEquiv
  have hinj : Function.Injective (fun x : Operators => V x) := by
    intro x y h
    calc
      x = V.symm (V x) := (StarAlgEquiv.symm_apply_apply V x).symm
      _ = V.symm (V y) := congrArg (fun w : Operators => V.symm w) h
      _ = y := StarAlgEquiv.symm_apply_apply V y
  constructor
  · intro b c h
    apply Subtype.ext
    apply hinj
    calc
      V (b : Operators) = (wordConcreteGaugeHom e π ρ z b : Operators) :=
        (wordConcreteGaugeHom_coe_apply e π ρ z b).symm
      _ = (wordConcreteGaugeHom e π ρ z c : Operators) :=
        congrArg (fun x : K => (x : Operators)) h
      _ = V (c : Operators) := wordConcreteGaugeHom_coe_apply e π ρ z c
  · intro b
    let c : K := wordConcreteGaugeHom e π ρ z⁻¹ b
    refine ⟨c, Subtype.ext ?_⟩
    have hinv :
        (wordGaugeCircle (I := I) (H := H) z⁻¹).conjStarAlgEquiv = V.symm := by
      calc
        _ = U.symm.conjStarAlgEquiv :=
          congrArg (fun u : W ≃ₗᵢ[ℂ] W => u.conjStarAlgEquiv)
            (wordGaugeCircle_inv (I := I) (H := H) z)
        _ = V.symm := (LinearIsometryEquiv.symm_conjStarAlgEquiv U).symm
    have hc : (c : Operators) = V.symm (b : Operators) :=
      (wordConcreteGaugeHom_coe_apply e π ρ z⁻¹ b).trans
        (DFunLike.congr_fun hinv (b : Operators))
    calc
      (wordConcreteGaugeHom e π ρ z c : Operators) = V (c : Operators) :=
        wordConcreteGaugeHom_coe_apply e π ρ z c
      _ = V (V.symm (b : Operators)) := congrArg (fun x : Operators => V x) hc
      _ = (b : Operators) := StarAlgEquiv.apply_symm_apply V (b : Operators)

def wordConcreteGaugeAutomorphism (z : Circle) : K ≃⋆ₐ[ℂ] K :=
  StarAlgEquiv.ofBijective (wordConcreteGaugeHom e π ρ z) (wordConcreteGaugeHom_bijective e π ρ z)

theorem wordConcreteGaugeAutomorphism_coe_apply (z : Circle) (b : K) :
    (wordConcreteGaugeAutomorphism e π ρ z b : Operators) =
      (wordGaugeCircle (I := I) (H := H) z).conjStarAlgEquiv (b : Operators) := by
  change ((StarAlgEquiv.ofBijective (wordConcreteGaugeHom e π ρ z)
    (wordConcreteGaugeHom_bijective e π ρ z) b : K) : Operators) = _
  rw [StarAlgEquiv.coe_ofBijective] <;> exact wordConcreteGaugeHom_coe_apply e π ρ z b

def wordConcreteGaugeAction : Circle →* (K ≃⋆ₐ[ℂ] K) where
  toFun := wordConcreteGaugeAutomorphism e π ρ
  map_one' := by
    apply StarAlgEquiv.ext
    intro b
    apply Subtype.ext
    change (wordConcreteGaugeAutomorphism e π ρ 1 b : Operators) = (b : Operators)
    rw [wordConcreteGaugeAutomorphism_coe_apply, wordGaugeCircle_one] <;> rfl
  map_mul' z s := by
    apply StarAlgEquiv.ext
    intro b
    apply Subtype.ext
    change (wordConcreteGaugeAutomorphism e π ρ (z * s) b : Operators) =
      (wordConcreteGaugeAutomorphism e π ρ z (wordConcreteGaugeAutomorphism e π ρ s b) : Operators)
    rw [wordConcreteGaugeAutomorphism_coe_apply, wordConcreteGaugeAutomorphism_coe_apply,
      wordConcreteGaugeAutomorphism_coe_apply, wordGaugeCircle_mul,
      LinearIsometryEquiv.conjStarAlgEquiv_trans] <;> rfl

set_option maxHeartbeats 800000 in
-- The subtype-valued action is compared to the continuous ambient phase map pointwise.
theorem continuous_wordConcreteGaugeAction_apply (b : K) :
    Continuous (fun z : Circle => wordConcreteGaugeAction e π ρ z b) := by
  let phase (z : Circle) : WordGaugePhase := ⟨(z : ℂ), Circle.norm_coe z⟩
  have hphase : Continuous phase := continuous_subtype_val.subtype_mk _
  let g (z : WordGaugePhase) : Operators :=
    (wordGaugeEquiv (I := I) (H := H) z.val z.property).conjStarAlgEquiv (b : Operators)
  have hg : Continuous g :=
    continuous_wordGauge_conj_on_model (I := I) (J := J) (A := A) (H := H)
      e π ρ (b : Operators) b.property
  have hcomp : Continuous (g ∘ phase) := hg.comp hphase
  have hfun :
      (fun z : Circle => (wordConcreteGaugeAction e π ρ z b : Operators)) = g ∘ phase := by
    funext z
    change (wordConcreteGaugeAutomorphism e π ρ z b : Operators) = g (phase z)
    calc
      _ = (wordGaugeCircle (I := I) (H := H) z).conjStarAlgEquiv (b : Operators) :=
        wordConcreteGaugeAutomorphism_coe_apply e π ρ z b
      _ = g (phase z) := rfl
  apply continuous_induced_rng.2
  change Continuous (fun z : Circle => (wordConcreteGaugeAction e π ρ z b : Operators))
  rw [hfun]
  exact hcomp

#print axioms wordConcreteGaugeAction
#print axioms continuous_wordConcreteGaugeAction_apply

end Toolkit.Foundations.Operator
