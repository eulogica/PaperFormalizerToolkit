module

public import Toolkit.Foundations.Operator.WordToeplitzLeftRange
public import Toolkit.Foundations.Operator.WordToeplitzRightAction

/-!
# The left action on completed word Toeplitz columns

Transport coefficient multiplication back through the faithful row
embedding. The paired range identity gives covariance with the row map
for every vacuum representation.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

variable {I A : Type*} [DecidableEq I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

local notation:max "WordVacuum[" i "]" => HilbertSumL2 i ℂ
local notation:max "Column[" i "," R "]" => CStarStandardColumn i R
local notation:max "WordEnd[" i "]" =>
  (WordHilbertSum i (WordVacuum[i]) →L[ℂ] WordHilbertSum i (WordVacuum[i]))

variable (ρ : A →⋆ₐ[ℂ] (WordVacuum[I] →L[ℂ] WordVacuum[I]))

section FaithfulAction

set_option maxHeartbeats 2000000

/-- The word coefficient homomorphism on the faithful vacuum model. -/
abbrev wordFaithfulCoefficient : A →⋆ₐ[ℂ] WordEnd[I] :=
  wordCoefficientRepresentation (I := I) (J := I) (H := WordVacuum[I])
    (LinearIsometryEquiv.refl ℂ (WordVacuum[I])) ρ ρ

/-- The completed row on the faithful vacuum model. -/
abbrev wordFaithfulRow : Column[I,A] →L[ℂ] WordEnd[I] :=
  wordToeplitzCompletedRow (I := I) (A := A) (H := WordVacuum[I])
    (wordFaithfulCoefficient (I := I) ρ)

theorem wordFaithfulCoefficient_injective (hρ : Function.Injective ρ) :
    Function.Injective (wordFaithfulCoefficient (I := I) ρ) := by
  unfold wordFaithfulCoefficient
  exact injective_wordCoefficientRepresentation_of_vacuum (I := I) (J := I)
    (H := WordVacuum[I]) (LinearIsometryEquiv.refl ℂ (WordVacuum[I])) ρ ρ hρ

theorem wordFaithfulRow_injective (hρ : Function.Injective ρ) :
    Function.Injective (wordFaithfulRow (I := I) ρ) := by
  unfold wordFaithfulRow
  exact (wordToeplitzCompletedRowIsometry (I := I) (A := A) (H := WordVacuum[I])
    (wordFaithfulCoefficient (I := I) ρ)
    (wordFaithfulCoefficient_injective (I := I) ρ hρ)).injective

theorem exists_wordColumnLeft_eq (hρ : Function.Injective ρ) (a : A) (x : Column[I,A]) :
    ∃ y : Column[I,A], wordFaithfulRow (I := I) ρ y =
      wordFaithfulCoefficient (I := I) ρ a * wordFaithfulRow (I := I) ρ x := by
  let e := LinearIsometryEquiv.refl ℂ (WordVacuum[I])
  obtain ⟨y, hy, _⟩ := exists_wordToeplitzPairedRow_left
    (I := I) (J₀ := I) (H₀ := WordVacuum[I]) (J := I) (H := WordVacuum[I])
    e e ρ ρ ρ hρ a x
  exact ⟨y, hy⟩

variable (hρ : Function.Injective ρ)

/-- Recover coefficient multiplication from its image in the faithful row. -/
def wordColumnLeft (a : A) (x : Column[I,A]) : Column[I,A] :=
  Classical.choose (exists_wordColumnLeft_eq (I := I) ρ hρ a x)

theorem wordFaithfulRow_left (a : A) (x : Column[I,A]) :
    wordFaithfulRow (I := I) ρ (wordColumnLeft (I := I) ρ hρ a x) =
      wordFaithfulCoefficient (I := I) ρ a * wordFaithfulRow (I := I) ρ x :=
  Classical.choose_spec (exists_wordColumnLeft_eq (I := I) ρ hρ a x)

/-- The left action of a coefficient as a bounded linear map. -/
def wordColumnLeftCLM (a : A) : Column[I,A] →L[ℂ] Column[I,A] := by
  let row : Column[I,A] →L[ℂ] WordEnd[I] := wordFaithfulRow (I := I) ρ
  let coeff : WordEnd[I] := wordFaithfulCoefficient (I := I) ρ a
  let act : Column[I,A] → Column[I,A] := wordColumnLeft (I := I) ρ hρ a
  have hinj : Function.Injective row := wordFaithfulRow_injective (I := I) ρ hρ
  have hrow (x : Column[I,A]) : row (act x) = coeff * row x :=
    wordFaithfulRow_left (I := I) ρ hρ a x
  have hadd (x y : Column[I,A]) : act (x + y) = act x + act y := by
    apply hinj
    calc
      row (act (x + y)) = coeff * row (x + y) := hrow (x + y)
      _ = coeff * row x + coeff * row y := by rw [map_add, mul_add]
      _ = row (act x + act y) := by rw [map_add, hrow x, hrow y]
  have hsmul (c : ℂ) (x : Column[I,A]) : act (c • x) = c • act x := by
    apply hinj
    calc
      row (act (c • x)) = coeff * row (c • x) := hrow (c • x)
      _ = c • (coeff * row x) := by rw [map_smul, mul_smul_comm]
      _ = row (c • act x) := by rw [map_smul, hrow x]
  let f : Column[I,A] →ₗ[ℂ] Column[I,A] :=
    { toFun := act
      map_add' := hadd
      map_smul' := fun c x => by simpa only [RingHom.id_apply] using hsmul c x }
  have hnorm (x : Column[I,A]) : ‖row x‖ = ‖x‖ :=
    norm_wordToeplitzCompletedRow_of_injective (I := I) (A := A) (H := WordVacuum[I])
      (wordFaithfulCoefficient (I := I) ρ)
      (wordFaithfulCoefficient_injective (I := I) ρ hρ) x
  refine f.mkContinuous ‖coeff‖ ?_
  intro x
  change ‖act x‖ ≤ ‖coeff‖ * ‖x‖
  calc
    ‖act x‖ = ‖row (act x)‖ := (hnorm (act x)).symm
    _ = ‖coeff * row x‖ := congrArg norm (hrow x)
    _ ≤ ‖coeff‖ * ‖row x‖ := norm_mul_le _ _
    _ = ‖coeff‖ * ‖x‖ := congrArg (fun t : ℝ => ‖coeff‖ * t) (hnorm x)

@[simp]
theorem wordColumnLeftCLM_apply (a : A) (x : Column[I,A]) :
    wordColumnLeftCLM (I := I) ρ hρ a x = wordColumnLeft (I := I) ρ hρ a x := rfl

/-- The left coefficient action on the completed standard columns. -/
def wordColumnLeftAction : A →ₐ[ℂ] (Column[I,A] →L[ℂ] Column[I,A]) := by
  let row : Column[I,A] →L[ℂ] WordEnd[I] := wordFaithfulRow (I := I) ρ
  let coeff : A →⋆ₐ[ℂ] WordEnd[I] := wordFaithfulCoefficient (I := I) ρ
  let act : A → Column[I,A] → Column[I,A] := wordColumnLeft (I := I) ρ hρ
  let T : A → (Column[I,A] →L[ℂ] Column[I,A]) := wordColumnLeftCLM (I := I) ρ hρ
  have hinj : Function.Injective row := wordFaithfulRow_injective (I := I) ρ hρ
  have happly (a : A) (x : Column[I,A]) : T a x = act a x :=
    wordColumnLeftCLM_apply (I := I) ρ hρ a x
  have hrow (a : A) (x : Column[I,A]) : row (act a x) = coeff a * row x :=
    wordFaithfulRow_left (I := I) ρ hρ a x
  refine
    { toFun := T
      map_one' := ?one
      map_mul' := ?mul
      map_zero' := ?zero
      map_add' := ?add
      commutes' := ?commutes }
  case one =>
    apply ContinuousLinearMap.ext
    intro x
    change T 1 x = x
    rw [happly 1 x]
    apply hinj
    rw [hrow 1 x, map_one, one_mul]
  case mul =>
    intro a b
    apply ContinuousLinearMap.ext
    intro x
    change T (a * b) x = T a (T b x)
    rw [happly (a * b) x, happly b x, happly a (act b x)]
    apply hinj
    rw [hrow (a * b) x, hrow a (act b x), hrow b x, map_mul, mul_assoc]
  case zero =>
    apply ContinuousLinearMap.ext
    intro x
    change T 0 x = 0
    rw [happly 0 x]
    apply hinj
    rw [hrow 0 x, map_zero, zero_mul, map_zero]
  case add =>
    intro a b
    apply ContinuousLinearMap.ext
    intro x
    change T (a + b) x = T a x + T b x
    rw [happly (a + b) x, happly a x, happly b x]
    apply hinj
    calc
      row (act (a + b) x) = coeff (a + b) * row x := hrow (a + b) x
      _ = coeff a * row x + coeff b * row x := by rw [map_add, add_mul]
      _ = row (act a x + act b x) := by rw [map_add, hrow a x, hrow b x]
  case commutes =>
    intro c
    apply ContinuousLinearMap.ext
    intro x
    change T (algebraMap ℂ A c) x = c • x
    rw [happly]
    apply hinj
    rw [hrow, AlgHomClass.commutes, map_smul, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]

@[simp]
theorem wordColumnLeftAction_apply (a : A) (x : Column[I,A]) :
    wordColumnLeftAction (I := I) ρ hρ a x = wordColumnLeft (I := I) ρ hρ a x := rfl

theorem wordColumnLeftAction_right (a b : A) (x : Column[I,A]) :
    wordColumnLeftAction (I := I) ρ hρ a (MulOpposite.op b • x) =
      MulOpposite.op b • wordColumnLeftAction (I := I) ρ hρ a x := by
  let row : Column[I,A] →L[ℂ] WordEnd[I] := wordFaithfulRow (I := I) ρ
  let coeff : A →⋆ₐ[ℂ] WordEnd[I] := wordFaithfulCoefficient (I := I) ρ
  let act : Column[I,A] → Column[I,A] := wordColumnLeft (I := I) ρ hρ a
  have hleft (y : Column[I,A]) : row (act y) = coeff a * row y :=
    wordFaithfulRow_left (I := I) ρ hρ a y
  have hright (y : Column[I,A]) : row (MulOpposite.op b • y) = row y * coeff b :=
    wordToeplitzCompletedRow_right (I := I) (A := A) (H := WordVacuum[I]) coeff y b
  simp only [wordColumnLeftAction_apply]
  apply (wordFaithfulRow_injective (I := I) ρ hρ)
  change row (act (MulOpposite.op b • x)) = row (MulOpposite.op b • act x)
  rw [hleft (MulOpposite.op b • x), hright x, hright (act x), hleft x, mul_assoc]

theorem wordColumnLeftAction_adjoint (a : A) (x y : Column[I,A]) :
    inner Aᵐᵒᵖ (wordColumnLeftAction (I := I) ρ hρ a x) y =
      inner Aᵐᵒᵖ x (wordColumnLeftAction (I := I) ρ hρ (star a) y) := by
  let row : Column[I,A] →L[ℂ] WordEnd[I] := wordFaithfulRow (I := I) ρ
  let coeff : A →⋆ₐ[ℂ] WordEnd[I] := wordFaithfulCoefficient (I := I) ρ
  let act : A → Column[I,A] → Column[I,A] := wordColumnLeft (I := I) ρ hρ
  have hinner (v w : Column[I,A]) :
      star (row v) * row w = coeff (inner Aᵐᵒᵖ v w).unop :=
    wordToeplitzCompletedRow_inner (I := I) (A := A) (H := WordVacuum[I]) coeff v w
  have hleft (b : A) (v : Column[I,A]) : row (act b v) = coeff b * row v :=
    wordFaithfulRow_left (I := I) ρ hρ b v
  simp only [wordColumnLeftAction_apply]
  apply MulOpposite.unop_injective
  apply (wordFaithfulCoefficient_injective (I := I) ρ hρ)
  change coeff (inner Aᵐᵒᵖ (act a x) y).unop =
    coeff (inner Aᵐᵒᵖ x (act (star a) y)).unop
  rw [← hinner (act a x) y, ← hinner x (act (star a) y), hleft a x, hleft (star a) y,
    star_mul, map_star, mul_assoc]

theorem wordToeplitzCompletedRow_left {J H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (a : A) (x : Column[I,A]) :
    wordToeplitzCompletedRow (I := I) (A := A) (H := H)
        (wordCoefficientRepresentation (I := I) (J := J) (H := H) e π ρ)
        (wordColumnLeftAction (I := I) ρ hρ a x) =
      wordCoefficientRepresentation (I := I) (J := J) (H := H) e π ρ a *
        wordToeplitzCompletedRow (I := I) (A := A) (H := H)
          (wordCoefficientRepresentation (I := I) (J := J) (H := H) e π ρ) x := by
  let e₀ := LinearIsometryEquiv.refl ℂ (WordVacuum[I])
  obtain ⟨y, hy₀, hy⟩ := exists_wordToeplitzPairedRow_left
    (I := I) (J₀ := I) (H₀ := WordVacuum[I]) (J := J) (H := H) e₀ e ρ π ρ hρ a x
  have heq : wordColumnLeft (I := I) ρ hρ a x = y :=
    (wordFaithfulRow_injective (I := I) ρ hρ)
      ((wordFaithfulRow_left (I := I) ρ hρ a x).trans hy₀.symm)
  rw [wordColumnLeftAction_apply, heq]
  exact hy

end FaithfulAction

#print axioms wordColumnLeftAction_adjoint
#print axioms wordToeplitzCompletedRow_left

end Toolkit.Foundations.Operator
