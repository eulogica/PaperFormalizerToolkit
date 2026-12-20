module

public import Toolkit.Foundations.Operator.HilbertWordIntertwiner
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The vacuum sector of orthogonal isometries

The joint kernel of the adjoints is a closed submodule. Its translates
by finite words form an orthogonal family of isometrically embedded copies.
The resulting Hilbert-sum isometry intertwines creation and annihilation.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open scoped ENNReal InnerProductSpace

variable {I H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : I → H →L[ℂ] H)

/-- The common kernel of the adjoints of the prescribed generators. -/
def orthogonalIsometryVacuum : Submodule ℂ H :=
  ⨅ i, LinearMap.ker (S i).adjoint.toLinearMap

theorem mem_orthogonalIsometryVacuum (x : H) :
    x ∈ orthogonalIsometryVacuum S ↔ ∀ i : I, (S i).adjoint x = 0 := by
  simp only [orthogonalIsometryVacuum, Submodule.mem_iInf, LinearMap.mem_ker] <;> rfl

theorem isClosed_orthogonalIsometryVacuum :
    IsClosed (orthogonalIsometryVacuum S : Set H) := by
  rw [orthogonalIsometryVacuum, Submodule.coe_iInf]
  exact isClosed_iInter fun i => (S i).adjoint.isClosed_ker

instance instCompleteSpaceOrthogonalIsometryVacuum :
    CompleteSpace (orthogonalIsometryVacuum S) :=
  (isClosed_orthogonalIsometryVacuum S).completeSpace_coe

theorem orthogonalIsometryVacuum_adjoint_apply (i : I)
    (x : orthogonalIsometryVacuum S) : (S i).adjoint (x : H) = 0 :=
  (mem_orthogonalIsometryVacuum S (x : H)).mp x.property i

/-- The word operator, with its first letter acting last on a vector. -/
def orthogonalIsometryWord : List I → H →L[ℂ] H
  | [] => ContinuousLinearMap.id ℂ H
  | i :: w => (S i).comp (orthogonalIsometryWord w)

@[simp]
theorem orthogonalIsometryWord_nil_apply (x : H) :
    orthogonalIsometryWord S [] x = x :=
  rfl

@[simp]
theorem orthogonalIsometryWord_cons_apply (i : I) (w : List I) (x : H) :
    orthogonalIsometryWord S (i :: w) x = S i (orthogonalIsometryWord S w x) :=
  rfl

theorem orthogonalIsometryWord_append_apply (u v : List I) (x : H) :
    orthogonalIsometryWord S (u ++ v) x =
      orthogonalIsometryWord S u (orthogonalIsometryWord S v x) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
      simp only [List.cons_append, orthogonalIsometryWord_cons_apply, ih]

theorem orthogonalIsometry_adjoint_apply_self
    (hself : ∀ i, (S i).adjoint * S i = 1) (i : I) (x : H) :
    (S i).adjoint (S i x) = x := by
  simpa only [mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun (hself i) x

theorem orthogonalIsometry_adjoint_apply_other
    (horth : ∀ i j, i ≠ j → (S i).adjoint * S j = 0)
    {i j : I} (hij : i ≠ j) (x : H) : (S i).adjoint (S j x) = 0 := by
  simpa only [mul_apply_eq_comp, zero_apply] using DFunLike.congr_fun (horth i j hij) x

theorem orthogonalIsometryWord_adjoint_apply_self
    (hself : ∀ i, (S i).adjoint * S i = 1) (u : List I) (x : H) :
    (orthogonalIsometryWord S u).adjoint (orthogonalIsometryWord S u x) = x := by
  induction u with
  | nil =>
      simp only [orthogonalIsometryWord, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.id_apply]
  | cons i u ih =>
      simp only [orthogonalIsometryWord, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.comp_apply, orthogonalIsometry_adjoint_apply_self S hself i, ih]

theorem orthogonalIsometryWord_adjoint_apply_prefix
    (hself : ∀ i, (S i).adjoint * S i = 1) (u v : List I) (x : H) :
    (orthogonalIsometryWord S u).adjoint (orthogonalIsometryWord S (u ++ v) x) =
      orthogonalIsometryWord S v x := by
  rw [orthogonalIsometryWord_append_apply, orthogonalIsometryWord_adjoint_apply_self S hself]

theorem orthogonalIsometryWord_inner
    (hself : ∀ i, (S i).adjoint * S i = 1) (w : List I) (x y : H) :
    inner ℂ (orthogonalIsometryWord S w x) (orthogonalIsometryWord S w y) =
      inner ℂ x y := by
  rw [← (orthogonalIsometryWord S w).adjoint_inner_right,
    orthogonalIsometryWord_adjoint_apply_self S hself]

theorem orthogonalIsometryWord_norm
    (hself : ∀ i, (S i).adjoint * S i = 1) (w : List I) (x : H) :
    ‖orthogonalIsometryWord S w x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) (orthogonalIsometryWord S w x),
    norm_sq_eq_re_inner (𝕜 := ℂ) x, orthogonalIsometryWord_inner S hself]

/-- Each word operator is a linear isometry on the ambient Hilbert space. -/
def orthogonalIsometryWordLinearIsometry
    (hself : ∀ i, (S i).adjoint * S i = 1) (w : List I) : H →ₗᵢ[ℂ] H :=
  ⟨(orthogonalIsometryWord S w).toLinearMap, orthogonalIsometryWord_norm S hself w⟩

/-- Distinct words applied to vacuum vectors have orthogonal images. -/
theorem orthogonalIsometryWord_inner_of_ne
    (hself : ∀ i, (S i).adjoint * S i = 1)
    (horth : ∀ i j, i ≠ j → (S i).adjoint * S j = 0)
    (u v : List I) (huv : u ≠ v) (x y : orthogonalIsometryVacuum S) :
    inner ℂ (orthogonalIsometryWord S u (x : H)) (orthogonalIsometryWord S v (y : H)) =
      0 := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => exact (huv rfl).elim
      | cons j v =>
          simp only [orthogonalIsometryWord_nil_apply, orthogonalIsometryWord_cons_apply]
          rw [← (S j).adjoint_inner_left, orthogonalIsometryVacuum_adjoint_apply S j x,
            inner_zero_left]
  | cons i u ih =>
      cases v with
      | nil =>
          simp only [orthogonalIsometryWord_nil_apply, orthogonalIsometryWord_cons_apply]
          rw [← (S i).adjoint_inner_right, orthogonalIsometryVacuum_adjoint_apply S i y,
            inner_zero_right]
      | cons j v =>
          simp only [orthogonalIsometryWord_cons_apply]
          rw [← (S i).adjoint_inner_right]
          by_cases hij : i = j
          · subst j
            rw [orthogonalIsometry_adjoint_apply_self S hself]
            exact ih v (fun huv' => huv (congrArg (List.cons i) huv'))
          · rw [orthogonalIsometry_adjoint_apply_other S horth hij, inner_zero_right]

/-- Embed the vacuum at a single word. -/
def orthogonalIsometryWordVacuumAt
    (hself : ∀ i, (S i).adjoint * S i = 1) (w : List I) :
    orthogonalIsometryVacuum S →ₗᵢ[ℂ] H :=
  (orthogonalIsometryWordLinearIsometry S hself w).comp
    (orthogonalIsometryVacuum S).subtypeₗᵢ

@[simp]
theorem orthogonalIsometryWordVacuumAt_apply
    (hself : ∀ i, (S i).adjoint * S i = 1) (w : List I) (x : orthogonalIsometryVacuum S) :
    orthogonalIsometryWordVacuumAt S hself w x = orthogonalIsometryWord S w (x : H) :=
  rfl

theorem orthogonalIsometryWordVacuum_orthogonalFamily
    (hself : ∀ i, (S i).adjoint * S i = 1)
    (horth : ∀ i j, i ≠ j → (S i).adjoint * S j = 0) :
    OrthogonalFamily ℂ (fun _ : List I => orthogonalIsometryVacuum S)
      (orthogonalIsometryWordVacuumAt S hself) := by
  intro u v huv x y
  exact orthogonalIsometryWord_inner_of_ne S hself horth u v huv x y

/-- Sum the vacuum word copies into the ambient space. -/
def orthogonalIsometryWordVacuumIsometry
    (hself : ∀ i, (S i).adjoint * S i = 1)
    (horth : ∀ i j, i ≠ j → (S i).adjoint * S j = 0) :
    WordHilbertSum I (orthogonalIsometryVacuum S) →ₗᵢ[ℂ] H :=
  (orthogonalIsometryWordVacuum_orthogonalFamily S hself horth).linearIsometry

theorem orthogonalIsometryWordVacuumIsometry_hasSum
    (hself : ∀ i, (S i).adjoint * S i = 1)
    (horth : ∀ i j, i ≠ j → (S i).adjoint * S j = 0)
    (v : WordHilbertSum I (orthogonalIsometryVacuum S)) :
    HasSum (fun w => orthogonalIsometryWord S w (v w : H))
      (orthogonalIsometryWordVacuumIsometry S hself horth v) :=
  (orthogonalIsometryWordVacuum_orthogonalFamily S hself horth).hasSum_linearIsometry v

section Single

variable [DecidableEq I]

@[simp]
theorem orthogonalIsometryWordVacuumIsometry_single
    (hself : ∀ i, (S i).adjoint * S i = 1)
    (horth : ∀ i j, i ≠ j → (S i).adjoint * S j = 0)
    (w : List I) (x : orthogonalIsometryVacuum S) :
    orthogonalIsometryWordVacuumIsometry S hself horth
        (lp.single (E := fun _ : List I => orthogonalIsometryVacuum S) (2 : ℝ≥0∞) w x) =
      orthogonalIsometryWord S w (x : H) :=
  (orthogonalIsometryWordVacuum_orthogonalFamily S hself horth).linearIsometry_apply_single x

theorem wordCreation_adjoint_apply_single_nil (i : I) (x : H) :
    (wordCreation (H := H) i).adjoint
      (lp.single (E := fun _ : List I => H) (2 : ℝ≥0∞) [] x) = 0 := by
  apply lp.ext
  funext w
  simp only [wordCreation_adjoint_apply, lp.coeFn_zero, Pi.zero_apply]
  exact lp.single_apply_ne (E := fun _ : List I => H) (2 : ℝ≥0∞) [] x (List.cons_ne_nil i w)

theorem wordCreation_adjoint_apply_single_cons_self (i : I) (w : List I) (x : H) :
    (wordCreation (H := H) i).adjoint
      (lp.single (E := fun _ : List I => H) (2 : ℝ≥0∞) (i :: w) x) =
        lp.single (E := fun _ : List I => H) (2 : ℝ≥0∞) w x := by
  apply lp.ext
  funext v
  by_cases hv : v = w
  · subst v
    simp only [wordCreation_adjoint_apply, lp.single_apply_self]
  · have hp : i :: v ≠ i :: w := fun h => hv (List.cons.inj h).2
    rw [wordCreation_adjoint_apply,
      lp.single_apply_ne (E := fun _ : List I => H) (2 : ℝ≥0∞) (i :: w) x hp,
      lp.single_apply_ne (E := fun _ : List I => H) (2 : ℝ≥0∞) w x hv]

theorem wordCreation_adjoint_apply_single_cons_other
    {i j : I} (hij : i ≠ j) (w : List I) (x : H) :
    (wordCreation (H := H) i).adjoint
      (lp.single (E := fun _ : List I => H) (2 : ℝ≥0∞) (j :: w) x) = 0 := by
  apply lp.ext
  funext v
  simp only [wordCreation_adjoint_apply, lp.coeFn_zero, Pi.zero_apply]
  have hp : i :: v ≠ j :: w := fun h => hij (List.cons.inj h).1
  exact lp.single_apply_ne (E := fun _ : List I => H) (2 : ℝ≥0∞) (j :: w) x hp

variable (hself : ∀ i, (S i).adjoint * S i = 1)
  (horth : ∀ i j, i ≠ j → (S i).adjoint * S j = 0)

/-- The word-sum embedding respects creation by each letter. -/
theorem orthogonalIsometryWordVacuumIsometry_intertwines_creation
    (i : I) (v : WordHilbertSum I (orthogonalIsometryVacuum S)) :
    orthogonalIsometryWordVacuumIsometry S hself horth (wordCreation i v) =
      S i (orthogonalIsometryWordVacuumIsometry S hself horth v) := by
  let U := orthogonalIsometryWordVacuumIsometry S hself horth
  have h : U.toContinuousLinearMap.comp (wordCreation i) =
      (S i).comp U.toContinuousLinearMap := by
    apply lp.ext_continuousLinearMap (p := 2) ENNReal.ofNat_ne_top
    intro w
    apply ContinuousLinearMap.ext
    intro x
    change U (wordCreation i
      (lp.single (E := fun _ : List I => orthogonalIsometryVacuum S) (2 : ℝ≥0∞) w x)) =
      S i (U (lp.single (E := fun _ : List I => orthogonalIsometryVacuum S) (2 : ℝ≥0∞) w x))
    simp only [U, wordCreation_apply_single, orthogonalIsometryWordVacuumIsometry_single,
      orthogonalIsometryWord_cons_apply]
  exact DFunLike.congr_fun h v

/-- The word-sum embedding respects annihilation by each letter. -/
theorem orthogonalIsometryWordVacuumIsometry_intertwines_adjoint
    (i : I) (v : WordHilbertSum I (orthogonalIsometryVacuum S)) :
    orthogonalIsometryWordVacuumIsometry S hself horth ((wordCreation i).adjoint v) =
      (S i).adjoint (orthogonalIsometryWordVacuumIsometry S hself horth v) := by
  let U := orthogonalIsometryWordVacuumIsometry S hself horth
  have h : U.toContinuousLinearMap.comp (wordCreation i).adjoint =
      (S i).adjoint.comp U.toContinuousLinearMap := by
    apply lp.ext_continuousLinearMap (p := 2) ENNReal.ofNat_ne_top
    intro w
    apply ContinuousLinearMap.ext
    intro x
    change U ((wordCreation i).adjoint
      (lp.single (E := fun _ : List I => orthogonalIsometryVacuum S) (2 : ℝ≥0∞) w x)) =
      (S i).adjoint
        (U (lp.single (E := fun _ : List I => orthogonalIsometryVacuum S) (2 : ℝ≥0∞) w x))
    cases w with
    | nil =>
        simp only [U, wordCreation_adjoint_apply_single_nil, map_zero,
          orthogonalIsometryWordVacuumIsometry_single, orthogonalIsometryWord_nil_apply,
          orthogonalIsometryVacuum_adjoint_apply]
    | cons j w =>
        by_cases hij : i = j
        · subst j
          simp only [U, wordCreation_adjoint_apply_single_cons_self,
            orthogonalIsometryWordVacuumIsometry_single, orthogonalIsometryWord_cons_apply,
            orthogonalIsometry_adjoint_apply_self S hself]
        · simp only [U, wordCreation_adjoint_apply_single_cons_other hij, map_zero,
            orthogonalIsometryWordVacuumIsometry_single, orthogonalIsometryWord_cons_apply,
            orthogonalIsometry_adjoint_apply_other S horth hij]
  exact DFunLike.congr_fun h v

end Single

#print axioms orthogonalIsometryWord_inner_of_ne
#print axioms orthogonalIsometryWordVacuumIsometry_hasSum
#print axioms orthogonalIsometryWordVacuumIsometry_intertwines_creation
#print axioms orthogonalIsometryWordVacuumIsometry_intertwines_adjoint

end Toolkit.Foundations.Operator
