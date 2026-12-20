module

public import Toolkit.Foundations.Operator.HilbertWordCreation
public import Mathlib.Analysis.Normed.Lp.lpHolder

/-!
# Intertwiners of the creation operators and their adjoints

An intertwiner compresses to a bounded map on the vacuum summand.
Its action at every word is given by that one map.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open scoped ENNReal

variable {I H K : Type*} [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Compress an operator between word Hilbert sums to the empty-word coordinates. -/
def wordVacuumCompress (T : WordHilbertSum I H →L[ℂ] WordHilbertSum I K) : H →L[ℂ] K :=
  (lp.evalCLM ℂ (fun _ : List I => K) 2 []).comp
    (T.comp (lp.singleContinuousLinearMap ℂ (fun _ : List I => H) 2 []))

theorem wordCreation_apply_single
    (i : I) (w : List I) (x : H) :
    wordCreation i (lp.single 2 w x) = lp.single 2 (i :: w) x :=
  l2Extend_single (wordPrefix i) w x

theorem wordIntertwiner_apply_coordinate
    (T : WordHilbertSum I H →L[ℂ] WordHilbertSum I K)
    (hCreation : ∀ i : I, ∀ v : WordHilbertSum I H,
      T (wordCreation i v) = wordCreation i (T v))
    (hAdjoint : ∀ i : I, ∀ v : WordHilbertSum I H,
      T ((wordCreation i).adjoint v) = (wordCreation i).adjoint (T v))
    (v : WordHilbertSum I H) (w : List I) :
    T v w = wordVacuumCompress T (v w) := by
  have hVacuum (x : H) :
      T (lp.single 2 ([] : List I) x) =
        lp.single 2 ([] : List I) (wordVacuumCompress T x) := by
    let x0 : WordHilbertSum I H := lp.single 2 [] x
    have h0 : ∀ i : I, (wordCreation i).adjoint x0 = 0 :=
      (wordCreation_vacuum_iff_single x0).2 ⟨x, rfl⟩
    have hT0 : ∀ i : I, (wordCreation i).adjoint (T x0) = 0 := by
      intro i
      rw [← hAdjoint, h0, map_zero]
    obtain ⟨y, hy⟩ := (wordCreation_vacuum_iff_single _).1 hT0
    have hyx : y = wordVacuumCompress T x := by
      calc
        y = lp.single (E := fun _ : List I => K) 2 [] y [] :=
          (lp.single_apply_self (E := fun _ : List I => K) 2 [] y).symm
        _ = wordVacuumCompress T x := congrArg (fun z : WordHilbertSum I K => z []) hy
    rw [← hyx]
    exact hy.symm
  have hSingle (i : List I) (x : H) :
      T (lp.single 2 i x) = lp.single 2 i (wordVacuumCompress T x) := by
    induction i with
    | nil => exact hVacuum x
    | cons j i ih =>
      calc
        T (lp.single 2 (j :: i) x) = T (wordCreation j (lp.single 2 i x)) := by
          rw [wordCreation_apply_single]
        _ = wordCreation j (T (lp.single 2 i x)) := hCreation _ _
        _ = lp.single 2 (j :: i) (wordVacuumCompress T x) := by
          rw [ih, wordCreation_apply_single]
  have h :
      (lp.evalCLM ℂ (fun _ : List I => K) 2 w).comp T =
        (wordVacuumCompress T).comp (lp.evalCLM ℂ (fun _ : List I => H) 2 w) := by
    apply lp.ext_continuousLinearMap (p := 2) ENNReal.ofNat_ne_top
    intro i
    apply ContinuousLinearMap.ext
    intro x
    change T (lp.single 2 i x) w =
      wordVacuumCompress T (lp.single (E := fun _ : List I => H) 2 i x w)
    rw [hSingle]
    by_cases hwi : w = i
    · subst w
      simp only [lp.single_apply_self]
    · simp only [lp.single_apply_ne (E := fun _ : List I => H) 2 i x hwi,
        lp.single_apply_ne (E := fun _ : List I => K) 2 i (wordVacuumCompress T x) hwi,
        map_zero]
  exact DFunLike.congr_fun h v

/-- Apply a single coefficient operator at every word. -/
def wordPointwise (R : H →L[ℂ] K) : WordHilbertSum I H →L[ℂ] WordHilbertSum I K :=
  lp.mapCLM 2 (fun _ : List I => R) (norm_nonneg R) fun _ => le_rfl

@[simp]
theorem wordPointwise_apply (R : H →L[ℂ] K) (v : WordHilbertSum I H) (w : List I) :
    wordPointwise R v w = R (v w) := rfl

theorem wordPointwise_intertwines_creation (R : H →L[ℂ] K) (i : I)
    (v : WordHilbertSum I H) :
    wordPointwise R (wordCreation i v) = wordCreation i (wordPointwise R v) := by
  apply lp.ext
  funext w
  change R (wordCreation i v w) = wordCreation i (wordPointwise R v) w
  by_cases hw : w ∈ Set.range (wordPrefix i)
  · obtain ⟨z, rfl⟩ := hw
    change R (wordCreation i v (i :: z)) = wordCreation i (wordPointwise R v) (i :: z)
    simp only [wordCreation_apply_prefix, wordPointwise_apply]
  · have hH : wordCreation i v w = 0 := l2Extend_apply_outside (wordPrefix i) v hw
    have hK : wordCreation i (wordPointwise R v) w = 0 :=
      l2Extend_apply_outside (wordPrefix i) (wordPointwise R v) hw
    rw [hH, hK, map_zero]

theorem wordPointwise_intertwines_adjoint (R : H →L[ℂ] K) (i : I)
    (v : WordHilbertSum I H) :
    wordPointwise R ((wordCreation i).adjoint v) =
      (wordCreation i).adjoint (wordPointwise R v) := by
  apply lp.ext
  funext w
  simp only [wordPointwise_apply, wordCreation_adjoint_apply]

/-- Intertwiners of creation and annihilation are precisely the operators
that act coordinatewise by one map on the coefficient spaces. -/
theorem wordIntertwiner_iff (T : WordHilbertSum I H →L[ℂ] WordHilbertSum I K) :
    ((∀ i : I, ∀ v : WordHilbertSum I H, T (wordCreation i v) = wordCreation i (T v)) ∧
      (∀ i : I, ∀ v : WordHilbertSum I H,
        T ((wordCreation i).adjoint v) = (wordCreation i).adjoint (T v))) ↔
      ∃ R : H →L[ℂ] K, T = wordPointwise R := by
  constructor
  · rintro ⟨hCreate, hAdj⟩
    refine ⟨wordVacuumCompress T, ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext w
    exact wordIntertwiner_apply_coordinate T hCreate hAdj v w
  · rintro ⟨R, rfl⟩
    exact ⟨wordPointwise_intertwines_creation R, wordPointwise_intertwines_adjoint R⟩

#print axioms wordIntertwiner_iff

end Toolkit.Foundations.Operator
