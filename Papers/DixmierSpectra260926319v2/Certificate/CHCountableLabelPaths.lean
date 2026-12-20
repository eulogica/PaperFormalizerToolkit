module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic

/-!
# Compatible paths through countable varying label spaces

For a sequence of standard Borel label spaces and measurable surjective
bonding maps, the compatible inverse-limit paths form a standard Borel space.
Coordinate maps are measurable and onto. The set-theoretic surjectivity proof
chooses preimages but asserts no measurable sections.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory Set

variable {T : ℕ → Type*} [∀ n, MeasurableSpace (T n)] [∀ n, StandardBorelSpace (T n)]

/-- A sequence is compatible when each adjacent bonding map sends its later
coordinate to its earlier coordinate. -/
def compatibleLabelPathSet (bond : ∀ n, T (n + 1) → T n) : Set (∀ n, T n) :=
  {x | ∀ n, bond n (x (n + 1)) = x n}

/-- The subtype of compatible sequences for a varying system of label types. -/
abbrev CompatibleLabelPath (bond : ∀ n, T (n + 1) → T n) :=
  {x : ∀ n, T n // x ∈ compatibleLabelPathSet bond}

theorem measurableSet_compatibleLabelPathSet (bond : ∀ n, T (n + 1) → T n)
    (hBondMeas : ∀ n, Measurable (bond n)) :
    MeasurableSet (compatibleLabelPathSet bond) := by
  have hEq : compatibleLabelPathSet bond =
      ⋂ n, {x : ∀ n, T n | bond n (x (n + 1)) = x n} := by
    ext x
    simp [compatibleLabelPathSet]
  rw [hEq]
  exact MeasurableSet.iInter fun n =>
    measurableSet_eq_fun ((hBondMeas n).comp (measurable_pi_apply (n + 1)))
      (measurable_pi_apply n)

theorem standardBorelSpace_compatibleLabelPath (bond : ∀ n, T (n + 1) → T n)
    (hBondMeas : ∀ n, Measurable (bond n)) :
    StandardBorelSpace (CompatibleLabelPath bond) :=
  (measurableSet_compatibleLabelPathSet bond hBondMeas).standardBorel

/-- Evaluation at a fixed coordinate. -/
def compatibleLabelPathCoordinate (bond : ∀ n, T (n + 1) → T n) (n : ℕ)
    (x : CompatibleLabelPath bond) : T n := x.val n

theorem measurable_compatibleLabelPathCoordinate (bond : ∀ n, T (n + 1) → T n)
    (n : ℕ) : Measurable (compatibleLabelPathCoordinate bond n) :=
  (measurable_pi_apply n).comp measurable_subtype_coe

section Surjectivity

variable (bond : ∀ n, T (n + 1) → T n)
  (hBondSurj : ∀ n, Function.Surjective (bond n))

/-- Choose a set-theoretic lift through one surjective bonding map. This
choice is only used to prove that the inverse-limit coordinate maps are onto;
no measurability of these lifts is claimed. -/
noncomputable def chosenBondLift (n : ℕ) (x : T n) : T (n + 1) :=
  Classical.choose (hBondSurj n x)

theorem bond_chosenBondLift (n : ℕ) (x : T n) :
    bond n (chosenBondLift bond hBondSurj n x) = x :=
  Classical.choose_spec (hBondSurj n x)

/-- Given a point at coordinate n, pull it back through the finitely many
earlier bonding maps. -/
def backwardLabelValue : (n : ℕ) → T n → (k : ℕ) → k ≤ n → T k
  | 0, x, k, hk => by
      have h : k = 0 := by omega
      subst k
      exact x
  | n + 1, x, k, hk =>
      if h : k = n + 1 then h.symm ▸ x
      else backwardLabelValue n (bond n x) k (by omega)

theorem backwardLabelValue_at_top (n : ℕ) (x : T n) :
    backwardLabelValue bond n x n (Nat.le_refl n) = x := by
  induction n with
  | zero => simp [backwardLabelValue]
  | succ n ih => simp [backwardLabelValue]

theorem backwardLabelValue_step (n : ℕ) (x : T n) (k : ℕ) (hk : k < n) :
    backwardLabelValue bond n x k (Nat.le_of_lt hk) =
      bond k (backwardLabelValue bond n x (k + 1) (Nat.succ_le_of_lt hk)) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
      by_cases hkn : k = n
      · subst k
        simp [backwardLabelValue, backwardLabelValue_at_top]
      · have hk' : k < n := by omega
        have h0 : k ≠ n + 1 := by omega
        have h1 : k + 1 ≠ n + 1 := by omega
        simp only [backwardLabelValue, dif_neg h0, dif_neg h1]
        exact ih (bond n x) k hk'

/-- Extend a prescribed coordinate to a full compatible path. Earlier
coordinates are forced by the bonding maps; later coordinates use chosen
preimages. -/
noncomputable def compatibleLabelPathFrom (n : ℕ) (x : T n) : ∀ k, T k :=
  Nat.rec (backwardLabelValue bond n x 0 (Nat.zero_le n)) fun k xk =>
    if hk : k < n then
      backwardLabelValue bond n x (k + 1) (Nat.succ_le_of_lt hk)
    else chosenBondLift bond hBondSurj k xk

theorem compatibleLabelPathFrom_eq_backward (n : ℕ) (x : T n) {k : ℕ} (hk : k ≤ n) :
    compatibleLabelPathFrom bond hBondSurj n x k = backwardLabelValue bond n x k hk := by
  cases k with
  | zero => rfl
  | succ k =>
      have hk' : k < n := Nat.lt_of_succ_le hk
      simp [compatibleLabelPathFrom, hk']

theorem compatibleLabelPathFrom_at (n : ℕ) (x : T n) :
    compatibleLabelPathFrom bond hBondSurj n x n = x := by
  rw [compatibleLabelPathFrom_eq_backward bond hBondSurj n x (Nat.le_refl n)]
  exact backwardLabelValue_at_top bond n x

theorem compatibleLabelPathFrom_compatible (n : ℕ) (x : T n) (k : ℕ) :
    bond k (compatibleLabelPathFrom bond hBondSurj n x (k + 1)) =
      compatibleLabelPathFrom bond hBondSurj n x k := by
  by_cases hk : k < n
  · rw [compatibleLabelPathFrom_eq_backward bond hBondSurj n x
        (Nat.succ_le_of_lt hk),
      compatibleLabelPathFrom_eq_backward bond hBondSurj n x (Nat.le_of_lt hk)]
    exact (backwardLabelValue_step bond n x k hk).symm
  · have hStep : compatibleLabelPathFrom bond hBondSurj n x (k + 1) =
        chosenBondLift bond hBondSurj k (compatibleLabelPathFrom bond hBondSurj n x k) := by
      simp [compatibleLabelPathFrom, hk]
    rw [hStep]
    exact bond_chosenBondLift bond hBondSurj k _

include hBondSurj

theorem surjective_compatibleLabelPathCoordinate (n : ℕ) :
    Function.Surjective (compatibleLabelPathCoordinate bond n) := by
  intro x
  refine ⟨⟨compatibleLabelPathFrom bond hBondSurj n x, ?_⟩, ?_⟩
  · intro k
    exact compatibleLabelPathFrom_compatible bond hBondSurj n x k
  · exact compatibleLabelPathFrom_at bond hBondSurj n x

theorem nonempty_compatibleLabelPath (h0 : Nonempty (T 0)) :
    Nonempty (CompatibleLabelPath bond) := by
  obtain ⟨x⟩ := h0
  refine ⟨⟨compatibleLabelPathFrom bond hBondSurj 0 x, ?_⟩⟩
  intro n
  exact compatibleLabelPathFrom_compatible bond hBondSurj 0 x n

end Surjectivity

end Papers.DixmierSpectra260926319v2.Certificate
